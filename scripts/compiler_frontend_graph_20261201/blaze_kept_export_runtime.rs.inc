    // DASHI local research export hook, inserted in a disposable pinned Blaze
    // checkout. Uses the upstream D119 real front-end oracle, not synthetic MIR.
    fn hf_hex(bytes: &[u8]) -> std::string::String {
        let mut s = std::string::String::new();
        for b in bytes { write!(s, "{b:02x}").expect("hex"); }
        s
    }

    // First fixed-address memory promotion.  This is deliberately narrower than
    // the general BodyRef lowering: only the verified one-slot u8 array shape
    // emitted by hf_memory_array is admitted.  The source statement ids are
    // retained in the typed-CFG origins, so this cannot silently become a
    // hand-written graph if Blaze changes its lowering.
    fn hf_project_memory_array(kept: &blaze_body::Kept<'_, Alloc<'static>>) -> Result<std::string::String, &'static str> {
        use blaze_body::{AssertKind, BinOp, Block, BlockKind, Local, LocalKind, Operand, Place, Proj, Stmt, StmtKind, Unwind, Value};
        use blaze_typeck::{PNode, UintTy};
        let b = kept.verified().body();
        let tys = kept.tys();
        if b.blocks() != 6 || b.loans() != 0 || b.asms() != 0 || b.args() != 2 { return Err("array shape"); }
        for bi in 0..b.blocks() {
            if b.block(Block(bi)).map_err(|_| "array block")?.kind != BlockKind::Normal { return Err("array cleanup"); }
        }
        let mut array_local = None;
        for i in 0..b.locals() {
            let l = Local(i);
            let decl = b.local(l).map_err(|_| "array local")?;
            let node = b.ty(&tys, decl.ty).map_err(|_| "array type")?;
            // Do not infer argument/return status from the local number.  The
            // observed array body has a non-scalar local immediately after its
            // scalar arguments; Blaze's declared local kind is authoritative.
            if matches!(decl.kind, LocalKind::Return | LocalKind::Arg(_)) {
                if !matches!(node, PNode::Uint(UintTy::U8)) { return Err("array scalar type"); }
            }
            if let PNode::Array(elem, len) = node {
                if array_local.is_some() || b.ty(&tys, elem).map_err(|_| "array element")? != PNode::Uint(UintTy::U8) { return Err("array element type"); }
                match b.ty(&tys, len).map_err(|_| "array length")? {
                    PNode::ConstValue { bits: 1, .. } => array_local = Some(l),
                    _ => return Err("array length value"),
                }
            }
        }
        let array = array_local.ok_or("missing one-slot array")?;
        let indexed = |p: Place| -> Result<bool, &'static str> {
            let row = b.place(p).map_err(|_| "array place")?;
            // Blaze materializes the array index in a temporary local; the
            // projection's index local is therefore not the array local.
            // The enclosing admitted shape has exactly one array local, so
            // structural indexed-place recognition remains fail-closed here.
            Ok(row.parent.is_some() && !row.of_drop_type &&
               matches!(row.proj, Some(Proj::Index(_))))
        };
        let indexed_operand = |o: Operand| -> Result<bool, &'static str> {
            match o { Operand::Copy(p) | Operand::Move(p) => indexed(p), Operand::Const(_) => Ok(false) }
        };
        let mut first_store = None;
        let mut source_load = None;
        let mut checked_add = None;
        let mut second_store = None;
        let mut return_load = None;
        let mut bounds = 0u32;
        for i in 0..b.stmts() {
            let s = Stmt(i);
            let row = b.stmt(s).map_err(|_| "array statement")?;
            match row.kind {
                StmtKind::Assign { dest, value } => {
                    if indexed(dest)? {
                        match value {
                            Value::Use(Operand::Copy(Place(p))) if p == b.local_place(Local(1)).map_err(|_| "arg place")?.0 => first_store = Some(i),
                            Value::Use(Operand::Copy(_)) => second_store = Some(i),
                            _ => return Err("indexed store shape"),
                        }
                    }
                    if let Value::CheckedBinary { op: BinOp::Add, lhs, rhs } = value {
                        if !indexed_operand(lhs)? || matches!(rhs, Operand::Const(_)) { return Err("checked indexed add"); }
                        checked_add = Some(i); source_load = Some(i);
                    }
                    if let Value::Use(o) = value {
                        if source_load.is_none() && indexed_operand(o)? && !indexed(dest)? { source_load = Some(i); }
                    }
                    if dest == b.local_place(Local(0)).map_err(|_| "return place")? {
                        if let Value::Use(o) = value { if indexed_operand(o)? { return_load = Some(i); } }
                    }
                }
                StmtKind::Assert { expected: true, kind: AssertKind::Bounds, target, unwind, .. } => {
                    let _ = target;
                    if unwind != Unwind::Continue { return Err("bounds unwind"); }
                    bounds += 1;
                }
                _ => {}
            }
        }
        let first_store = first_store.ok_or("missing first store")?;
        let source_load = source_load.ok_or("missing indexed load")?;
        let checked_add = checked_add.ok_or("missing checked add")?;
        let second_store = second_store.ok_or("missing second store")?;
        let return_load = return_load.ok_or("missing return load")?;
        // The verified one-slot fixture has four lowered bounds assertions:
        // one for each indexed operation plus the final return load. Keep
        // this exact-shape gate fail-closed; general arrays must use a
        // separate projection rather than being admitted here.
        if bounds != 4 { return Err("array bounds count"); }
        if first_store >= source_load { return Err("array first store order"); }
        if source_load > checked_add { return Err("array source load order"); }
        if checked_add >= second_store { return Err("array add/store order"); }
        if second_store >= return_load { return Err("array store/return order"); }
        let edge = |target: u32| -> std::string::String { format!("{{\"target\":{target},\"phi\":[]}}") };
        let origins = [first_store, source_load, checked_add, second_store, return_load, return_load];
        let ops = ["store", "load", "add", "store", "load", "halt"];
        let mut out = std::string::String::from("{\"registers\":4,\"memory\":1,\"args\":2,\"entry\":0,\"origins\":[");
        for (i, at) in origins.iter().enumerate() { if i != 0 { out.push(','); } write!(out, "\"blaze-stmt:{at}\"").unwrap(); }
        out.push_str("] ,\"rows\":[");
        for (i, op) in ops.iter().enumerate() {
            if i != 0 { out.push(','); }
            let (dst, a, b) = match *op { "store" if i == 0 => (0, 1, 0), "load" if i == 1 => (3, 0, 0), "add" => (3, 3, 2), "store" => (0, 3, 0), "load" => (0, 0, 0), "halt" => (0, 0, 0), _ => return Err("array op") };
            let target = if i + 1 < ops.len() { i + 1 } else { i };
            write!(out, "{{\"op\":\"{op}\",\"dst\":{dst},\"a\":{a},\"b\":{b},\"literal\":0,\"yes\":{},\"no\":{}}}", edge(target as u32), edge(target as u32)).unwrap();
        }
        out.push_str("]}");
        Ok(out)
    }

    // Strict current BodyRef projection. This is not the older Lean MIR AST.
    // In addition to the scalar subset, admit Blaze's verified two-block
    // checked-u8-add shape. The overflow assertion is required and recorded
    // in the projection; callers must still exercise only its non-overflow
    // domain until the CFG trap edge is wired into the native runner.
    fn hf_project_u8(kept: &blaze_body::Kept<'_, Alloc<'static>>) -> Result<std::string::String, &'static str> {
        use blaze_body::{AggregateKind, AssertKind, BinOp, Block, BlockKind, ConstKind, Local, LocalKind, Operand, Place, Proj, Stmt, StmtKind, Unwind, Value};
        use blaze_typeck::{PNode, UintTy};
        let b = kept.verified().body();
        let tys = kept.tys();
        let checked_shape = b.blocks() == 2;
        if (!checked_shape && b.blocks() != 1) || b.loans() != 0 || b.asms() != 0 { return Err("block/loan/asm domain"); }
        for bi in 0..b.blocks() {
            if b.block(Block(bi)).map_err(|_| "block")?.kind != BlockKind::Normal { return Err("cleanup"); }
        }
        let argc = b.args() as usize;
        let mut cells = std::vec::Vec::<(u8,usize,usize,u32)>::new();
        let mut env = std::vec![None; b.locals() as usize];
        let mut tuple_local=None;
        let mut tuple_locals=std::collections::BTreeSet::new();
        let mut non_u8_locals=std::vec::Vec::new();
        if env.is_empty() || argc >= env.len() { return Err("local count"); }
        for i in 0..b.locals() {
            let l = b.local(Local(i)).map_err(|_| "local")?;
            let node=b.ty(&tys,l.ty).map_err(|_| "type")?;
            if node != PNode::Uint(UintTy::U8) {
                if checked_shape && i>b.args() { non_u8_locals.push(i as usize); }
                else { return Err("non-u8 local"); }
            }
            if i == 0 && l.kind != LocalKind::Return { return Err("return local"); }
            if i > 0 && i <= b.args() && l.kind != LocalKind::Arg(i-1) { return Err("argument order"); }
            if i > b.args() && matches!(l.kind, LocalKind::Arg(_) | LocalKind::Return) { return Err("local identity"); }
        }
        for i in 0..argc { env[i+1]=Some(i); cells.push((0,i,0,u32::MAX)); }
        let local = |p: Place| -> Result<usize,&'static str> {
            let row=b.place(p).map_err(|_| "place")?;
            if row.parent.is_some() || row.proj.is_some() || row.depth!=0 || row.of_drop_type { return Err("projected/drop place"); }
            let i=row.local.0 as usize;
            if i>=b.locals() as usize { return Err("place index"); } Ok(i)
        };
        let field = |p: Place| -> Result<(usize,u32),&'static str> {
            let row=b.place(p).map_err(|_| "field place")?;
            if row.depth!=1 || row.of_drop_type { return Err("field place"); }
            match (row.parent,row.proj) {
                (Some(_),Some(Proj::Field{index,..})) => Ok((row.local.0 as usize,index)),
                _ => Err("field place"),
            }
        };
        let operand = |o: Operand, env: &mut [Option<usize>], cells: &mut std::vec::Vec<(u8,usize,usize,u32)>, at:u32| -> Result<usize,&'static str> {
            match o {
                Operand::Copy(p) => env[local(p)?].ok_or("uninitialized copy"),
                Operand::Move(p) => env[local(p)?].take().ok_or("uninitialized move"),
                Operand::Const(c) => {
                    let d=b.konst(c).map_err(|_| "constant")?;
                    if b.ty(&tys,d.ty).map_err(|_| "constant type")? != PNode::Uint(UintTy::U8) { return Err("non-u8 constant"); }
                    match d.kind {
                        ConstKind::Scalar{bits} if bits<=255 => { let i=cells.len();cells.push((1,bits as usize,0,at));Ok(i) }
                        _ => Err("constant kind"),
                    }
                }
            }
        };
        let mut root=None;
        let mut saw_checked=false;
        let mut saw_guard=false;
        for bi in 0..b.blocks() {
            let block=b.block(Block(bi)).map_err(|_| "block")?;
            for i in block.stmts.start..block.stmts.end {
            let row=b.stmt(Stmt(i)).map_err(|_| "statement")?;
            match row.kind {
                StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                    *env.get_mut(l.0 as usize).ok_or("storage local")?=None;
                }
                StmtKind::Assign{dest,value} => {
                    let dst=local(dest)?;
                    let x=match value {
                        Value::Use(Operand::Copy(p)) => match field(p) {
                            Ok((base,0)) if Some(base)==tuple_local => env[base].ok_or("uninitialized tuple")?,
                            _ => operand(Operand::Copy(p),&mut env,&mut cells,i)?,
                        },
                        Value::Use(o)=>operand(o,&mut env,&mut cells,i)?,
                        Value::Binary{op:BinOp::Add,lhs,rhs}=>{
                            let a=operand(lhs,&mut env,&mut cells,i)?;
                            let b=operand(rhs,&mut env,&mut cells,i)?;
                            let n=cells.len();cells.push((2,a,b,i));n
                        }
                        Value::CheckedBinary{op:BinOp::Add,lhs,rhs} if checked_shape=>{
                            let a=operand(lhs,&mut env,&mut cells,i)?;
                            let b=operand(rhs,&mut env,&mut cells,i)?;
                            let n=cells.len();cells.push((2,a,b,i));saw_checked=true;
                            tuple_local=Some(dst);tuple_locals.insert(dst);n
                        }
                        Value::Aggregate{kind:AggregateKind::Tuple,..} if checked_shape=>{
                            tuple_locals.insert(dst);cells.len()
                        }
                        _=>return Err("unsupported rvalue (checked/aggregate/etc)"),
                    };
                    env[dst]=Some(x);
                }
                StmtKind::Assert{cond,expected,kind,target,unwind,..} if checked_shape => {
                    let Some(t)=tuple_local else { return Err("checked tuple"); };
                    let (base,index)=match cond { Operand::Copy(p)=>field(p)?, _=>return Err("checked guard") };
                    if base!=t || index!=1 || expected || kind!=AssertKind::Overflow(BinOp::Add) || target!=Block(1) || unwind!=Unwind::Continue { return Err("checked guard"); }
                    saw_guard=true;
                }
                StmtKind::Return if i+1==block.stmts.end => { root=env[0]; }
                _=>return Err("unsupported statement/terminator"),
            }
            }
        }
        if checked_shape && non_u8_locals.iter().any(|i| !tuple_locals.contains(i)) { return Err("non-tuple local"); }
        if checked_shape && (!saw_checked || !saw_guard || tuple_local.is_none()) { return Err("checked add guard"); }
        let root=root.ok_or("uninitialized/missing return")?;
        let mut out=std::string::String::new();
        write!(out,"{{\"arity\":{argc},\"root\":{root},\"cells\":[").unwrap();
        for (i,(tag,a,b,_)) in cells.iter().enumerate() {
            if i>0 {out.push(',');}
            let kind=match tag {0=>"input",1=>"constant",_=>"add"};
            write!(out,"{{\"kind\":\"{kind}\",\"a\":{a},\"b\":{b}}}").unwrap();
        }
        out.push_str("],\"origins\":[");
        for (i,(_,_,_,at)) in cells.iter().enumerate() {
            if i>0 {out.push(',');}
            write!(out,"\"blaze-stmt:{at}\"").unwrap();
        }
        out.push_str("]");
        if checked_shape { out.push_str(",\"checked_nonoverflow_add\":true"); }
        out.push('}');Ok(out)
    }

    // Retain direct verified table coordinates alongside the printable
    // diagnostic. Do not infer generic resolution or lifetime permission.
    fn hf_table_coordinates(kept: &blaze_body::Kept<'_, Alloc<'static>>) -> std::string::String {
        use blaze_body::{Block, Callee, CalleeId, Loan, Place, Proj, Stmt, StmtKind};
        let b=kept.verified().body();
        let mut out=std::string::String::new();
        writeln!(out,"H\t{}\t{}\t{}\t{}\t{}\t{}\t{}",b.locals(),b.places(),b.loans(),b.origins(),b.callees(),b.blocks(),b.stmts()).unwrap();
        for i in 0..b.places(){
            let p=b.place(Place(i)).expect("verified place");
            let parent=p.parent.map(|x|i64::from(x.0)).unwrap_or(-1);
            let (tag,x,y)=match p.proj{
                None=>("base",0,0),
                Some(Proj::Deref)=>("deref",0,0),
                Some(Proj::Index(l))=>("index",l.0,0),
                Some(Proj::Field{index,ty})=>("field",index,ty.0),
                Some(_)=>("other",0,0),
            };
            writeln!(out,"P\t{i}\t{}\t{parent}\t{}\t{}\t{tag}\t{x}\t{y}",p.local.0,p.depth,u8::from(p.of_drop_type)).unwrap();
        }
        for i in 0..b.loans(){
            let l=b.loan(Loan(i)).expect("verified loan");
            writeln!(out,"L\t{i}\t{}\t{}\t{}\t{}",l.place.0,l.kind.name(),l.origin.0,l.at.0).unwrap();
        }
        for i in 0..b.callees(){
            let c=b.callee(CalleeId(i)).expect("verified callee");
            match c{
                Callee::FnItem{key,args}=>writeln!(out,"C\t{i}\tfn\t{:x}\t{}\t{}",key.0,args.start,args.len).unwrap(),
                _=>writeln!(out,"C\t{i}\tother\t0\t0\t0").unwrap(),
            }
        }
        for i in 0..b.blocks(){
            let x=b.block(Block(i)).expect("verified block");
            writeln!(out,"B\t{i}\t{}\t{}\t{:?}",x.stmts.start,x.stmts.end,x.kind).unwrap();
        }
        for i in 0..b.stmts(){
            let x=b.stmt(Stmt(i)).expect("verified statement");
            if let StmtKind::Call{callee,..}=x.kind{writeln!(out,"D\t{i}\t{}",callee.0).unwrap();}
        }
        out
    }

    #[test]
    fn hf_dashi_export_kept_v1() {
        let heap=blaze_own::testing::heap();
        let alloc=heap.alloc();
        // libtest can write its test-name prefix without a trailing newline.
        // Keep every framed record at the start of its own line.
        std::println!("\nHF_BEGIN_V1");
        // Actual existing upstream fixture: includes loop, branch and 36/6/42
        // arithmetic. Additional tiny no-core scalar fixtures exercise the
        // current adapter without claiming checked arithmetic is wrapping.
        // Runtime source input: build this harness once, vary fixture bytes.
        // Keep the exact source bytes in the capture for independent admission.
        let input=std::env::var_os("HF_BLAZE_FIXTURE_FILE").expect("runtime fixture path");
        let file=std::fs::File::open(input).expect("runtime fixture open");
        let mut tiny=std::string::String::new();
        std::io::Read::read_to_string(&mut std::io::Read::take(file,1048577),&mut tiny).expect("runtime fixture UTF-8");
        assert!(!tiny.is_empty() && tiny.len()<=1048576,"runtime fixture size");
        std::println!("HF_SOURCE_V1\t{}",hf_hex(tiny.as_bytes()));
        let tiny_files=[("src/main.rs",tiny.as_str())];
        let rung=LADDER_RUNGS.iter().find(|r|r.name=="2-exit").expect("pinned rung");
        let mut count=0usize;
        let mut admitted=0usize;
        let mut skipped=0usize;
        for (name,files) in [("2-exit",rung.files),("hf-u8",&tiny_files[..])] {
            with_front2(files,alloc,|program,checked| {
                for i in 0..crate::seam::FrontEnd::fn_count(program) {
                    let function=crate::seam::FrontEnd::function(program,i);
                    if function.body.is_none(){continue;}
                    let Some(done)=checked[i].as_ref() else {
                        std::println!("HF_SKIP_V1\t{}\t{}\t{}",name,hf_hex(function.path.as_bytes()),hf_hex(b"body not checked"));
                        skipped+=1;continue;
                    };
                    let bytes=match keep_frontend_body(program,i,done,checked,alloc) {
                        Ok(bytes)=>bytes,
                        Err(e)=>{
                            std::println!("HF_SKIP_V1\t{}\t{}\t{}",name,hf_hex(function.path.as_bytes()),hf_hex(std::format!("{e:?}").as_bytes()));
                            skipped+=1;continue;
                        }
                    };
                    assert!(bytes.len()<=1048576,"record size bound");
                    let kept=blaze_body::kept::open(&bytes,alloc).expect("record verified");
                    let again=blaze_body::kept::encode_ref(&kept,alloc).expect("record re-encode");
                    assert_eq!(bytes.as_slice(),again.as_slice(),"exact record round trip");
                    let mut printed=std::string::String::new();
                    blaze_body::print(&kept.verified().body(),&mut printed).expect("body print");
                    let mut types=std::string::String::new();
                    for (n,node) in kept.tys().nodes().enumerate(){writeln!(types,"t{n} {node:?}").unwrap();}
                    for (n,node) in kept.tys().lists().enumerate(){writeln!(types,"l{n} {node:?}").unwrap();}
                    let (tag,projection)=match hf_project_memory_array(&kept){
                        Ok(p)=>{admitted+=1;("cfg",p)}
                        Err(array_e) => match hf_project_u8(&kept){
                            Ok(p)=>{admitted+=1;("graph",p)}
                            Err(graph_e)=>("refused",std::format!("array:{array_e}; graph:{graph_e}")),
                        },
                    };
                    std::println!("HF_KEY_V1\t{}\t{}\t{:x}", name, hf_hex(function.path.as_bytes()), function.key.0);
                    std::println!("HF_KEEP_V1\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                      name,hf_hex(function.path.as_bytes()),hf_hex(&bytes),hf_hex(printed.as_bytes()),
                      hf_hex(types.as_bytes()),tag,hf_hex(projection.as_bytes()));
                    let coordinates=hf_table_coordinates(&kept);
                    assert!(coordinates.len()<=1048576,"coordinate table bound");
                    std::println!("HF_TABLE_V1\t{}\t{}\t{}",name,hf_hex(function.path.as_bytes()),hf_hex(coordinates.as_bytes()));
                    count+=1;
                }
            });
        }
        assert!(count>0,"no actual captured body");
        std::println!("HF_DONE_V1\t{count}\t{admitted}\t{skipped}");
    }

