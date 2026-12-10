#!/usr/bin/env python3
"""Local same-toolchain EP admission. No CI, no cross-version oleans.
Run from clean pinned source checkouts; use --build only after materializing
all packages of the compact project. Stops at the first missing import or
failed compiler/axiom receipt. A plan is not a kernel receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

PINS = {
    'compact': '72fead102f663d5c7a407964a13dc0cf9d977207',
    'schoenfeld': '0e52d7b1a83fb548f6395546828a923a2e3d9627',
    'pnt': 'a4fb6989b07e9c76b511807ae93e33e25b820e9b',
    'zeta': '3e3fef3ffe538d84a5ef7aa986448658b23b7028',
}
PRIMECERT = '916ee9c35a57af128d5089a69172415051e700ca'
WIRE_TERMINAL = 'GRHWireTraceExact'
WIRE_EXPECTED = {'Dashi.GRHWireTraceExact.'+n for n in
    ('factorPrimitive','factorProduct_primitive','multiPocklington','squareChain','strongReject','nodePrime','graphPrime','cellSound','wireTrace_frame','byte_exhausted_count','wireBin_snoc','binBit_sound','binPrefix_cell','wireTrace_bin_prefix','wireTrace_empty_cursor','wireTrace_bin_exact','byte_exhausted_histogram','byte_histogram_character','wireBin_cons','coarse_cellHistogram','wireBin_divisor_rechart','wireBin_divisor_nested','byte_divisor_rechart','field_rechart_nonDescent','cubic_recover_three','cubic_mass_coordinates_injective','cubic_coordinate_add','cubic_conjugate_coordinates','cubic_diagonal_nonDescent','cubic_eisenstein_readout','cubicBucket_add','cubic_partition_readout','byte_cubic_readout','joint_line_incidence','joint_line_reconstruction','joint_line_mass','joint_four_blocks_injective','joint_tetracode','jointE8_chart_roundtrip','jointE8_chart_reverse','joint_parseval_integer','joint_ramified_block','original_frame_gram','original_frame_phase','original_metric_crosswalk','original_metric_inverse','original_metric_K','original_actor_metric','joint_normalizer_intertwines','joint_normalizer_orthogonal','joint_normalizer_mass','joint_normalizer_not_census','scaled_from_original_metric','scaled_inverse_BA','scaled_inverse_AB','scaled_center_rows','scaled_center_cols','scaled_reopen_source','scaled_reopen_reverse','scaled_numerator_mass','scaled_column_congruence','scaled_mass_necessity','scaled_mass_sufficiency','scaled_common_charge','rootD2_phase','rootD4_phase','scaled_numerator_shift','scaled_compatible_shift','integral_root_depth_two','scaled_root_depth_four','integral_root_depth_one_not_enough','scaled_root_depth_three_not_enough','joint_actor_num_mod_three','scaled_actor_numerator_matrix','joint_actor_source_mass_congruence','joint_actor_source_integrality_necessity','same_mass_source_depth_one_collision','takeExact_append_source','u32_append_source','frameParser_append_source','journalTail_append_source','decodeJournal_append_source','wireBin_append_source','anchor_example_literal_decode','anchor_example_bit_nonDescent')}
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
VERSION = 'leanprover/lean4:v4.35.0'
TERMINAL = 'GRHEPAlpogeUnconditionalExact'
NAMES = ('actual_zero_line', 'actual_zeta_zero_line', 'actual_principal_source', 'unconditional_ep1',
         'unconditional_ep3', 'unconditional_least_prime_margin',
         'actual_interval_source', 'actual_li_increment',
         'unconditional_interval_count', 'unconditional_interval_witness',
         'actual_level_zero_line', 'unconditional_enclosed_interval_count',
         'unconditional_weighted_interval_count', 'exhausted_frame_lower_consistency',
         'unconditional_weighted_enclosed_interval_count',
         'exhausted_histogram_glue','exhausted_character_glue')
PREFIX = 'Dashi.GRHEPAlpogeUnconditionalExact.'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
ARITH_PREFIX = 'Dashi.GRHEPIntervalAcquisitionExact.'
ARITH_NAMES = ('root_caps', 'epError_le_endpointUpper', 'rectangle_projected_lower',
               'logOdd_enclosure', 'dyadic_log_enclosure', 'totient_coarse_caps',
               'totient_exact_census', 'rectangleSum_split', 'rectangle_margin_glue',
               'oriented_endpoint_chain', 'endpoint_margin_chain', 'endpoint_seam_zero',
               'rectangleChain_eq', 'publicCount_interval_compose')
EXPECTED = ({PREFIX+n for n in NAMES} | {ARITH_PREFIX+n for n in ARITH_NAMES} |
    {'Dashi.GRHEPLocalPowerBudgetExact.'+n for n in
     ('powerBudget_potential','powerBudget_glue','signed_division_lower','powerBudget_range',
      'endpointLedger_square','intervalLedger_square','endpointLedger_consumer_square','ledger_recovers_main',
      'intervalLedger_margin_square','mergeLedger_assoc')} |
    {'Dashi.GRHEPWeightedIntervalExact.'+n for n in
     ('epR1_le_weightedR1Upper','epError_le_weightedErrorUpper','weighted_main_lower')} |
    {'Dashi.GRHJournalEuclideanExact.'+n for n in
     ('frameTrace_exact','frameTrace_next','frameTrace_exhausted',
      'frameTrace_histogram_exact','frameTrace_character_readout',
      'histFold_append','fixedMode_add','fixedMode_reopen','fixedMode_reopen_assoc','histMass_add','resident_bin_lt','resident_lift_unique',
      'coarseBin_add','unit_nonunit_partition','coarseBin_sideband','coarseBin_reopen','coarseBin_lt')})


def git(root, *args):
    return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_checkout(root, pin):
    require(git(root, 'rev-parse', 'HEAD') == pin, f'wrong revision: {root}')
    require(not git(root, 'status', '--porcelain', '--untracked-files=no'), f'dirty tracked files: {root}')
    require(not any(x[0] == 'S' or x[0].islower() for x in git(root, 'ls-files', '-v').splitlines()),
            f'hidden tracked files: {root}')


def check_project(root):
    require((root/'lean-toolchain').read_text().strip() == VERSION, f'wrong toolchain: {root}')
    manifest = json.loads((root/'lake-manifest.json').read_text())
    require([p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib'] == [MATHLIB],
            f'wrong Mathlib pin: {root}')
    return manifest


def shared_package_pins(manifests):
    core = {p['name']:p['rev'] for p in manifests[0]['packages']}
    for manifest in manifests[1:]:
        other = {p['name']:p['rev'] for p in manifest['packages']}
        require(all(other.get(name)==rev for name,rev in core.items()),
                'shared package revision mismatch')
    return core


def imports(source):
    # Lean nested block comments and line comments; imports in comments do not count.
    depth = 0
    clean = []
    i = 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1; i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1; i += 2
        elif not depth and source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        else:
            clean.append(source[i] if not depth else ('\n' if source[i] == '\n' else ' '))
            i += 1
    require(depth == 0, 'unterminated block comment')
    out = []
    for line in ''.join(clean).splitlines():
        m = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.*)$', line)
        if m:
            out.extend(x for x in m.group(1).split() if x != 'all')
    return out


def graph(roots, endpoint, external):
    order, visiting, done = [], set(), set()
    def visit(name):
        if name in done or external(name):
            return
        require(name not in visiting, 'import cycle: '+name)
        require(re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', name), 'unsupported module: '+name)
        rel = Path(*name.split('.')).with_suffix('.lean')
        candidates = [r/rel for r in roots if (r/rel).is_file()]
        require(candidates, 'missing source import: '+name)
        source = candidates[0].read_bytes()
        require(all(p.read_bytes() == source for p in candidates), 'conflicting module bytes: '+name)
        visiting.add(name)
        for dep in imports(source.decode('utf-8')):
            visit(dep)
        visiting.remove(name)
        done.add(name)
        order.append((name, candidates[0], hashlib.sha256(source).hexdigest()))
    visit(endpoint)
    return order


def audit(log, expected=EXPECTED):
    found = {}
    for match in re.finditer(r"(?:^|\n)[^\n]*?'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        name, deps = match.groups()
        if name not in expected:
            continue
        require(name not in found, 'duplicate axiom receipt: '+name)
        values = set(x.strip() for x in (deps or '').split(',') if x.strip())
        require(values <= AXIOMS, 'unexpected axioms: '+name+' '+str(values-AXIOMS))
        found[name] = sorted(values)
    require(set(found) == expected, 'missing terminal axiom receipts')
    return found


def self_test():
    import tempfile
    assert imports('/- import Fake\n /- x -/ -/\nimport A B -- C\npublic import D\n') == ['A','B','D']
    good = '\n'.join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in sorted(EXPECTED))
    assert len(EXPECTED) == 61 and len(audit(good)) == len(EXPECTED)
    wire_good='\n'.join(f"'{n}' does not depend on any axioms" for n in sorted(WIRE_EXPECTED))
    assert len(WIRE_EXPECTED)==52 and len(audit(wire_good,WIRE_EXPECTED))==52
    try: audit(wire_good.replace('does not depend on any axioms','depends on axioms: [sorryAx]',1),WIRE_EXPECTED)
    except ValueError: pass
    else: raise AssertionError('accepted bad wire audit')
    leaf = "'Dashi.EPReceipt.receipt_count' depends on axioms: [Classical.choice]"
    assert audit(leaf, {'Dashi.EPReceipt.receipt_count'}) == {
        'Dashi.EPReceipt.receipt_count':['Classical.choice']}
    try: audit(leaf.replace('Classical.choice','sorryAx'), {'Dashi.EPReceipt.receipt_count'})
    except ValueError: pass
    else: raise AssertionError('accepted bad generated receipt')
    for bad in (good.replace('propext', 'sorryAx', 1), good.split('\n',1)[1], good+'\n'+good):
        try: audit(bad)
        except ValueError: pass
        else: raise AssertionError('accepted bad receipt')
    with tempfile.TemporaryDirectory() as tmp:
        a,b = Path(tmp)/'a',Path(tmp)/'b'; a.mkdir(); b.mkdir()
        (a/'A.lean').write_text('import B\n'); (a/'B.lean').write_text('import Mathlib\n')
        assert [x[0] for x in graph([a,b], 'A', lambda n:n=='Mathlib')] == ['B','A']
        (b/'B.lean').write_text('import C\n')
        for roots, name in (([a,b],'A'),([a],'C')):
            try: graph(roots,name,lambda n:n=='Mathlib')
            except ValueError: pass
            else: raise AssertionError('accepted invalid graph')
        (a/'B.lean').write_text('import A\n')
        try: graph([a],'A',lambda n:False)
        except ValueError: pass
        else: raise AssertionError('accepted cycle')
    core = {'packages':[{'name':'mathlib','rev':MATHLIB}]}
    assert shared_package_pins([core,core]) == {'mathlib':MATHLIB}
    try: shared_package_pins([core,{'packages':[{'name':'mathlib','rev':'wrong'}]}])
    except ValueError: pass
    else: raise AssertionError('accepted mismatched package pin')
    print('PASS: shared package pins and mismatch refusal')
    print('PASS: comment/import parsing, sixty axiom receipts, three receipt refusals, graph order and three graph refusals')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ('compact','schoenfeld','pnt','zeta','ep','output'):
        p.add_argument('--'+k,type=Path)
    p.add_argument('--ep-revision')
    p.add_argument('--primecert',type=Path,help='pinned PrimeCert source for optional original-wire proof')
    p.add_argument('--wire',type=Path,help='optional exhausted original DPR1/DPJ1 bytes')
    for field in ('q','a','lo','hi'):
        p.add_argument('--wire-'+field,type=int)
    p.add_argument('--wire-histogram',type=int,help='also prove every bin of an exhausted modulus-one wire interval')
    p.add_argument('--wire-only',action='store_true',help='build literal wire/count route without adopted GRH terminal')
    p.add_argument('--receipt',type=Path,help='optional scheduler JSON receipt')
    for field in ('q','a','lo','hi'):
        p.add_argument('--receipt-'+field,type=int)

    p.add_argument('--timeout',type=int,default=90)
    p.add_argument('--build',action='store_true')
    p.add_argument('--self-test',action='store_true')
    args = p.parse_args()
    if args.self_test:
        self_test(); return
    require(all(getattr(args,k) is not None for k in ('compact','schoenfeld','pnt','zeta','ep','output','ep_revision')), 'all checkout paths, output and EP revision required')
    require(args.timeout>0, 'positive timeout required')
    query = [getattr(args,'receipt_'+field) for field in ('q','a','lo','hi')]
    require((args.receipt is None and all(v is None for v in query)) or
            (args.receipt is not None and all(v is not None for v in query)),
            'receipt and all four expected query fields must be supplied together')

    wire_query = [getattr(args,'wire_'+field) for field in ('q','a','lo','hi')]
    require((args.wire is None and args.primecert is None and all(v is None for v in wire_query)) or
            (args.wire is not None and args.primecert is not None and all(v is not None for v in wire_query)),
            'wire, PrimeCert checkout and four canonical scope fields must be supplied together')
    require(args.wire_histogram is None or (args.wire is not None and wire_query[:2]==[1,0] and 1<=args.wire_histogram<=4096),
            'wire histogram requires modulus-one wire scope and modulus 1..4096')
    require(not args.wire_only or (args.wire is not None and args.receipt is None),
            'wire-only requires wire and excludes analytic receipt')
    if args.build:
        require(shutil.which('lake') and shutil.which('lean'), 'local Lean/Lake unavailable; no kernel receipt')
    pins = dict(PINS)
    if args.wire is not None: pins['primecert'] = PRIMECERT
    paths = {k:getattr(args,k).resolve() for k in pins}
    ep = args.ep.resolve()
    out = args.output.resolve()
    require(not out.exists(), 'output must be a fresh directory')
    for k,root in paths.items(): verify_checkout(root,pins[k])
    verify_checkout(ep,args.ep_revision)
    compact = paths['compact']/'grh-compact'
    manifests = [check_project(x) for x in (compact,paths['schoenfeld'],paths['pnt'])]
    shared = shared_package_pins(manifests)
    print('shared package pins:',len(shared))
    roots = [ep/'Docs/support/reference', paths['zeta']/'Imported/reference/zeta23', paths['schoenfeld'], paths['pnt']]
    # Use the full same-revision PNT source, rejecting any conflicting
    # duplicate module in the Schoenfeld subset rather than shadowing it.
    def is_core(n): return n=='Main' or n.split('.')[0] in {'Mathlib','Init','Lean','Std','Batteries','Aesop','Qq','ProofWidgets','Plausible','LeanSearchClient','ImportGraph','Cli'}
    if args.wire is not None:
        require(any(p['name']=='PrimeCert' and p['rev']==PRIMECERT for p in manifests[2]['packages']),
                'PrimeCert PNT+ donor pin mismatch')
        roots.append(paths['primecert'])
    order = [] if args.wire_only else graph(roots,TERMINAL,is_core)
    if args.wire is not None:
        wire_order = graph(roots,WIRE_TERMINAL,is_core)
        if args.wire_only:
            require(not any('Main' in imports(src.read_text()) for _,src,_ in wire_order),
                    'wire-only graph unexpectedly imports adopted Main')
        seen={n for n,_,_ in order}
        order += [x for x in wire_order if x[0] not in seen]
    def verify_graph_sources():
        for name,src,digest in order:
            owner=next(r for r in [ep,*paths.values()] if src.is_relative_to(r))
            rel=str(src.relative_to(owner))
            require(git(owner,'rev-parse','HEAD:'+rel)==git(owner,'hash-object','--no-filters',str(src)), 'untracked or altered source: '+name)
            require(hashlib.sha256(src.read_bytes()).hexdigest()==digest,'source changed: '+name)
    verify_graph_sources()
    out.mkdir(parents=True)
    (out/'graph.json').write_text(json.dumps([(n,str(f),h) for n,f,h in order],indent=2)+'\n')
    print('source graph:',len(order),'modules; plan only' if not args.build else 'build requested')
    receipt_record = None
    receipt_source = None
    if args.receipt is not None:
        # Use the checked-in emitter and scheduler, not caller-supplied Lean code.
        reference = ep/'scripts/reference'
        for name in ('grh_ep_receipt_lean.py','grh_ep_interval.py','grh_ep_weighted_interval.py'):
            src = reference/name
            rel = str(src.relative_to(ep))
            require(git(ep,'rev-parse','HEAD:'+rel)==git(ep,'hash-object','--no-filters',str(src)),
                    'receipt generator source mismatch: '+name)
        snapshot = out/'receipt.json'
        snapshot.write_bytes(args.receipt.read_bytes())
        receipt_source = out/'EPReceipt.lean'
        cmd = [sys.executable,'-E','-s','-B',str(reference/'grh_ep_receipt_lean.py'),
               str(snapshot),str(receipt_source)]
        for field,value in zip(('q','a','lo','hi'),query):
            cmd += ['--'+field,str(value)]
        with (out/'receipt-generation.log').open('w') as log:
            subprocess.run(cmd,cwd=ep,stdout=log,stderr=subprocess.STDOUT,
                           check=True,timeout=args.timeout)
        receipt_record = {'query':query,'input_sha256':hashlib.sha256(snapshot.read_bytes()).hexdigest(),
                          'source_sha256':hashlib.sha256(receipt_source.read_bytes()).hexdigest()}
        (out/'receipt-source.json').write_text(json.dumps(receipt_record,indent=2)+'\n')
    wire_record = None
    wire_source = None
    if args.wire is not None:
        reference = ep/'scripts/reference'
        for name in ('grh_wire_receipt_lean.py','check_grh_ep_wide_handoff.py','grh_ep_interval.py'):
            src=reference/name; rel=str(src.relative_to(ep))
            require(git(ep,'rev-parse','HEAD:'+rel)==git(ep,'hash-object','--no-filters',str(src)),
                    'wire generator source mismatch: '+name)
        with args.wire.open('rb') as f: raw=f.read(65537)
        require(len(raw)<=65536,'concrete wire proof byte cap')
        snapshot=out/'wire.bin';snapshot.write_bytes(raw)
        wire_source=out/'WireReceipt.lean'
        cmd=[sys.executable,'-E','-s','-B',str(reference/'grh_wire_receipt_lean.py'),
             str(snapshot),str(wire_source)]
        for field,value in zip(('q','a','lo','hi'),wire_query):
            cmd+=['--'+field,str(value)]
        if args.wire_histogram is not None: cmd+=['--histogram',str(args.wire_histogram)]
        with (out/'wire-generation.log').open('w') as log:
            subprocess.run(cmd,cwd=ep,stdout=log,stderr=subprocess.STDOUT,
                           check=True,timeout=args.timeout)
        wire_record={'query':wire_query,'histogram_modulus':args.wire_histogram,'input_sha256':hashlib.sha256(raw).hexdigest(),
                     'source_sha256':hashlib.sha256(wire_source.read_bytes()).hexdigest()}
        (out/'wire-source.json').write_text(json.dumps(wire_record,indent=2)+'\n')
    if not args.build: return
    # One toolchain environment. Build original Main from pinned source,
    # not imported from a differently versioned workspace.
    env = dict(os.environ)
    for k in ('ELAN_TOOLCHAIN','LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_CC'): env.pop(k,None)
    def run(cmd, label, cwd=compact, e=env):
        with (out/(label+'.log')).open('w') as log:
            subprocess.run(cmd,cwd=cwd,env=e,stdout=log,stderr=subprocess.STDOUT,check=True,timeout=args.timeout)
        return (out/(label+'.log')).read_text()
    version=run(['lake','env','lean','--version'],'version')
    require(re.search(r'\bversion 4\.35\.0\b',version), 'unexpected compiler version')
    for pkg in manifests[0]['packages']:
        verify_checkout(compact/manifests[0].get('packagesDir','.lake/packages')/pkg['name'],pkg['rev'])
    if not args.wire_only:
        run(['lake','build','Main'],'main')
    # wire-only uses the same pinned Mathlib package oleans (materialize
    # compatible local cache first); it need not build the adopted GRH Main.
    # Lake supplies the pinned binary and environment. Prepend only the
    # fresh output root after Lake sets its own LEAN_PATH.
    build=out/'olean'; build.mkdir()
    local=['lake','env','bash','-c','export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec "$@"','_',str(build)]
    for name,src,digest in order:
        require(hashlib.sha256(src.read_bytes()).hexdigest()==digest,'source changed: '+name)
        dest=build/Path(*name.split('.')).with_suffix('.olean'); dest.parent.mkdir(parents=True,exist_ok=True)
        root=next(r for r in roots if src.is_relative_to(r))
        run(local+['lean','--root='+str(root),'-o',str(dest),str(src)],name)
    receipts={}
    if not args.wire_only:
        receipts=audit((out/(TERMINAL+'.log')).read_text())
        run(local+['leanchecker','--fresh','--verbose',TERMINAL],'fresh-replay')
        require('replaying '+TERMINAL+' with --fresh' in (out/'fresh-replay.log').read_text(),'missing fresh replay marker')
    if wire_source is not None:
        wire_record['generic_axioms']=audit((out/(WIRE_TERMINAL+'.log')).read_text(),WIRE_EXPECTED)
        run(local+['leanchecker','--fresh','--verbose',WIRE_TERMINAL],'wire-generic-fresh-replay')
        require('replaying '+WIRE_TERMINAL+' with --fresh' in (out/'wire-generic-fresh-replay.log').read_text(),
                'missing wire generic fresh replay marker')
        require(hashlib.sha256(wire_source.read_bytes()).hexdigest()==wire_record['source_sha256'],
                'generated wire source changed')
        run(local+['lean','--root='+str(out),'-o',str(build/'WireReceipt.olean'),str(wire_source)],
            'wire-kernel')
        concrete={'Dashi.WireReceipt.byte_count'}
        if args.wire_histogram is not None: concrete.add('Dashi.WireReceipt.byte_histogram')
        wire_record['axioms']=audit((out/'wire-kernel.log').read_text(),concrete)
        run(local+['leanchecker','--fresh','--verbose','WireReceipt'],'wire-fresh-replay')
        require('replaying WireReceipt with --fresh' in (out/'wire-fresh-replay.log').read_text(),
                'missing concrete wire fresh replay marker')
        require(hashlib.sha256(wire_source.read_bytes()).hexdigest()==wire_record['source_sha256'],
                'generated wire source changed')
        require(hashlib.sha256((out/'wire.bin').read_bytes()).hexdigest()==wire_record['input_sha256'],
                'wire input changed')
    if receipt_source is not None:
        require(hashlib.sha256(receipt_source.read_bytes()).hexdigest()==receipt_record['source_sha256'],
                'generated receipt source changed')
        run(local+['lean','--root='+str(out),'-o',str(build/'EPReceipt.olean'),str(receipt_source)],
            'receipt-kernel')
        receipt_record['axioms'] = audit((out/'receipt-kernel.log').read_text(),
                                         {'Dashi.EPReceipt.receipt_count'})
        run(local+['leanchecker','--fresh','--verbose','EPReceipt'],'receipt-fresh-replay')
        require('replaying EPReceipt with --fresh' in (out/'receipt-fresh-replay.log').read_text(),
                'missing receipt fresh replay marker')
        require(hashlib.sha256(receipt_source.read_bytes()).hexdigest()==receipt_record['source_sha256'],
                'generated receipt source changed')
        require(hashlib.sha256((out/'receipt.json').read_bytes()).hexdigest()==receipt_record['input_sha256'],
                'receipt input changed')
    for k,root in paths.items(): verify_checkout(root,pins[k])
    verify_checkout(ep,args.ep_revision)
    for pkg in manifests[0]['packages']:
        verify_checkout(compact/manifests[0].get('packagesDir','.lake/packages')/pkg['name'],pkg['rev'])
    verify_graph_sources()
    if receipt_record is not None:
        (out/'receipt-accepted.json').write_text(json.dumps(
            {**receipt_record,'ep_revision':args.ep_revision,'pins':PINS},indent=2)+'\n')
    if wire_record is not None:
        (out/'wire-accepted.json').write_text(json.dumps(
            {**wire_record,'ep_revision':args.ep_revision,'pins':pins},indent=2)+'\n')
        print('LOCAL WIRE KERNEL RECEIPT:',out/'wire-accepted.json')
    if not args.wire_only:
        (out/'accepted.json').write_text(json.dumps({'ep_revision':args.ep_revision,'pins':pins,'axioms':receipts},indent=2)+'\n')
        print('LOCAL KERNEL RECEIPT:',out/'accepted.json')


if __name__=='__main__':
    try: main()
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        sys.exit('BLOCKED: '+str(exc))
