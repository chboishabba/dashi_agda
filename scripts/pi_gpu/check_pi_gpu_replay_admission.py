#!/usr/bin/env python3
"""Test replay-only publication using authentic CPU-generated fixture bytes.
A synthetic producer is used only to attack the publication boundary;
it is never an alternate GPU execution path.
"""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
import paper9_gmp_proof_bundle as B

def main():
    source=pathlib.Path(sys.argv[1]); native=pathlib.Path(sys.argv[2]) if len(sys.argv)>2 else None
    receipt=(source/"16.receipt").read_text()
    trace=(source/"16.trace").read_bytes()
    lines=dict((l.split()[0],l.split()[1:]) for l in receipt.splitlines())
    cert=f'CERT digits=16 cutoff={lines["cutoff"][0]} bits={lines["root_bits"][0]} sha={lines["sha"][0]}'
    cases=[("valid",receipt,trace,True,True),
           ("missing-policy",receipt,trace,False,False),
           ("trace-truncated",receipt,trace[:-1],True,False),
           ("trace-trailing",receipt,trace+b"x",True,False)]
    # Change a coordinate while preserving the producer's claimed digit digest.
    # A receipt that is self-consistent at the floor is still not source authority.
    wrong=receipt.replace("prefix "+" ".join(lines["prefix"]),
        "prefix "+str(int(lines["prefix"][0])+1)+" "+" ".join(lines["prefix"][1:]),1)
    cases.append(("wrong-root",wrong,trace,True,False))
    with tempfile.TemporaryDirectory(prefix="paper9-gpu-admission-") as td:
        td=pathlib.Path(td);root=td/"bundles";root.mkdir()
        for name,body,factors,policy,admit in cases:
            producer=td/"producer"
            producer.write_text("#!/usr/bin/env python3\nimport pathlib,sys\n"
                +f"pathlib.Path(sys.argv[2]).write_text({body!r})\n"
                +f"pathlib.Path(sys.argv[3]).write_bytes({factors!r})\n"
                +f"print({cert!r})\n"
                +("print('GPU_ADMISSION policy=independent_replay_pending')\n" if policy else ""))
            producer.chmod(0o700);before=set(root.iterdir())
            try:
                result=B.produce(producer,root,[0,16],"gpu_ntt_device_replay",timeout=30,native_replay=native)
            except (ValueError,OSError,subprocess.CalledProcessError):
                if admit or set(root.iterdir())!=before: raise
            else:
                if not admit or B.verify(root/result["bundle"])!=result["manifest"] or B.verify(root/result["bundle"],native_replay=native)!=result["manifest"]:
                    raise ValueError("invalid replay publication: "+name)
            print("GPU_REPLAY_CONTROL_PASS",name,"native" if native else "python",flush=True)
        if len(list(root.iterdir()))!=1: raise ValueError("unexpected publications")

if __name__=="__main__":
    main()
