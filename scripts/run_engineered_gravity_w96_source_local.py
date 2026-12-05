"""W96 original nonzero F8 source acquisition/replay gate (local, bounded, resumable).

No synthetic source; no projection; no derivative-enclosure or physical admission.
Original owner and W95 diagnostic receiver are unchanged.
"""
import argparse,hashlib,json,os,subprocess,sys
from pathlib import Path
import numpy as np

OWNER="check_f8_original_retarded_all_sector.py"
RECEIVER="check_engineered_gravity_w95_source_compatibility.py"
JET="check_engineered_gravity_w97_source_stress_jet.py"
BULK="check_engineered_gravity_w98_bulk_source_jet.py"
OWNER_BLOB="02de72db39ea27abb598d0f586399f9d1ce3e839"

def git_blob(path):
 b=path.read_bytes()
 return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def atomic(path,record):
 tmp=path.with_suffix(".tmp")
 tmp.write_text(json.dumps(record,indent=2)+"\n");tmp.replace(path)

def run(command,root,log,timeout):
 with log.open("ab") as out:
  out.write((json.dumps(command)+"\n").encode());out.flush()
  try:
   p=subprocess.run(command,cwd=root,stdout=out,stderr=subprocess.STDOUT,timeout=timeout,env={**os.environ,"OPENBLAS_NUM_THREADS":"1","PYTHONDONTWRITEBYTECODE":"1"})
   return p.returncode
  except subprocess.TimeoutExpired:return 124

def main():
 p=argparse.ArgumentParser()
 p.add_argument("--work",type=Path,required=True)
 p.add_argument("--timeout",type=int,default=90)
 p.add_argument("--rounds",type=int,default=1)
 a=p.parse_args()
 if not 0<a.timeout<=90 or not 0<a.rounds<=64:p.error("bounded local timeout <=90s and 1..64 rounds")
 root=Path(__file__).resolve().parent;work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
 assert git_blob(root/OWNER)==OWNER_BLOB,"original source owner changed"
 import check_f8_original_retarded_all_sector as owner
 owner.pins()
 # Original default finite source parameters, one explicitly targeted mode with
 # the original default propagation direction. No interpolation/model change.
 source=work/"source.npz";shared=work/"shared-history.npz";out=work/"w96-source-gate.json";diag=work/"w95-source-receiver.json"
 spec=dict(owner_blob=OWNER_BLOB,receiver_blob=git_blob(root/RECEIVER),jet_blob=git_blob(root/JET),bulk_blob=git_blob(root/BULK),K=40.,cells=128,nh=6,nodes=2,end=1.05,normal_cells=8,source_times=5,mode_k=32.,direction=[1.,2.,3.])
 ledger=dict(spec=spec,status="capture_pending",source_admission=False,derivative_enclosure=False,physical_admission=False)
 if out.exists():
  old=json.loads(out.read_text())
  if old["spec"]!=spec:raise SystemExit("stale capture/receiver identity; use a new work directory")
  ledger["prior_status"]=old["status"]
 cmd=[sys.executable,str(root/OWNER),"source","--work",str(work),"--shared-history",str(shared),"--cutoff","40","--cells","128","--histories","6","--nodes","2","--end","1.05","--normal-cells","8","--source-times","5","--mode-k","32","--direction","1","2","3"]
 ledger["capture_codes"]=[]
 for i in range(a.rounds):
  code=run(cmd,root,work/"capture.log",a.timeout);ledger["capture_codes"].append(code)
  ledger["partial_checkpoint"]=(work/"source.partial.npz").exists()
  ledger["shared_history_exists"]=shared.is_file()
  if source.is_file():ledger["checkpoint_sha256"]=hashlib.sha256(source.read_bytes()).hexdigest()
  ledger["status"]="capture_process_complete" if code==0 else "capture_timeout" if code==124 else "capture_refused"
  atomic(out,ledger)
  if code!=124:break
 if code!=0:raise SystemExit(code)
 with np.load(source,allow_pickle=False) as f:
  config=json.loads(str(f["config"]))
  assert str(f["identity"])==owner.identity(config)
  assert all(config[k]==spec[k] for k in ("K","cells","nh","nodes","end","normal_cells","source_times"))
  assert config["modes"]==[32.]
  assert np.array_equal(f["t"],np.linspace(1,spec["end"],spec["source_times"]))
  assert np.array_equal(f["n"],np.linspace(0,1/8,spec["normal_cells"]+1))
  assert np.array_equal(f["k"],np.array([32.]))
  names=("Q","Q_reduced","T","C","R","gauge_quadratic","gauge_gradient","wall_extrinsic","wall_intrinsic_connection","wall_matter_cross")
  maxima={}
  for name in names:
   arr=f[name];assert arr.shape[:2]==(spec["source_times"],1) and np.isfinite(arr).all(),name
   if name in ("Q","Q_reduced","gauge_quadratic","gauge_gradient"):assert arr.shape[2]==spec["normal_cells"]+1,name
   maxima[name]=float(np.max(abs(arr)))
  assert max(maxima["Q"],maxima["T"])>0,"zero raw source refused"
  ledger.update(identity=str(f["identity"]),source_maxima=maxima,shared_history_digest=config.get("shared_history_digest"))
 assert ledger["shared_history_digest"],"original dense history identity absent"
 digest=hashlib.sha256(source.read_bytes()).hexdigest();ledger.update(source_sha256=digest,status="complete_nonzero_packet")
 atomic(out,ledger)
 diag.unlink(missing_ok=True)
 code=run([sys.executable,str(root/RECEIVER),"--receipt",str(diag),"--source",str(source)],root,work/"receiver.log",a.timeout)
 ledger["receiver_code"]=code
 if code!=0:
  ledger["status"]="receiver_timeout" if code==124 else "receiver_refused";atomic(out,ledger);raise SystemExit(code)
 d=json.loads(diag.read_text());actual=d["actual_source"]
 assert actual is not None and actual["source_sha256"]==digest and actual["identity"]==ledger["identity"]
 assert hashlib.sha256(source.read_bytes()).hexdigest()==digest,"source changed during replay"
 assert not d["source_admission"]
 ledger.update(status="independent_diagnostics_complete",receiver_receipt_sha256=hashlib.sha256(diag.read_bytes()).hexdigest(),ward_max=actual["ward_max"],israel_max=actual["israel_max"],raw_bianchi_max=actual["raw_bianchi_max"],reduced_source_seam_max=actual["reduced_source_seam_max"])
 atomic(out,ledger)
 jet=work/"w97-source-stress-jet.json";jet.unlink(missing_ok=True)
 sh=hashlib.sha256(shared.read_bytes()).hexdigest()
 code=run([sys.executable,str(root/JET),"--receipt",str(jet),"--source",str(source),"--shared",str(shared)],root,work/"stress-jet.log",a.timeout)
 ledger["stress_jet_code"]=code
 if code!=0:
  ledger["status"]="stress_jet_timeout" if code==124 else "stress_jet_refused";atomic(out,ledger);raise SystemExit(code)
 d=json.loads(jet.read_text());actual=d["actual"]
 assert actual is not None and actual["source_sha256"]==digest and actual["shared_sha256"]==sh and actual["identity"]==ledger["identity"]
 assert hashlib.sha256(source.read_bytes()).hexdigest()==digest and hashlib.sha256(shared.read_bytes()).hexdigest()==sh
 assert not d["source_admission"]
 ledger.update(status="independent_diagnostics_and_finite_stress_jet_complete",stress_jet_receipt_sha256=hashlib.sha256(jet.read_bytes()).hexdigest(),finite_stress_jet=True)
 atomic(out,ledger)
 bulk=work/"w98-bulk-source-jet.json";bulk.unlink(missing_ok=True)
 code=run([sys.executable,str(root/BULK),"--receipt",str(bulk),"--source",str(source),"--shared",str(shared)],root,work/"bulk-jet.log",a.timeout)
 ledger["bulk_jet_code"]=code
 if code!=0:
  ledger["status"]="bulk_jet_timeout" if code==124 else "bulk_jet_refused";atomic(out,ledger);raise SystemExit(code)
 d=json.loads(bulk.read_text());actual=d["actual"]
 assert actual is not None and actual["source_sha256"]==digest and actual["shared_sha256"]==sh and actual["identity"]==ledger["identity"]
 assert hashlib.sha256(source.read_bytes()).hexdigest()==digest and hashlib.sha256(shared.read_bytes()).hexdigest()==sh
 assert not d["source_admission"]
 ledger.update(status="finite_stress_and_bulk_jet_diagnostics_complete",bulk_jet_receipt_sha256=hashlib.sha256(bulk.read_bytes()).hexdigest(),finite_bulk_jet_diagnostic=True,bulk_interval_enclosure=False)
 atomic(out,ledger)
 print(json.dumps(ledger,indent=2),flush=True)
if __name__=="__main__":main()
