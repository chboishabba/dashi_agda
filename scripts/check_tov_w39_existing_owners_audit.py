"""W3.9 fail-closed audit of previously existing TOV owner constructors.

Every listed owner must be present byte-identically in the current PR
checkout. Existing symbolic construction does not pay physical endpoints.
"""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
INVENTORY=ROOT/"Artifacts/engineered-gravity/w39_existing_owner_reconciliation_20261129.json"

def main():
    data=json.loads(INVENTORY.read_text())
    assert data["schema"]=="tov-w39-existing-owner-reconciliation-v1"
    owners=data["owners"]
    assert len(owners)>=13
    assert len({o["path"] for o in owners})==len(owners)
    for o in owners:
        assert o["status"] in ("EXISTS","EXISTS_CONDITIONAL")
        assert o["physical_paid"] is False
        assert len(o["git_blob_sha1"])==40
        source=ROOT/o["path"]
        assert source.is_file(),("MISSING",o["path"])
        body=source.read_bytes()
        digest=hashlib.sha1(f"blob {len(body)}\0".encode()+body).hexdigest()
        assert digest==o["git_blob_sha1"],("CHANGED",o["path"],digest)
    welds=data["cross_welds_to_verify"]
    assert {w["id"] for w in welds}=={
        "W39_common_moving_second",
        "W39_exterior_moving_energy",
        "W39_canonical_worldtube_transport"}
    for w in welds:
        assert len(w["already_owned_by"])>=2
        assert all(k in {o["path"] for o in owners} for k in w["already_owned_by"])
        assert (ROOT/w["new_checker"]).is_file()
        assert w["open"] and w["paid"]
    assert len(data["genuinely_open"])>=6
    assert "not exhaustively" in data["master_audit"]
    # Do not permit an arbitrary hand-edited ledger to mark an open item
    # as physically paid merely by swapping human-readable labels.
    assert not any("complete" in o["status"].lower() for o in owners)
    print(f"PASS {len(owners)} existing SHA-pinned TOV owners, three true moving welds")
    print("PASS conditional versus genuine open endpoints retained")
    print("OPEN full harmonic/York/material IBVP, moving GHY/corners and source receivers")

if __name__=="__main__":
    main()
