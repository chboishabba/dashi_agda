"""Replay original matching and admission proofs before exporting joint cuts.

Usage: python scripts/export_pnp_joint_row_price_20261215.py RAW_DIR > joint.json
RAW_DIR must contain columns.json, incumbent.json, recombined.json,
recombined-retry.json, admission.json, collective-admission.json.
The previous compact count receipt is NOT a substitute for these proof objects.
No new realization oracle is called.
"""
import collections
import json
import sys
from pathlib import Path
from check_pnp_bidi_mixed_owner_gain_20261215 import verify, ids
from check_pnp_bidi_mixed_owner_admission_20261215 import normals, filter_one, verify_filter
from check_pnp_bidi_collective_admission_20261215 import pair_filter, scalar

def export(raw):
    def read(name):
        return json.loads((raw / name).read_text())
    C = read("columns.json")
    X = read("incumbent.json")
    z = read("recombined.json")
    singles = read("admission.json")
    pairs = read("collective-admission.json")
    h = 2166136261
    for c in C:
        assert len(c) == len(set(c)) == 3 and all(0 <= r < 192 for r in c)
        for r in c:
            h = ((h ^ r) * 16777619) & 0xffffffff
    assert h == 2953556593
    assert len(X) == 63 and len({r for j in X for r in C[j]}) == 189
    assert len(z) == 3748
    for q in read("recombined-retry.json"):
        z[q["index"]]["run"] = q["run"]
    N = normals(C)
    S = collections.defaultdict(dict)
    P = collections.defaultdict(dict)
    for q in singles["tests"]:
        if q["run"]["status"] == "EXACT" and len(q["run"]["best"]) + 1 < 64:
            S[q["index"]][q["column"]] = q["run"]
    for q in pairs["tests"]:
        if q["run"]["status"] == "EXACT" and len(q["run"]["best"]) + 2 < 64:
            P[q["index"]][tuple(q["pair"])] = q["run"]
    cuts = []
    paired = []
    T = collections.Counter()
    for f in singles["filters"]:
        i = f["index"]
        e = z[i]
        if not set(f["survivors"]) <= S[i].keys():
            continue
        groups = (X, e["L"], e["R"])
        bank = set().union(*map(set, groups))
        assert e["run"]["status"] == "EXACT" and len(e["run"]["best"]) == 63
        verify(C, *groups, e["run"])
        survivors, _ = filter_one(C, *groups, e["run"], N)
        T["singleScalarChecks"] += verify_filter(C, *groups, e["run"], survivors)
        assert set(ids(survivors)) == set(f["survivors"])
        for j in ids(survivors):
            assert j not in bank
            residual = [[k for k in g if not N[j] >> k & 1] for g in groups]
            verify(C, *residual, S[i][j])
            T["singleReplays"] += 1
        d = 2
        # Candidate closure is only established by a complete filter plus exact
        # proofs of all survivors; unknown tests never yield a demand.
        f2 = next((q for q in pairs["filters"] if q["index"] == i), None)
        if f2 is not None:
            claimed = {(int(j), k) for j, v in f2["survivors"].items() for k in ids(v)}
            if claimed <= P[i].keys():
                survivors2, _ = pair_filter(C, *groups, e["run"], 64, N)
                assert claimed == {(j, k) for j, v in survivors2.items() for k in ids(v)}
                c, count = scalar(C, *groups, e["run"], 64, survivors2, step=1)
                T["pairScalarChecks"] += c
                T["pairCandidates"] += count
                for j, k in sorted(claimed):
                    assert j not in bank and k not in bank and j < k and not N[j] >> k & 1
                    residual = [[v for v in g if not (N[j] | N[k]) >> v & 1] for g in groups]
                    verify(C, *residual, P[i][(j, k)])
                    T["pairReplays"] += 1
                d = 3
                paired.append(i)
        cuts.append(dict(bank=sorted(bank), min=d, index=i))
    assert len(cuts) == len({c["index"] for c in cuts}) == 171
    assert sorted(paired) == [1097, 1098, 2067, 2422, 2465, 2468]
    assert T["pairCandidates"] == 690146 and T["pairReplays"] == 971
    return dict(columns=C, n=192, cuts=cuts, provenance=dict(
        seed=370, fingerprint=h, pairClosed=sorted(paired), work=dict(T)),
        options=dict(nodes=1000, trials=64))

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Proof replay requires assertions enabled")
    print(json.dumps(export(Path(sys.argv[1]))))
