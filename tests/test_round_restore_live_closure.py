from scripts.round_restore_live_closure import restoration_closure


def test_recovers_transitive_cycle_once_and_keeps_live_modules():
    deps = {
        "DASHI.A": ["DASHI.B", "DASHI.Live", "Agda.Builtin.Nat"],
        "DASHI.B": ["DASHI.C"],
        "DASHI.C": ["DASHI.A"],
    }
    reads = []

    def read(module):
        reads.append(module)
        return deps[module]

    selected, unknown = restoration_closure(
        [("DASHI.A", "DASHI.Live")], {"DASHI.Live"}, deps, read)
    assert selected == {"DASHI.A": "DASHI.Live",
                        "DASHI.B": "DASHI.A", "DASHI.C": "DASHI.B"}
    assert unknown == {}
    assert reads == ["DASHI.A", "DASHI.B", "DASHI.C"]


def test_unknown_dependency_retains_all_importers():
    deps = {"DASHI.A": ["DASHI.Missing"]}
    selected, unknown = restoration_closure(
        [("DASHI.Missing", "DASHI.Live"), ("DASHI.A", "DASHI.Live")],
        {"DASHI.Live"}, deps, deps.__getitem__)
    assert selected == {"DASHI.A": "DASHI.Live"}
    assert set(unknown["DASHI.Missing"]) == {"DASHI.Live", "DASHI.A"}
