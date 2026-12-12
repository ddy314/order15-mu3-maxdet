#!/usr/bin/env python3
"""Master verification entry point for all computational claims in paper.tex."""
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / "code"
BIN = CODE / "bin"
OUTPUTS = ROOT / "outputs"


def run_step(desc, cmd):
    print(f"==> {desc}")
    t0 = time.time()
    proc = subprocess.run(cmd, cwd=ROOT, check=True)
    dt = time.time() - t0
    print(f"    done in {dt:.2f}s (exit {proc.returncode})")
    return dt


def main():
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    t_total = time.time()
    BIN.mkdir(parents=True, exist_ok=True)
    OUTPUTS.mkdir(parents=True, exist_ok=True)

    timings = {}
    timings["compile_enumerate_components"] = run_step(
        "Compile code/enumerate_components.cpp",
        ["g++", "-O3", "-std=c++17", str(CODE / "enumerate_components.cpp"), "-o", str(BIN / "enumerate_components")],
    )
    timings["compile_verify_orthogonality"] = run_step(
        "Compile code/verify_orthogonality.cpp",
        ["g++", "-O3", "-std=c++17", str(CODE / "verify_orthogonality.cpp"), "-o", str(BIN / "verify_orthogonality")],
    )
    timings["run_enumerate_components"] = run_step(
        "Run Section 3.4 vertex-by-vertex component enumeration",
        [
            str(BIN / "enumerate_components"),
            str(BIN / "components_all.tsv"),
            str(OUTPUTS / "components_summary.json"),
        ],
    )
    timings["run_verify_components_alt"] = run_step(
        "Run Section 3.5 independent graph-first component cross-check",
        [sys.executable, str(CODE / "verify_components_alt.py")],
    )
    timings["run_verify_maximality"] = run_step(
        "Run Sections 3.1-3.3 and 3.5-3.7 exact maximality checks",
        [sys.executable, str(CODE / "verify_maximality.py")],
    )
    timings["run_verify_constructions"] = run_step(
        "Run Section 2/4 constructions, BW(16,10) nonexistence, and 18 extremizer classes",
        [sys.executable, str(CODE / "verify_constructions.py")],
    )
    timings["run_verify_rectangles"] = run_step(
        "Check spectral rectangles and compare the Lean certificates",
        [sys.executable, str(CODE / "verify_rectangles.py")],
    )
    timings["run_verify_equality"] = run_step(
        "Exhaust normalized equality factors and match the Lean representatives",
        [sys.executable, str(CODE / "verify_equality.py")],
    )
    timings["run_verify_orthogonality"] = run_step(
        "Run independent C++ verification of M_3(15) = 9",
        [str(BIN / "verify_orthogonality"), str(OUTPUTS / "orthogonality_m3_15.json")],
    )

    comp_sum = json.loads((OUTPUTS / "components_summary.json").read_text())
    a13_sum = json.loads((OUTPUTS / "a13_max_bound.json").read_text())
    a14_sum = json.loads((OUTPUTS / "a14_twelve_supports.json").read_text())
    a15_sum = json.loads((OUTPUTS / "a15_spectral_duals.json").read_text())
    bw16_sum = json.loads((OUTPUTS / "bw16_10_nonexistence.json").read_text())
    bw25_sum = json.loads((OUTPUTS / "bw25_16.json").read_text())
    ext_sum = json.loads((OUTPUTS / "extremizers_18.json").read_text())
    orth_sum = json.loads((OUTPUTS / "orthogonality_m3_15.json").read_text())

    rectangles = json.loads((OUTPUTS / "a15_rectangles.json").read_text())
    equality = json.loads((OUTPUTS / "equality_search.json").read_text())
    assert rectangles["unordered_pairs"] == a15_sum["equal_spectrum_pairs_count"] == 23
    assert equality["checked_permutation_witnesses"] == 141
    assert equality["classes_including_conjugates"] == ext_sum["total_equivalence_classes"]
    assert a15_sum["inclusive_threshold"] == ext_sum["squared_det_B"]
    assert comp_sum["total_classes_excluding_k1"] == 278669
    assert comp_sum["max_vertices"] == 11
    assert a13_sum["strictly_below_0_955"] is True
    assert a14_sum["strictly_exceeding_support_count"] == 12
    assert a14_sum["all_have_at_least_2_isolates"] is True
    assert a14_sum["all_have_at_least_7_nonsingular_vertices"] is True
    assert a15_sum["isolate_case_survivors"] == 0
    assert a15_sum["surviving_pair"]["status"] == "feasible_K3_6K2_triangle"
    assert bw16_sum["symmetric_16_6_2_design_classes"] == 3
    assert bw16_sum["bw16_10_exists"] is False
    assert bw25_sum["order_W"] == 25 and bw25_sum["weight_W"] == 16
    assert ext_sum["total_equivalence_classes"] == 18
    assert [c["maximum"] for c in orth_sum["cases"]] == [0, 5, 6, 6, 6]
    for case in orth_sum["cases"]:
        witness = case["witness"]
        assert len(witness) == 3 + case["maximum"]
        for i, row in enumerate(witness):
            assert len(row) == 15 and set(row) <= {0, 1, 2}
            for prev in witness[:i]:
                diffs = [(x-y) % 3 for x, y in zip(row, prev)]
                assert all(diffs.count(a) == 5 for a in range(3))

    record = {
        "status": "PASS",
        "total_elapsed_seconds": round(time.time() - t_total, 2),
        "timings_seconds": {k: round(v, 2) for k, v in timings.items()},
        "summary": {
            "component_classes_excluding_k1": comp_sum["total_classes_excluding_k1"],
            "component_max_vertices": comp_sum["max_vertices"],
            "a13_max_bound_over_B": a13_sum["max_bound_over_B_float"],
            "a14_strictly_exceeding_supports": a14_sum["strictly_exceeding_support_count"],
            "a15_isolate_survivors": a15_sum["isolate_case_survivors"],
            "a15_no_isolate_equal_spectrum_pairs": a15_sum["equal_spectrum_pairs_count"],
            "inclusive_squared_threshold": a15_sum["inclusive_threshold"],
            "a15_pairs_excluded_by_rectangles": rectangles["unordered_pairs"] - 1,
            "a15_triangle_pairs": 1,
            "equality_tables": equality["normalized_tables"],
            "bw16_10_designs_checked": bw16_sum["symmetric_16_6_2_design_classes"],
            "bw16_10_exists": bw16_sum["bw16_10_exists"],
            "bw25_16_squared_det_H51": bw25_sum["squared_det_H51"],
            "extremizer_classes": ext_sum["total_equivalence_classes"],
            "orthogonality_capacity_M3_15": 9,
        },
    }
    (OUTPUTS / "verification_record.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"ALL COMPUTATIONS VERIFIED SUCCESSFULLY in {record['total_elapsed_seconds']}s.")


if __name__ == "__main__":
    main()
