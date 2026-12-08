"""
Pytest verification and strict AST zero-float / zero-true-division audit
for Cycle #66: Chiral Curvature Rectification in N >= 3 Weyl-Heisenberg QMS.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_and_zero_true_division() -> None:
    """Guarantee scripts/verify_zero_float.py contains ZERO floats, ZERO float/complex calls,
    ZERO numpy/scipy/mpmath imports, and ZERO numeric true-division '/' operators."""
    path = ROOT / "scripts" / "verify_zero_float.py"
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    forbidden_imports = {"numpy", "scipy", "mpmath", "math"}
    forbidden_calls = {"float", "complex", "evalf"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Forbidden float/complex literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                assert root_mod not in forbidden_imports, f"Forbidden import {alias.name} at line {node.lineno}"
        if isinstance(node, ast.ImportFrom) and node.module:
            root_mod = node.module.split(".")[0]
            assert root_mod not in forbidden_imports, f"Forbidden import {node.module} at line {node.lineno}"
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                raise AssertionError(f"Forbidden call {node.func.id}() at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_calls:
                raise AssertionError(f"Forbidden method .{node.func.attr}() at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow Path / "string" only (Pathlib operator); forbid all numeric division
            is_path_div = isinstance(node.right, ast.Constant) and isinstance(node.right.value, str)
            assert is_path_div, f"Forbidden true-division '/' operator at line {node.lineno}"


def test_theorem_1_master_choi_reduction() -> None:
    res = vzf.verify_theorem_1_master_choi_reduction()
    assert res["n2_choi_exact"] is True
    assert res["n2_qubit_cubic_exact"] is True
    assert res["n3_choi_24x24_pairs_exact"] == 64


def test_theorem_2_sylvester_cartan() -> None:
    res = vzf.verify_theorem_2_sylvester_cartan()
    assert res["partitions_checked_N2_to_N8"] == 65


def test_theorem_3_mittag_leffler() -> None:
    res = vzf.verify_theorem_3_mittag_leffler_saturation()
    rows = res["mittag_leffler_k1_to_k6"]
    assert len(rows) == 6
    assert [r["exact_ratio"] for r in rows] == [2, 4, 6, 8, 10, 12]


def test_theorem_4_witness_and_embedding() -> None:
    res = vzf.verify_theorem_4_witness_and_embedding()
    assert res["rayleigh_exact"] == "18472/305"
    assert res["certified_ratio_exact"] == "9236/3965"
    assert res["sos_min_pair_margin"] == 36910701504
    assert res["ldl_all_8_pivots_positive"] is True
    assert res["su3_into_su4_block_exact"] is True
    assert res["wh_n6_subgroup_exact"] is True


def test_theorem_5_c3_rigidity() -> None:
    res = vzf.verify_theorem_5_c3_monochromatic_rigidity()
    assert res["vandermonde_identity_exact"] is True
    assert res["cubic_factorization_exact"] is True
    assert res["asymptotic_saturation_54_exact"] == 54


def test_theorem_6_cubic_trace_conservation() -> None:
    res = vzf.verify_theorem_6_cubic_trace_and_immunity()
    assert res["wh_n3_Tr_B_cubed_zero"] is True
    assert res["wh_n3_Tr_120M_cubed"] > 0
    assert res["wh_n3_Tr_120M_cubed"] + 3 * res["wh_n3_Tr_120M_120K_sq"] == 0
