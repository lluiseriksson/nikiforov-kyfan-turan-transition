#!/usr/bin/env python3
"""
Pytest verification suite with adversarial negative controls (Layer 3).
"""
import subprocess
import sys
from fractions import Fraction
import numpy as np
import networkx as nx
import pytest

from verify import verify_zero_float as vzf


def kyfan_np(A: np.ndarray, k: int) -> float:
    sv = np.sort(np.abs(np.linalg.eigvalsh(A)))[::-1]
    return float(np.sum(sv[:k]))


def test_zero_float_script_and_ast():
    assert vzf.check_ast_zero_float(vzf.__file__) == (0, 0, 0)
    res = subprocess.run(
        [sys.executable, "verify/verify_zero_float.py"],
        capture_output=True, text=True, check=True,
    )
    assert "ZERO_FLOAT_ALL_PASS" in res.stdout


def test_hp_check_script():
    res = subprocess.run(
        [sys.executable, "verify/hp_check.py"],
        capture_output=True, text=True, check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_theorem1_exhaustive_small_n():
    """Exhaustively check all K_4-free graphs of order n <= 7: T(n,3) is the UNIQUE maximizer."""
    atlas = nx.graph_atlas_g()
    for n in range(1, 8):
        T = nx.complete_graph(n) if n < 3 else nx.turan_graph(n, 3)
        vT = kyfan_np(nx.to_numpy_array(T), 3)
        maximizers = 0
        for G in atlas:
            if G.number_of_nodes() != n:
                continue
            if G.number_of_edges() > 0:
                if max(len(c) for c in nx.find_cliques(G)) > 3:
                    continue
            v = kyfan_np(nx.to_numpy_array(G), 3)
            assert v <= vT + 1e-11, f"Counterexample at n={n}: {v} > {vT}"
            if abs(v - vT) < 1e-9:
                maximizers += 1
                assert nx.is_isomorphic(G, T)
        assert maximizers == 1


def test_theorem1_r4_exhaustive_small_n():
    """Check all K_5-free graphs of order n <= 7 satisfy ||G||_[4] <= (3/2) n (equality iff n=4, K_4)."""
    atlas = nx.graph_atlas_g()
    for n in range(1, 8):
        for G in atlas:
            if G.number_of_nodes() != n:
                continue
            if G.number_of_edges() > 0:
                if max(len(c) for c in nx.find_cliques(G)) > 4:
                    continue
            v = kyfan_np(nx.to_numpy_array(G), 4)
            assert v <= 1.5 * n + 1e-11
            if abs(v - 1.5 * n) < 1e-9:
                assert n == 4 and G.number_of_edges() == 6


def test_theorem2_witness_82_full_matrix():
    """Construct the FULL 82x82 adjacency matrix of G_5(14,1,16), verify chi=omega=5 and ||G||_[5] > 131.2."""
    sizes = [14, 1, 1, 1, 1, 16, 16, 16, 16]
    cls_of = []
    for c_idx, sz in enumerate(sizes):
        cls_of.extend([c_idx] * sz)
    assert len(cls_of) == 82
    non_adj = {(i, i) for i in range(9)}
    for i in range(1, 5):
        non_adj |= {(0, i), (i, 0), (i, i + 4), (i + 4, i)}
    A = np.zeros((82, 82))
    for u in range(82):
        for v in range(u + 1, 82):
            if (cls_of[u], cls_of[v]) not in non_adj:
                A[u, v] = A[v, u] = 1.0
    # Verify proper 5-coloring
    color_cls = [0, 1, 2, 3, 4, 1, 2, 3, 4]
    for u in range(82):
        for v in range(u + 1, 82):
            if A[u, v] == 1.0:
                assert color_cls[cls_of[u]] != color_cls[cls_of[v]]
    # Verify clique of size 5 exists (hence chi = omega = 5)
    reps = [0, 18, 34, 50, 66]  # one vertex from classes 0, 5, 6, 7, 8
    for i in range(5):
        for j in range(i + 1, 5):
            assert A[reps[i], reps[j]] == 1.0
    kf = kyfan_np(A, 5)
    assert kf > 1.6 * 82 + 1e-3, f"Expected > 131.2, got {kf}"


def test_theorem2_adversarial_negative_control_r_le_4():
    """Adversarial control: for r in {2, 3, 4}, the first-order surplus r^2 - 6r + 6 is STRICTLY NEGATIVE."""
    for r in [2, 3, 4]:
        assert r * r - 6 * r + 6 < 0
        # Verify G_r(20r, 1, 20r-1) stays strictly BELOW Turan 2(1 - 1/r) for r = 2, 3, 4!
        k = r - 1
        N = 20 * r * r
        a, b, c = 20 * r / N, 1.0 / N, (20 * r - 1) / N
        Q = np.array([
            [0.0, 0.0, np.sqrt(k * a * c)],
            [0.0, (k - 1) * b, (k - 1) * np.sqrt(b * c)],
            [np.sqrt(k * a * c), (k - 1) * np.sqrt(b * c), (k - 1) * c],
        ])
        evQ = np.linalg.eigvalsh(Q)
        all_ev = np.concatenate([evQ, [-(b + c)] * (k - 1)])
        sv = np.sort(np.abs(all_ev))[::-1]
        assert float(np.sum(sv[:r])) < 2.0 * (1.0 - 1.0 / r) - 1e-7


def test_theorem3_sylvester_clebsch_and_negative_control():
    """Verify A_{4^k} attains exact ceiling (1+sqrt(r))/2 * r for k=1,2,3 and breaks under entry mutation."""
    H4 = 2 * np.eye(4) - np.ones((4, 4))
    A_cl = np.zeros((16, 16))
    for x in range(16):
        for y in range(16):
            if bin(x ^ y).count("1") in (1, 4):
                A_cl[x, y] = 1.0
    M16 = 2 * A_cl + 2 * np.eye(16) - np.ones((16, 16))
    for k, M in [(1, H4), (2, M16), (3, np.kron(np.kron(H4, H4), H4))]:
        r = 4**k
        A = 0.5 * (np.ones((r, r)) - M)
        assert abs(kyfan_np(A, r) - 0.5 * (1 + np.sqrt(r)) * r) < 1e-9
    # Adversarial negative control: mutating one off-diagonal entry of M16 breaks M16^2 = 16 I
    M16_bad = M16.copy()
    M16_bad[0, 1] = -M16_bad[0, 1]
    M16_bad[1, 0] = -M16_bad[1, 0]
    assert not np.allclose(M16_bad @ M16_bad, 16.0 * np.eye(16))


def test_theorem4_problem332_and_negative_controls():
    """Verify even-r exactness, odd-r C_5 & 8-vertex witnesses, and unrestricted K_t U K_{s,s} negative control."""
    # Even r = 2, 4, 6: exact equality on k * K_{t,t}
    for k in [1, 2, 3]:
        r = 2 * k
        t = 4
        G = nx.disjoint_union_all([nx.complete_bipartite_graph(t, t) for _ in range(k)])
        m = G.number_of_edges()
        assert m == k * t * t
        assert abs(kyfan_np(nx.to_numpy_array(G), r) - np.sqrt(2 * r * m)) < 1e-10

    # Odd r = 3: 8-vertex 15-edge K_4-free witness beats C_5 and T(n,3)
    G8 = nx.Graph()
    G8.add_nodes_from(range(8))
    G8.add_edges_from(vzf.GRAPH8_EDGES)
    assert max(len(c) for c in nx.find_cliques(G8)) == 3
    r8 = kyfan_np(nx.to_numpy_array(G8), 3) / np.sqrt(15)
    assert r8 > (3 + np.sqrt(5)) / np.sqrt(5) > 4 / np.sqrt(3)

    # Adversarial negative control: WITHOUT K_4-freeness, K_t U K_{t-1, t-1} exceeds 61/25 = 2.44!
    t = 120
    G_unres = nx.disjoint_union(nx.complete_graph(t), nx.complete_bipartite_graph(t - 1, t - 1))
    m_u = G_unres.number_of_edges()
    ratio_u = kyfan_np(nx.to_numpy_array(G_unres), 3) / np.sqrt(m_u)
    assert ratio_u > 2.44, f"Expected unrestricted graph > 2.44, got {ratio_u}"

def test_theorem4_connected_odd_r_and_linear_r3_bound():
    """Verify connected r=5 construction (sqrt(2r - 2/r)) and universal r=3 bound ||G||_[3] <= n + m/n."""
    # r = 5 (k = 2): G0 = 2 K_{5q, 5q} U T(5q, 5) with q = 3, plus 2 bridge edges => connected 5-partite!
    r = 5; k = 2; q = 3
    comps = [nx.complete_bipartite_graph(r * q, r * q) for _ in range(k)] + [nx.turan_graph(r * q, r)]
    G0 = nx.disjoint_union_all(comps)
    m0 = G0.number_of_edges()
    assert m0 == (r * (r * r - 1) // 2) * q * q
    # Add 2 bridges linking the 3 components into a connected 5-partite graph
    off1 = 2 * r * q
    off2 = 4 * r * q
    G_conn = G0.copy()
    G_conn.add_edge(0, off1)
    G_conn.add_edge(off1, off2)
    assert nx.is_connected(G_conn)
    kf0 = kyfan_np(nx.to_numpy_array(G0), r)
    kfc = kyfan_np(nx.to_numpy_array(G_conn), r)
    assert abs(kf0 / np.sqrt(m0) - np.sqrt(2 * r - 2.0 / r)) < 1e-10
    assert kfc >= kf0 - np.sqrt(2 * r * 2) - 1e-9

    # Universal linear bound ||G||_[3] <= n + m/n on all graphs of order n <= 7
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if n == 0:
            continue
        m = G.number_of_edges()
        assert kyfan_np(nx.to_numpy_array(G), 3) <= n + m / n + 1e-11
