#!/usr/bin/env python3
"""
Independent blind referee computational audit for BCC 30.4 (Calbet's Conjecture, a=4, b>=4).
"""
from math import comb
from itertools import combinations, permutations, product

def calbet_f(a: int, b: int) -> int:
    """Exact RHS of Calbet's Conjecture (arXiv:2409.07216, Section 30.4):
       sum_{i=2}^a 2^{i-2} * C(a+b-2i, a-i)
    """
    assert b >= a >= 2
    return sum((2 ** (i - 2)) * comb(a + b - 2 * i, a - i) for i in range(2, a + 1))

def calbet_construction(a: int, b: int):
    """Verbatim construction from arXiv:2409.07216 Section 30.4."""
    assert b >= a >= 2
    n = a + b - 2
    ground = set(range(1, n + 1))
    fam = []
    for c in range(2, a + 1):
        Pc = {2 * c - 3, 2 * c - 2}
        earlier_pairs = [(2 * d - 3, 2 * d - 2) for d in range(2, c)]
        # Generate all A of size a containing Pc and intersecting each earlier pair in size 1
        # Wait: verify against brute-force enumeration of ALL subsets of ground of size a!
        for A_tup in combinations(range(1, n + 1), a):
            A = frozenset(A_tup)
            if not Pc.issubset(A):
                continue
            if all(len(A & {x, y}) == 1 for (x, y) in earlier_pairs):
                B = frozenset((ground - A) | Pc)
                fam.append((A, B))
    return fam

def verify_calbet_conditions(fam, a: int, b: int):
    """Verbatim check of Calbet's Conjecture conditions."""
    m = len(fam)
    # Also check indices are distinct pairs? Note: I is an index set; in Calbet's condition
    # if (A_i, B_i) = (A_j, B_j) for i != j then A_i & B_j = A_i & B_i <= A_i & B_i, impossible.
    Cs = []
    for idx, (A, B) in enumerate(fam):
        assert len(A) == a, f"A size mismatch at {idx}"
        assert len(B) == b, f"B size mismatch at {idx}"
        C = A & B
        assert len(C) == 2, f"|A&B| != 2 at {idx}"
        Cs.append(C)
    for i in range(m):
        Ai = fam[i][0]
        for j in range(m):
            if i == j:
                continue
            X = Ai & fam[j][1]
            for k in range(m):
                assert not X.issubset(Cs[k]), f"Condition 2 violated: i={i}, j={j}, k={k}"
    return True

def test_algebra():
    for b in range(4, 201):
        lhs = calbet_f(4, b)
        rhs = comb(b + 2, 2) - 1
        assert lhs == rhs, f"Mismatch at b={b}: {lhs} != {rhs}"
        assert lhs == b * (b + 3) // 2
    print("[PASS] Algebraic identity f(4, b) = C(b+2, 2) - 1 = b(b+3)/2 verified for b=4..200")

    # Compare Bollobas bound C(a+b-2, a-2) vs f(a, b) for a=2..6
    print("Gap table: C(a+b-2, a-2) - f(a, b):")
    for a in range(2, 7):
        gaps = [comb(a + b - 2, a - 2) - calbet_f(a, b) for b in range(a, a + 5)]
        print(f"  a={a} (b={a}..{a+4}): {gaps}")

def test_constructions():
    # Brute-force verbatim check for a=4, b=4..9
    for b in range(4, 10):
        fam = calbet_construction(4, b)
        expected = comb(b + 2, 2) - 1
        assert len(fam) == expected, f"b={b}: len={len(fam)} != {expected}"
        assert len(set(fam)) == expected, "Duplicate pairs in construction!"
        verify_calbet_conditions(fam, 4, b)
        print(f"[PASS] Verbatim Calbet construction for (4, {b}): |I| = {len(fam)} = f(4,{b}) = C({b+2},2)-1")

def test_bollobas_swap_proof_small():
    """
    Sanity check the adjacent-swap proof of Bollobas's equality theorem on concrete small cases
    (e.g. (a', b) = (2, 2), (2, 3), (1, 3)) on ground set X with extra dummy element z.
    """
    for ap, b in [(1, 2), (2, 2), (2, 3)]:
        S0 = list(range(ap + b))
        fam = [(frozenset(D), frozenset(set(S0) - set(D))) for D in combinations(S0, ap)]
        assert len(fam) == comb(ap + b, ap)
        # Add an extra element z = ap + b to X
        X = S0 + [ap + b]
        # Check EVERY permutation of X belongs to a UNIQUE E_i
        for pi in permutations(X):
            pos = {v: idx for idx, v in enumerate(pi)}
            hits = [i for i, (D, B) in enumerate(fam)
                    if max(pos[u] for u in D) < min(pos[v] for v in B)]
            assert len(hits) == 1, f"Non-unique hit for {pi}: {hits}"
        print(f"[PASS] Exact permutation partition verified for ({ap},{b}) with extra element z")

if __name__ == "__main__":
    test_algebra()
    test_constructions()
    test_bollobas_swap_proof_small()
