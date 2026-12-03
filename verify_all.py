#!/usr/bin/env python3
"""Independent exact algebraic verification of the even-degree point-detaching
deformation for compressed Artinian Gorenstein algebras S / Ann(F) (Problem XIX / prob:evenDegree).
Uses ONLY the Python standard library (fractions.Fraction, math).
"""

from fractions import Fraction
import math
import sys


def gen_monomials(n, deg):
    res = []
    def rec(idx, rem, cur):
        if idx == n - 1:
            res.append(tuple(cur + [rem]))
            return
        for k in range(rem, -1, -1):
            rec(idx + 1, rem - k, cur + [k])
    rec(0, deg, [])
    return res


def mul_mon(a, b):
    return tuple(x + y for x, y in zip(a, b))


def diff_coeff(alpha, gamma):
    """Coefficient of y^gamma in d^alpha(y^(alpha+gamma))."""
    c = 1
    for a, g in zip(alpha, gamma):
        for t in range(g + 1, a + g + 1):
            c *= t
    return c


def rref_frac(rows, ncols):
    mat = [[Fraction(x) for x in r] for r in rows]
    nrows = len(mat)
    pivots = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = -1
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1, 1) / mat[r][c]
        mat[r] = [x * inv for x in mat[r]]
        row_r = mat[r]
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                mat[i] = [mat[i][j] - factor * row_r[j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    return mat[:r], pivots


def nullspace_frac(rows, ncols):
    rref, pivots = rref_frac(rows, ncols)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -rref[row_idx][fc]
        basis.append(vec)
    return basis


def make_test_form(n, j):
    """Explicit rational form F in Q[y_1..y_n]_j with nondegenerate middle catalecticant."""
    k = j // 2
    mons_j = gen_monomials(n, j)
    mon_idx = {m: i for i, m in enumerate(mons_j)}
    F = [Fraction(0)] * len(mons_j)
    if j == 4:
        # Inductive family: sum_i 10^(i+1) y_i^4 + sum_{i<l} y_i^2 y_l^2
        for i in range(n):
            m = [0] * n
            m[i] = 4
            F[mon_idx[tuple(m)]] = Fraction(10 ** (i + 1))
            for l in range(i + 1, n):
                m2 = [0] * n
                m2[i] = 2
                m2[l] = 2
                F[mon_idx[tuple(m2)]] = Fraction(1)
    else:
        # Sum of j-th powers of integer points in simplex {a in N^n : sum a_i <= k}
        # plus small perturbation on y_1^j so M_k is Gram-positive-definite!
        pts = []
        def rec(idx, rem, cur):
            if idx == n:
                pts.append(tuple(cur))
                return
            for v in range(rem + 1):
                rec(idx + 1, rem - v, cur + [v])
        rec(0, k, [])
        # For each point p, add (1 + sum_i p_i y_i)^j? Wait: homogeneous of degree j:
        # Evaluate at (1, p_1, ..., p_{n-1})? No, use homogeneous points (p_1 + 1, ..., p_n + 1) or shift!
        # Simpler: points in Z^n with sum |a_i|... wait: any N = C(n+k-1, k) distinct points in P^{n-1}(Q)
        # not on a degree-k hypersurface: take (1, p_2, ..., p_n) for sum_{i=2}^n p_i <= k!
        # Wait: { (1, a_2, ..., a_n) : a_i >= 0, sum a_i <= k } has cardinality C(n-1+k, k) = C(n+k-1, k)!
        # And no nonzero degree-k homogeneous poly in (y_1..y_n) vanishes on all (1, a_2..a_n) with sum a_i <= k!
        # Let's check: dehomogenizing at y_1=1 gives a polynomial of degree <= k in n-1 vars vanishing on the k-simplex!
        # Wait: any polynomial of degree <= k in n-1 vars vanishing on {a in N^{n-1} : sum a_i <= k} is identically 0!
        pts_hom = []
        def rec_h(idx, rem, cur):
            if idx == n - 1:
                pts_hom.append((1,) + tuple(cur))
                return
            for v in range(rem + 1):
                rec_h(idx + 1, rem - v, cur + [v])
        rec_h(0, k, [])
        assert len(pts_hom) == len(gen_monomials(n, k))
        fact_j = math.factorial(j)
        for pt in pts_hom:
            # add (pt . y)^j = sum_{|alpha|=j} (j! / alpha!) pt^alpha y^alpha
            for idx, alpha in enumerate(mons_j):
                coeff = Fraction(fact_j)
                for a, p_val in zip(alpha, pt):
                    coeff /= math.factorial(a)
                    coeff *= (p_val ** a)
                F[idx] += coeff
        # Add y_1^j so c_k is guaranteed nonzero (still positive definite Gram matrix!)
        F[mon_idx[(j,) + (0,) * (n - 1)]] += Fraction(1)
    return F


def verify_case(n, j, max_check_deg=None):
    assert j % 2 == 0 and j >= 4
    k = j // 2
    if max_check_deg is None:
        max_check_deg = j + 2

    mons = {d: gen_monomials(n, d) for d in range(max_check_deg + 1)}
    mon_idx = {d: {m: i for i, m in enumerate(mons[d])} for d in range(max_check_deg + 1)}
    F = make_test_form(n, j)

    # 1. Verify middle catalecticant M_k(F) is invertible and c_k != 0
    sk = len(mons[k])
    Mk = [
        [Fraction(diff_coeff(mul_mon(a, b), (0,) * n)) * F[mon_idx[j][mul_mon(a, b)]] for b in mons[k]]
        for a in mons[k]
    ]
    aug_Mk = [Mk[r][:] + [Fraction(1 if c == r else 0) for c in range(sk)] for r in range(sk)]
    rref_Mk, piv_Mk = rref_frac(aug_Mk, 2 * sk)
    assert len(piv_Mk) == sk, f"M_k singular for (n={n}, j={j})"
    inv_Mk = [row[sk:] for row in rref_Mk]

    idx_x1k = mon_idx[k][(k,) + (0,) * (n - 1)]
    u0 = [inv_Mk[r][idx_x1k] for r in range(sk)]
    ck = u0[idx_x1k]
    assert ck != 0, f"c_k = 0 for (n={n}, j={j})"

    # Check (u0 * h) o F == coeff(x_1^k in h) for all h in mons[k]
    for h_idx, h in enumerate(mons[k]):
        val = sum(u0[r] * Mk[r][h_idx] for r in range(sk))
        expected = Fraction(1) if h_idx == idx_x1k else Fraction(0)
        assert val == expected

    # 2. Compute I = Ann(F) in degrees k+1 .. j+1, verify Hilbert function & degree d
    d_expected = 2 * sum(len(mons[d]) for d in range(k)) + sk
    I_basis = {}
    for deg in range(k + 1, j + 2):
        if deg > j:
            # I_deg = S_deg
            I_basis[deg] = [[Fraction(1 if i == r else 0) for i in range(len(mons[deg]))] for r in range(len(mons[deg]))]
        else:
            mat = [
                [Fraction(diff_coeff(a, g)) * F[mon_idx[j][mul_mon(a, g)]] for a in mons[deg]]
                for g in mons[j - deg]
            ]
            I_basis[deg] = nullspace_frac(mat, len(mons[deg]))
            assert len(I_basis[deg]) == len(mons[deg]) - len(mons[j - deg])

    # Check g_0 in I_{k+1} with coeff(x_1^{k+1}) == 1
    sk1 = len(mons[k + 1])
    idx_x1k1 = mon_idx[k + 1][(k + 1,) + (0,) * (n - 1)]
    Ik1 = I_basis[k + 1]
    piv_g = next((i for i, v in enumerate(Ik1) if v[idx_x1k1] != 0), None)
    assert piv_g is not None, f"No g_0 with x_1^(k+1) in I_{k+1}"
    g0 = [x / Ik1[piv_g][idx_x1k1] for x in Ik1[piv_g]]

    # Build generators of I_t at t=1: (g0 + u0) together with I'_m (k+1 <= m <= j+1)
    all_mons = []
    for d in range(max_check_deg + 1):
        all_mons.extend(mons[d])
    all_idx = {m: i for i, m in enumerate(all_mons)}
    num_m = len(all_mons)

    gens_t1 = []
    p0 = {mons[k + 1][i]: c for i, c in enumerate(g0) if c != 0}
    for i, c in enumerate(u0):
        if c != 0:
            p0[mons[k][i]] = p0.get(mons[k][i], Fraction(0)) + c
    gens_t1.append((k + 1, p0))

    for deg in range(k + 1, j + 2):
        idx_x1d = mon_idx[deg][(deg,) + (0,) * (n - 1)]
        # Pivot element in I_deg with x_1^deg != 0 (either x_1^{deg-k-1}*g0 or from I_basis[deg])
        # Better: directly take I'_deg = kernel of coeff(x_1^deg) on I_basis[deg]!
        piv_d = next(i for i, v in enumerate(I_basis[deg]) if v[idx_x1d] != 0)
        gd = [x / I_basis[deg][piv_d][idx_x1d] for x in I_basis[deg][piv_d]]
        for i, v in enumerate(I_basis[deg]):
            if i == piv_d:
                continue
            coeff = v[idx_x1d]
            hp = [v[t] - coeff * gd[t] for t in range(len(mons[deg]))]
            assert hp[idx_x1d] == 0
            poly = {mons[deg][t]: c for t, c in enumerate(hp) if c != 0}
            if poly:
                gens_t1.append((deg, poly))

    # 3. Verify dim(S / I_{t=1}) == d_expected stabilizes up to max_check_deg
    rows = []
    for gdeg, poly in gens_t1:
        for mult_deg in range(max_check_deg - gdeg + 1):
            for m in mons[mult_deg]:
                row = [Fraction(0)] * num_m
                for gm, gc in poly.items():
                    row[all_idx[mul_mon(gm, m)]] = gc
                rows.append(row)
    _, piv_I1 = rref_frac(rows, num_m)
    quot_dim = num_m - len(piv_I1)
    assert quot_dim == d_expected, f"Expected quot_dim {d_expected}, got {quot_dim}"

    # 4. Verify p_1 = (-ck, 0, ..., 0) is a smooth simple point of V(I_{t=1}) (Jacobian rank = n)
    p1 = (-ck,) + (Fraction(0),) * (n - 1)
    assert p1[0] != 0
    jac_rows = []
    for _, poly in gens_t1:
        # evaluate poly at p1
        val_p1 = Fraction(0)
        grad = [Fraction(0)] * n
        for m, c in poly.items():
            # prod p1_i^{m_i}
            term = c
            for xi, mi in zip(p1, m):
                term *= (xi ** mi)
            val_p1 += term
            for v in range(n):
                if m[v] > 0:
                    gterm = c * m[v]
                    for idx_x, (xi, mi) in enumerate(zip(p1, m)):
                        pow_e = mi - 1 if idx_x == v else mi
                        gterm *= (xi ** pow_e)
                    grad[v] += gterm
        assert val_p1 == 0, f"Generator does not vanish at p1!"
        jac_rows.append(grad)
    _, piv_jac = rref_frac(jac_rows, n)
    assert len(piv_jac) == n, f"Jacobian at p1 has rank {len(piv_jac)} < {n}"

    # 5. Construct tildeF_1, verify I_{t=1} <= Ann(tildeF_1), and verify dim(S o tildeF_1) == d - 1
    mons_le_j = []
    for d in range(j + 1):
        mons_le_j.extend(mons[d])
    idx_le_j = {m: i for i, m in enumerate(mons_le_j)}
    num_le_j = len(mons_le_j)

    tildeF = [Fraction(0)] * num_le_j
    for idx, m in enumerate(mons[j]):
        tildeF[idx_le_j[m]] = F[idx]
    ck_pow_inv = Fraction(1, 1) / (ck ** (j + 1))
    for r in range(j + 1):
        coeff = (((-ck) ** r) * ck_pow_inv) / Fraction(math.factorial(r))
        tildeF[idx_le_j[(r,) + (0,) * (n - 1)]] -= coeff

    # Check every generator of I_{t=1} annihilates tildeF
    for _, poly in gens_t1:
        for gamma in mons_le_j:
            val = Fraction(0)
            for alpha, ca in poly.items():
                beta = mul_mon(alpha, gamma)
                if sum(beta) <= j:
                    val += ca * Fraction(diff_coeff(alpha, gamma)) * tildeF[idx_le_j[beta]]
            assert val == 0, f"Generator fails to annihilate tildeF!"

    # Compute rank of Hankel matrix of tildeF = dim(S o tildeF)
    H_rows = []
    for alpha in mons_le_j:
        row = []
        for gamma in mons_le_j:
            beta = mul_mon(alpha, gamma)
            if sum(beta) > j:
                row.append(Fraction(0))
            else:
                row.append(Fraction(diff_coeff(beta, (0,) * n)) * tildeF[idx_le_j[beta]])
        H_rows.append(row)
    _, piv_H = rref_frac(H_rows, num_le_j)
    dim_tildeF = len(piv_H)
    assert dim_tildeF == d_expected - 1, f"Expected dim(S o tildeF) = {d_expected - 1}, got {dim_tildeF}"

    print(
        f"[PASS] (n={n}, j={j}): d={d_expected}, det(Mk)!=0, ck={ck}, "
        f"dim(S/I_1)={quot_dim}, Jac_rank(p_1)={len(piv_jac)}/{n}, dim(S o tildeF_1)={dim_tildeF}=d-1"
    )


def main():
    cases = [
        (2, 4, 6),
        (3, 4, 6),
        (4, 4, 6),
        (5, 4, 6),
        (2, 6, 8),
        (3, 6, 8),
        (4, 6, 7),
    ]
    for n, j, mdeg in cases:
        verify_case(n, j, max_check_deg=mdeg)
    print("ALL EXACT RATIONAL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
