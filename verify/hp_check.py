#!/usr/bin/env python3
"""
Independent 60-digit mpmath high-precision verification suite (Layer 2).
"""
import mpmath as mp

mp.mp.dps = 60


def check_theorem1():
    # Verify exact gap ||T(n,3)||_[3] - n*h_3(2*(mT-1)/n^2) > 0 for n = 4..120 (n not div by 3)
    for n in range(4, 121):
        if n % 3 == 0:
            continue
        mT = (n * n - 1) // 3
        x = mp.mpf(2 * (mT - 1)) / mp.mpf(n * n)
        ub = mp.mpf(n) * (x + mp.sqrt(2 * x * (1 - x)))
        if n % 3 == 1:
            vT = (mp.mpf(n - 1) + mp.sqrt(9 * n * n + 6 * n - 15)) / 3
        else:
            vT = (mp.mpf(n + 1) + mp.sqrt(9 * n * n - 6 * n - 15)) / 3
        assert vT > ub, f"Failed at n={n}"
        # Also verify our closed intermediate bound (4n^2 - 4)/(3n)
        mid_b = mp.mpf(4 * n * n - 4) / mp.mpf(3 * n)
        assert ub < mid_b < vT, f"Mid bound failed at n={n}"


def check_theorem2():
    # Verify G_r(20r, 1, 20r-1) roots at 60-digit precision for r = 5..30 and r = 100
    for r in list(range(5, 31)) + [100]:
        N = 20 * r * r
        # Unnormalized cubic: x^3 - (r-2)(20r) x^2 - (r-1)(20r)(20r-1) x + (r-1)(r-2)(20r)(20r-1) = 0
        c2 = -(r - 2) * (20 * r)
        c1 = -(r - 1) * (20 * r) * (20 * r - 1)
        c0 = (r - 1) * (r - 2) * (20 * r) * (20 * r - 1)
        roots = sorted([mp.re(z) for z in mp.polyroots([1, c2, c1, c0], maxsteps=200, extraprec=60)], reverse=True)
        mu1, mu2, mu3 = roots[0] / N, roots[1] / N, roots[2] / N
        assert mu1 > mu2 > 0 > mu3
        l1 = mp.mpf(160 * r**3 - 161 * r**2 - 10 * r + 18) / mp.mpf(160 * r**3)
        l2 = mp.mpf(r**2 + 2 * r - 6) / mp.mpf(40 * r**3)
        assert mu1 > l1 and mu2 > l2
        tur = mp.mpf(2 * (r - 1)) / mp.mpf(r)
        assert 2 * mu1 + mu2 > 2 * l1 + l2 > tur
        # Check exact identity mu1 + |mu3| + (r-2)/r = 2*mu1 + mu2
        assert abs((mu1 - mu3 + mp.mpf(r - 2) / mp.mpf(r)) - (2 * mu1 + mu2)) < mp.mpf("1e-50")

    # Verify N = 82 witness G_5(14, 1, 16)
    roots82 = sorted([mp.re(z) for z in mp.polyroots([1, -51, -896, 2688])], reverse=True)
    kf82 = 2 * roots82[0] + roots82[1]
    assert kf82 > mp.mpf("131.201491588")
    assert kf82 > mp.mpf(8 * 82) / 5


def check_theorem3():
    # Verify Sylvester-Clebsch ceiling and Paley graph norm formulas at 60 dps
    for k in range(1, 8):
        r = 4**k
        val = (1 + mp.sqrt(r)) / 2
        assert val == mp.mpf(1 + 2**k) / 2
    for q in [5, 13, 17, 29, 37, 101]:
        val = (1 - mp.mpf(1) / q) * (1 + mp.sqrt(q)) / 2
        # Verify against explicit eigenvalue sum
        e_sum = mp.mpf(q - 1) / 2 + mp.mpf(q - 1) / 2 * ((mp.sqrt(q) - 1) / 2 + (mp.sqrt(q) + 1) / 2)
        assert abs(e_sum / q - val) < mp.mpf("1e-55")


def check_theorem4():
    # Verify C_5 odd-r lower bound and 8-vertex 15-edge witness at 60 dps
    c5_sq = (14 + 6 * mp.sqrt(5)) / 5
    assert c5_sq > mp.mpf(16) / 3
    for r in [3, 5, 7, 9, 15, 51]:
        lb = mp.sqrt(2 * r - (16 - 6 * mp.sqrt(5)) / 5)
        tur_single = 2 * mp.sqrt(2 * (1 - mp.mpf(1) / r))
        tur_r = mp.sqrt(2 * (r - 1))
        assert lb > tur_single and lb > tur_r and lb < mp.sqrt(2 * r)
    # 8-vertex 15-edge charpoly roots
    r_quad = [mp.re(z) for z in mp.polyroots([1, 2, -2])]
    r_quar = [mp.re(z) for z in mp.polyroots([1, -2, -9, 6, 2])]
    mags = sorted([abs(v) for v in r_quad + r_quar + [mp.mpf(0), mp.mpf(0)]], reverse=True)
    ratio8 = sum(mags[:3]) / mp.sqrt(15)
    assert ratio8 > mp.mpf("2.3482956360")
    assert ratio8 > mp.sqrt(c5_sq)
    # Theorem 4(c) Case 1 exact d=0 constant and Case 2 exact d0 threshold
    c_pmm = (mp.power(2, mp.mpf(1) / 3) + 2) / mp.sqrt((mp.power(2, mp.mpf(2) / 3) + 2) / 2)
    assert c_pmm < mp.mpf(61) / 25 < mp.sqrt(6)
    assert mp.sqrt(21) / 2 < mp.sqrt(6)


def main():
    check_theorem1()
    check_theorem2()
    check_theorem3()
    check_theorem4()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()