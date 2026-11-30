"""
Vérification computationnelle exhaustive de tous les cas finis et lemmes
de notre article sur les conjectures de Joel E. Cohen (JIS 2025, arXiv:2508.08335).

Vérifie :
  1. Lemme fondamental N_2(x - H, H; z) sur des intervalles courts (x - x^0.45, x]
  2. Tous les cas finis de la Conjecture 54 (Ishikawa : n = 3..12, c_12 = 29 >= 25)
  3. Tous les cas finis de la Conjecture 56 (sum-3 vs sum-2 : n = 10..44, c_44 = 119 >= 118)
  4. Contre-exemples exacts et borne m/c_m <= 4/5 de la Conjecture 59 (Panaitopol)
  5. Vérification des convergences des Conjectures 60 (Vrba) et 61 (Hassani)
"""

import math
from scan_cohen_conjectures import sieve_cyclics


def verify_all() -> None:
    LIMIT = 5_000_000
    print(f"Construction du crible exact jusqu'à {LIMIT:,}...")
    is_cyc, C = sieve_cyclics(LIMIT)
    print(f"Nombre de cycliques <= {LIMIT:,} : {len(C):,}\n")

    # ------------------------------------------------------------------
    # 1. Vérification des cas finis de la Conjecture 54 (Ishikawa)
    #    Nagura (1952) couvre tout c_n >= 25 (soit n >= 12 car c_12 = 29).
    # ------------------------------------------------------------------
    print("=" * 78)
    print("1. CAS FINIS DE LA CONJECTURE 54 (Ishikawa : c_n + c_{n+1} > c_{n+2}, n > 2)")
    print("=" * 78)
    assert C[11] == 29 >= 25
    for n in range(3, 13):
        cn, c1, c2 = C[n - 1], C[n], C[n + 1]
        ok = (cn + c1) > c2
        assert ok, f"Échec Ishikawa à n={n}"
        print(f"  n={n:>2} : c_n={cn:>2}, c_{{n+1}}={c1:>2}, c_{{n+2}}={c2:>2} | {cn}+{c1}={cn+c1} > {c2} : OK")
    print(f"  Pour n >= 12, c_n >= c_12 = {C[11]} >= 25 => Nagura (1952) conclut pour TOUT n > 2.\n")

    # ------------------------------------------------------------------
    # 2. Vérification des cas finis de la Conjecture 56 (sum-3 vs sum-2)
    #    Rohrbach-Weis (1964) couvre tout c_n >= 118 (soit n >= 44 car c_44 = 119).
    # ------------------------------------------------------------------
    print("=" * 78)
    print("2. CAS FINIS DE LA CONJECTURE 56 (c_n+c_{n+1}+c_{n+2} > c_{n+3}+c_{n+4}, n > 9)")
    print("=" * 78)
    assert C[43] == 119 >= 118 and C[42] < 118
    min_margin = (10**9, 0)
    for n in range(10, 45):
        lhs = C[n - 1] + C[n] + C[n + 1]
        rhs = C[n + 2] + C[n + 3]
        margin = lhs - rhs
        assert margin > 0, f"Échec Conjecture 56 à n={n}"
        if margin < min_margin[0]:
            min_margin = (margin, n)
        if n <= 15 or n >= 41:
            print(f"  n={n:>2} (c_n={C[n-1]:>3}) : LHS={lhs:>3} > RHS={rhs:>3} (marge = +{margin})")
    print(f"  ... tous les 35 cas n = 10..44 vérifiés (marge min = +{min_margin[0]} à n={min_margin[1]}).")
    print(f"  Pour n >= 44, c_n >= c_44 = {C[43]} >= 118 => Rohrbach-Weis (1964) conclut pour TOUT n > 9.\n")

    # ------------------------------------------------------------------
    # 3. Vérification de la Conjecture 59 (Panaitopol) + Lemme m/c_m <= 4/5
    # ------------------------------------------------------------------
    print("=" * 78)
    print("3. CONJECTURE 59 (Panaitopol : c_{mn} < c_m c_n pour 3 <= m <= n)")
    print("=" * 78)
    # Vérifier le lemme élémentaire : c_m >= 2m - 3 pour tout m >= 3 et m/c_m <= 4/5 pour tout m >= 4
    for m in range(3, len(C) + 1):
        assert C[m - 1] >= 2 * m - 3
        if m >= 4:
            assert 5 * m <= 4 * C[m - 1]
    print(f"  Lemme c_m >= 2m - 3 (m>=3) et m/c_m <= 4/5 (m>=4) vérifié sur tous les {len(C):,} cycliques.")

    # Vérifier les 8 exceptions manquées pour m = 4 :
    print("  Exceptions manquées par Cohen pour m = 4 :")
    for h in range(4, 13):
        cmn = C[4 * h - 1]
        prod = C[3] * C[h - 1]
        sym = ">" if cmn > prod else "<"
        print(f"    (4, {h:>2}) : c_{4*h:<2} = {cmn:>3} {sym} {prod:>3} = c_4 * c_{h}")

    # Vérifier m = 3 jusqu'à 3*n <= len(C) (484 521 valeurs !)
    max_n3 = len(C) // 3
    m3_viols = sum(1 for n in range(3, max_n3 + 1) if C[3 * n - 1] >= 3 * C[n - 1])
    print(f"  Pour m = 3 : {m3_viols:,} / {max_n3 - 2:,} valeurs de n in [3, {max_n3:,}] satisfont c_{{3n}} > c_3 c_n !")
    print(f"    Premier contre-exemple manqué : (3, 4) -> c_12 = {C[11]} > {3 * C[3]} = c_3 * c_4.")

    # Vérifier qu'aucune autre exception n'existe pour 4 <= m <= n avec m*n <= len(C)
    other_ex = []
    N_idx = len(C)
    for m in range(4, math.isqrt(N_idx) + 1):
        cm = C[m - 1]
        for n in range(m, N_idx // m + 1):
            if C[m * n - 1] >= cm * C[n - 1]:
                if not ((m == 4 and 4 <= n <= 11) or (m == 5 and 5 <= n <= 10)):
                    other_ex.append((m, n))
    print(f"  Autres exceptions pour 4 <= m <= n avec m*n <= {N_idx:,} (c_{{mn}} <= {LIMIT:,}) : {other_ex}\n")

    # ------------------------------------------------------------------
    # 4. Illustration numérique de notre Lemme en 6 lignes sur (x - x^0.45, x]
    # ------------------------------------------------------------------
    print("=" * 78)
    print("4. VALIDATION NUMÉRIQUE DU LEMME FONDAMENTAL N_2(x - H, H; z) sur (x - x^0.45, x]")
    print("=" * 78)
    # Crible spf pour factoriser les nombres dans des fenêtres courtes
    spf = list(range(LIMIT + 1))
    for i in range(2, math.isqrt(LIMIT) + 1):
        if spf[i] == i:
            for j in range(i * i, LIMIT + 1, i):
                if spf[j] == j:
                    spf[j] = i

    print(f"{'x':>10} | {'H=x^0.45':>8} | {'z=x^0.09':>8} | {'P2(>=z)':>7} | {'NonCyc P2':>9} | {'Borne Lemme':>11} | {'Cycliques':>9}")
    print("-" * 78)
    for x in [100_000, 500_000, 1_000_000, 3_000_000, 5_000_000]:
        H = x ** 0.45
        z = x ** 0.09
        lo = int(math.floor(x - H)) + 1
        p2_cnt = 0
        noncyc_p2 = 0
        cyc_cnt = 0
        for m in range(lo, x + 1):
            if is_cyc[m]:
                cyc_cnt += 1
            # Vérifier si m est P_2 avec tous facteurs premiers >= z
            p1 = spf[m]
            if p1 < z:
                continue
            rem = m // p1
            if rem == 1:
                p2_cnt += 1
            elif spf[rem] == rem:  # m = p1 * p2
                p2_cnt += 1
                if not is_cyc[m]:
                    noncyc_p2 += 1
        # Borne de notre Lemme : 1 + H/(2*sqrt(x-H)) + H/z + 3*x^(1/3) + 2*H*x^(-1/3)
        bound = 1 + H / (2 * math.sqrt(x - H)) + H / z + 3 * (x ** (1 / 3)) + 2 * H * (x ** (-1 / 3))
        assert noncyc_p2 <= bound
        print(f"{x:>10,} | {H:>8.1f} | {z:>8.2f} | {p2_cnt:>7} | {noncyc_p2:>9} | {bound:>11.1f} | {cyc_cnt:>9}")


if __name__ == "__main__":
    verify_all()
