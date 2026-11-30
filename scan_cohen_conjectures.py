"""
Scanner rapide et rigoureux des conjectures de Joel E. Cohen (JIS 2025, arXiv:2508.08335)
sur les nombres cycliques C = {n >= 1 : gcd(n, phi(n)) = 1}
et les nombres cycliques de Sophie Germain SG = {n in C : 2n + 1 in C}.
"""

import math
from typing import List


def sieve_cyclics(limit: int):
    """
    Crible exact de tous les nombres cycliques <= limit.
    Rappel : n est cyclique <=> n est sans facteur carré ET pour tous p, q | n premiers, p ne divise pas q - 1.
    En particulier :
      - 1 et 2 sont cycliques ; tout entier pair > 2 est NON cyclique.
      - Tout nombre premier est cyclique.
    """
    # Calcul du plus petit facteur premier (spf) par crible linéaire/Ératosthène
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i

    is_cyc = bytearray(limit + 1)
    is_cyc[1] = 1
    if limit >= 2:
        is_cyc[2] = 1

    # Pour les impairs n >= 3 :
    # n = p * m où p = spf[n].
    # n est cyclique <=> m est cyclique ET p ne divise pas m ET aucun q | m ne vérifie p | (q - 1)
    # (comme p < q pour tout q | m, q ne peut jamais diviser p - 1 !).
    # Encore plus simple et rapide : calculer phi(n) ou tester directement les facteurs premiers de n !
    # En fait, tester les facteurs premiers de n (très peu de facteurs : en moyenne < 3) est ultra-rapide !
    for n in range(3, limit + 1, 2):
        p = spf[n]
        if p == n:
            is_cyc[n] = 1
            continue
        m = n // p
        if not is_cyc[m]:
            continue
        # m est cyclique et impair ; vérifier p ne divise pas m et p ne divise pas q-1 pour tout q | m
        if m % p == 0:
            continue
        ok = True
        tmp = m
        while tmp > 1:
            q = spf[tmp]
            if (q - 1) % p == 0:
                ok = False
                break
            tmp //= q
        if ok:
            is_cyc[n] = 1

    cyclics = [n for n in range(1, limit + 1) if is_cyc[n]]
    return is_cyc, cyclics


def main() -> None:
    LIMIT = 5_000_000
    print(f"Crible exact des nombres cycliques jusqu'à {LIMIT:,}...")
    is_cyc, C = sieve_cyclics(LIMIT)
    print(f"Trouvé {len(C):,} nombres cycliques (c_1..c_15 = {C[:15]})")

    # Vérifier la cohérence avec les exceptions citées par Cohen : c_3=3, c_5=7, c_11=23
    assert C[0] == 1 and C[2] == 3 and C[4] == 7 and C[10] == 23, "Indexation décalée !"

    # Sophie Germain cycliques : k in C et 2k+1 in C (pour 2k+1 <= LIMIT)
    SG = [c for c in C if (2 * c + 1) <= LIMIT and is_cyc[2 * c + 1]]
    print(f"Trouvé {len(SG):,} nombres cycliques de Sophie Germain (sg_1..sg_15 = {SG[:15]})\n")

    E_GAMMA = math.exp(0.5772156649015328606)

    # 1) C22 : c_{n+1} <= c_n + sqrt(c_n) sauf c_3=3, c_5=7, c_11=23
    viol_22 = []
    # 2) C23 : c_{n+1} <= c_n + (log c_n)^2 sauf c_1=1, c_2=2, c_3=3, c_5=7
    viol_23 = []
    # 3) C24 : c_{n+1} <= c_n + 2*log(c_n) sauf c_1=1, c_5=7
    viol_24 = []
    max_gap_over_log = (0.0, 0, 0, 0)
    # 4) C36 : c_n^(1/n) > c_{n+1}^(1/(n+1)) sauf n=1,2,3,5
    viol_36 = []
    # 5) C37 : c_n^(1/(n-1)) > c_{n+1}^(1/n) pour n > 1
    viol_37 = []
    # 6) C41 : sqrt(c_{n+1}) - sqrt(c_n) < 1
    viol_41 = []
    # 7) C47 : c_{n+1} - c_n < (22/25)*sqrt(c_n)*log(c_n) pour c_n > 3
    viol_47 = []
    # 8) C49 : c_n > e^gamma * n * log(log(log(n))) pour n > 1 (valide dès log log log n > 0, i.e. n >= 16)
    viol_49 = []
    # 9) C50 : c_n > e^gamma * n * (log log log n + log log log log n)
    viol_50 = []
    # 10) C51 : c_n + c_{n+1} > c_{n+2} pour n > 2
    viol_51 = []
    # 11) C53 : c_n + c_{n+1} + c_{n+2} > c_{n+3} + c_{n+4} pour n > 9
    viol_53 = []
    # 12) C54 : (c_1 + ... + c_n) / n < c_n / 2 pour n > 5
    viol_54 = []

    pref_sum = 0
    for idx in range(len(C)):
        n = idx + 1  # index 1-based
        cn = C[idx]
        pref_sum += cn

        if idx + 1 < len(C):
            cnext = C[idx + 1]
            gap = cnext - cn
            lcn = math.log(cn) if cn > 1 else 0.0

            if gap > math.sqrt(cn) and cn not in (3, 7, 23):
                viol_22.append((n, cn, cnext, gap))
            if gap > lcn * lcn and cn not in (1, 2, 3, 7):
                viol_23.append((n, cn, cnext, gap))
            if gap > 2.0 * lcn and cn not in (1, 7):
                if len(viol_24) < 10:
                    viol_24.append((n, cn, cnext, gap, gap / lcn if lcn else 0))
            if cn > 100:
                r = gap / lcn
                if r > max_gap_over_log[0]:
                    max_gap_over_log = (r, n, cn, gap)

            if n not in (1, 2, 3, 5):
                # c_n^(1/n) <= c_{n+1}^(1/(n+1)) <=> (n+1)*log(c_n) <= n*log(c_{n+1})
                if (n + 1) * math.log(cn) <= n * math.log(cnext):
                    if len(viol_36) < 10:
                        viol_36.append((n, cn, cnext))
            if n > 1:
                if n * math.log(cn) <= (n - 1) * math.log(cnext):
                    if len(viol_37) < 10:
                        viol_37.append((n, cn, cnext))
            if math.sqrt(cnext) - math.sqrt(cn) >= 1.0:
                viol_41.append((n, cn, cnext))
            if cn > 3 and gap >= (22.0 / 25.0) * math.sqrt(cn) * lcn:
                viol_47.append((n, cn, cnext, gap))

        if n >= 16:
            llln = math.log(math.log(math.log(n)))
            if cn <= E_GAMMA * n * llln:
                if len(viol_49) < 5:
                    viol_49.append((n, cn, E_GAMMA * n * llln))
            if llln > 0:
                lllln = math.log(llln)
                if cn <= E_GAMMA * n * (llln + lllln):
                    if len(viol_50) < 5:
                        viol_50.append((n, cn, E_GAMMA * n * (llln + lllln)))

        if n > 2 and idx + 2 < len(C):
            if cn + C[idx + 1] <= C[idx + 2]:
                viol_51.append((n, cn, C[idx + 1], C[idx + 2]))
        if n > 9 and idx + 4 < len(C):
            if cn + C[idx + 1] + C[idx + 2] <= C[idx + 3] + C[idx + 4]:
                viol_53.append((n, cn))
        if n > 5:
            if 2 * pref_sum >= n * cn:
                if len(viol_54) < 10:
                    viol_54.append((n, cn, pref_sum / n, cn / 2))

    # 13) C56 (Panaitopol) : 3 <= m <= n, c_{m*n} < c_m * c_n sauf (3,3) et (5, 5..10)
    viol_56 = []
    max_n_idx = len(C)
    for m in range(3, 500):
        cm = C[m - 1]
        for n in range(m, min(max_n_idx // m, 20000) + 1):
            cmn = C[m * n - 1]
            if cmn >= cm * C[n - 1]:
                if (m == 3 and n == 3) or (m == 5 and 5 <= n <= 10):
                    continue
                if len(viol_56) < 15:
                    viol_56.append((m, n, cmn, cm * C[n - 1]))

    # 14) Sophie Germain cycliques : C40 (Firoozbakht SG), C48 (Carneiro SG), C52 (Ishikawa SG), C55 (Dusart-Mandl SG)
    viol_40 = []
    viol_48 = []
    viol_52 = []
    viol_55 = []
    sg_sum = 0
    for idx in range(len(SG)):
        n = idx + 1
        sn = SG[idx]
        sg_sum += sn
        if idx + 1 < len(SG):
            snext = SG[idx + 1]
            gap = snext - sn
            if n not in (1, 2, 3, 5):
                if (n + 1) * math.log(sn) <= n * math.log(snext):
                    if len(viol_40) < 10:
                        viol_40.append((n, sn, snext))
            if sn > 3 and gap >= (22.0 / 25.0) * math.sqrt(sn) * math.log(sn):
                if len(viol_48) < 10:
                    viol_48.append((n, sn, snext, gap))
        if n > 2 and idx + 2 < len(SG):
            if sn + SG[idx + 1] <= SG[idx + 2]:
                viol_52.append((n, sn, SG[idx + 1], SG[idx + 2]))
        if n > 5:
            if 2 * sg_sum >= n * sn:
                if len(viol_55) < 10:
                    viol_55.append((n, sn, sg_sum / n, sn / 2))

    # 15) Proth-Gilbreath C59 (cyclics sans c_1=1) et C60 (SG sans sg_1=1) sur les 5000 premiers termes !
    def check_gilbreath(seq: List[int], k: int):
        row = seq[1 : k + 1]  # omettre le 1er élément (=1)
        for step in range(1, k):
            row = [abs(row[i + 1] - row[i]) for i in range(len(row) - 1)]
            if row[0] != 1:
                return False, step, row[0]
        return True, k, 1

    ok_59 = check_gilbreath(C, 2500)
    ok_60 = check_gilbreath(SG, 2500)

    print("=== RÉSULTATS DU SCAN JUSQU'À 5,000,000 ===")
    print(f"C22 (gap <= sqrt(c_n))             : violations = {len(viol_22)} {viol_22[:5]}")
    print(f"C23 (gap <= (log c_n)^2)           : violations = {len(viol_23)} {viol_23[:5]}")
    print(f"C24 (gap <= 2*log(c_n))            : violations = {len(viol_24)} {viol_24[:5]}")
    print(f"    Max gap / log(c_n) (c_n > 100) : {max_gap_over_log[0]:.4f} à n={max_gap_over_log[1]}, c_n={max_gap_over_log[2]}, gap={max_gap_over_log[3]}")
    print(f"C36 (Firoozbakht 1 cyclics)        : violations = {len(viol_36)} {viol_36[:5]}")
    print(f"C37 (Firoozbakht 2 cyclics)        : violations = {len(viol_37)} {viol_37[:5]}")
    print(f"C40 (Firoozbakht 1 SG cyclics)     : violations = {len(viol_40)} {viol_40[:5]}")
    print(f"C41 (Andrica cyclics)              : violations = {len(viol_41)} {viol_41[:5]}")
    print(f"C47 (Carneiro cyclics)             : violations = {len(viol_47)} {viol_47[:5]}")
    print(f"C48 (Carneiro SG cyclics)          : violations = {len(viol_48)} {viol_48[:5]}")
    print(f"C49 (Rosser cyclics)               : violations = {len(viol_49)} {viol_49[:3]}")
    print(f"C50 (Dusart cyclics)               : violations = {len(viol_50)} {viol_50[:3]}")
    print(f"C51 (Ishikawa cyclics)             : violations = {len(viol_51)} {viol_51[:5]}")
    print(f"C52 (Ishikawa SG cyclics)          : violations = {len(viol_52)} {viol_52[:5]}")
    print(f"C53 (sum3 > sum2 cyclics)          : violations = {len(viol_53)} {viol_53[:5]}")
    print(f"C54 (Dusart-Mandl cyclics)         : violations = {len(viol_54)} {viol_54[:5]}")
    print(f"C55 (Dusart-Mandl SG cyclics)      : violations = {len(viol_55)} {viol_55[:5]}")
    print(f"C56 (Panaitopol cyclics)           : violations = {len(viol_56)} {viol_56[:8]}")
    print(f"C59 (Gilbreath cyclics, k=2500)    : {ok_59}")
    print(f"C60 (Gilbreath SG cyclics, k=2500) : {ok_60}")


if __name__ == "__main__":
    main()
