"""
Piste A : Binaire AVEC retenues (Z) vs Binaire SANS retenues (F_2[T])
Laboratoire expérimental — HarmoniePremier
"""

import math
from typing import List, Tuple


def sieve_z_primes(limit: int) -> bytearray:
    """Crible d'Ératosthène classique dans Z pour n < limit."""
    is_prime = bytearray(b"\x01") * limit
    if limit > 0:
        is_prime[0] = 0
    if limit > 1:
        is_prime[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if is_prime[p]:
            is_prime[p * p : limit : p] = bytearray(len(range(p * p, limit, p)))
    return is_prime


def clmul(a: int, b: int) -> int:
    """Multiplication binaire SANS retenue (polynômes dans F_2[T])."""
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def sieve_f2_irreducibles(max_deg: int) -> bytearray:
    """Crible des polynômes irréductibles dans F_2[T] jusqu'au degré max_deg (n < 2^(max_deg+1))."""
    limit = 1 << (max_deg + 1)
    is_irred = bytearray(b"\x01") * limit
    is_irred[0] = 0
    is_irred[1] = 0

    half_deg = max_deg // 2
    for deg_f in range(1, half_deg + 1):
        f_start = 1 << deg_f
        f_end = 1 << (deg_f + 1)
        for f in range(f_start, f_end):
            if not is_irred[f]:
                continue
            # Tout produit f (x) g avec deg(g) >= deg(f) et deg(f)+deg(g) <= max_deg est réductible
            max_g = (1 << (max_deg - deg_f + 1)) - 1
            for g in range(f, max_g + 1):
                is_irred[clmul(f, g)] = 0
    return is_irred


def mobius(n: int) -> int:
    """Fonction de Möbius mu(n)."""
    if n == 1:
        return 1
    mu = 1
    d = 2
    temp = n
    while d * d <= temp:
        if temp % d == 0:
            temp //= d
            if temp % d == 0:
                return 0
            mu = -mu
        d += 1
    if temp > 1:
        mu = -mu
    return mu


def gauss_irred_count(d: int) -> int:
    """Formule exacte de Gauss pour le nombre d'irréductibles de degré d dans F_2[T]."""
    total = 0
    for k in range(1, d + 1):
        if d % k == 0:
            total += mobius(k) * (1 << (d // k))
    return total // d


def factor_z(n: int) -> List[int]:
    factors = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def factor_f2(n: int, irreds: List[int]) -> List[int]:
    """Factorisation d'un entier vu comme polynôme de F_2[T]."""
    factors = []
    rem = n
    for p in irreds:
        if p.bit_length() - 1 > (rem.bit_length() - 1) // 2:
            break
        while True:
            # Division euclidienne dans F_2[T]
            q, r = divmod_f2(rem, p)
            if r == 0:
                factors.append(p)
                rem = q
            else:
                break
    if rem > 1:
        factors.append(rem)
    return factors


def divmod_f2(a: int, b: int) -> Tuple[int, int]:
    """Division euclidienne dans F_2[T]."""
    deg_b = b.bit_length() - 1
    q = 0
    r = a
    while r and (r.bit_length() - 1) >= deg_b:
        shift = (r.bit_length() - 1) - deg_b
        q ^= 1 << shift
        r ^= b << shift
    return q, r


def main() -> None:
    max_deg = 17  # Jusqu'à n < 2^18 = 262 144
    limit = 1 << (max_deg + 1)

    print(f"Calcul des cribles Z et F_2[T] jusqu'à n < 2^{max_deg+1} = {limit:,}...\n")
    is_prime_z = sieve_z_primes(limit)
    is_irred_f2 = sieve_f2_irreducibles(max_deg)
    small_irreds = [i for i in range(2, 1 << 9) if is_irred_f2[i]]

    # ------------------------------------------------------------------
    # EXPÉRIENCE 1 : Table côte à côte pour n = 2..31
    # ------------------------------------------------------------------
    print("=" * 78)
    print("EXPÉRIENCE 1 : Comparaison directe n = 2..31 (Avec retenues vs Sans retenues)")
    print("=" * 78)
    print(f"{'n':>3} | {'Binaire':>6} | {'Z (avec retenue)':<22} | {'F_2[T] (sans retenue)':<26} | Accord")
    print("-" * 78)
    for n in range(2, 32):
        fz = factor_z(n)
        ff2 = factor_f2(n, small_irreds)
        str_z = "PREMIER" if len(fz) == 1 else " × ".join(map(str, fz))
        str_f2 = "IRRÉDUCTIBLE" if len(ff2) == 1 else " ⊗ ".join(map(str, ff2))
        accord = "OUI" if (len(fz) == 1) == (len(ff2) == 1) else "DIFFÉRENT"
        print(f"{n:>3} | {n:06b} | {str_z:<22} | {str_f2:<26} | {accord}")

    # ------------------------------------------------------------------
    # EXPÉRIENCE 2 : Comptage exact par tranche de bits [2^d, 2^(d+1)[
    # ------------------------------------------------------------------
    print("\n" + "=" * 92)
    print("EXPÉRIENCE 2 : Comptage par tranche de bits [2^d, 2^(d+1)[ (Théorème de Gauss vs Z)")
    print("=" * 92)
    print(
        f"{'d':>2} | {'Tranche':>15} | {'F_2[T]':>7} | {'Gauss':>7} | {'Err F2':>6} | "
        f"{'Z prim':>7} | {'2^d/(d ln2)':>11} | {'Ratio Z/F2':>10}"
    )
    print("-" * 92)
    for d in range(1, max_deg + 1):
        lo, hi = 1 << d, 1 << (d + 1)
        cnt_f2 = sum(is_irred_f2[lo:hi])
        g_exact = gauss_irred_count(d)
        cnt_z = sum(is_prime_z[lo:hi])
        approx_z = (1 << d) / (d * math.log(2))
        ratio = cnt_z / cnt_f2 if cnt_f2 else 0.0
        print(
            f"{d:>2} | [{lo:>6},{hi:>6}[ | {cnt_f2:>7} | {g_exact:>7} | {cnt_f2 - g_exact:>6} | "
            f"{cnt_z:>7} | {approx_z:>11.1f} | {ratio:>10.4f}"
        )
    print(f"Valeur théorique limite du ratio Z / F_2[T] = 1 / ln(2) = {1 / math.log(2):.4f}")

    # ------------------------------------------------------------------
    # EXPÉRIENCE 3 : Test de corrélation — Être irréductible dans F_2[T]
    # aide-t-il à prédire la primalité dans Z ?
    # ------------------------------------------------------------------
    print("\n" + "=" * 92)
    print("EXPÉRIENCE 3 : Corrélation prédictive (F_2[T] irréductible => plus souvent premier dans Z ?)")
    print("=" * 92)
    print(
        f"{'d':>2} | {'P(Z|tous)':>10} | {'P(Z|impair)':>11} | {'P(Z|imp & pop imp)':>18} | "
        f"{'P(Z|F2 irred)':>13} | {'Lift vs impair':>14}"
    )
    print("-" * 92)
    for d in range(6, max_deg + 1):
        lo, hi = 1 << d, 1 << (d + 1)
        total = hi - lo
        z_all = sum(is_prime_z[lo:hi])

        odd_cnt = total // 2
        z_odd = z_all  # tous les premiers >= 64 sont impairs

        odd_oddpop = 0
        z_odd_oddpop = 0
        f2_cnt = 0
        z_and_f2 = 0

        for n in range(lo + 1, hi, 2):  # impairs seulement
            pz = is_prime_z[n]
            if n.bit_count() & 1:
                odd_oddpop += 1
                if pz:
                    z_odd_oddpop += 1
            if is_irred_f2[n]:
                f2_cnt += 1
                if pz:
                    z_and_f2 += 1

        p_all = z_all / total
        p_odd = z_odd / odd_cnt
        p_oop = z_odd_oddpop / odd_oddpop
        p_f2 = z_and_f2 / f2_cnt
        lift = p_f2 / p_odd
        print(
            f"{d:>2} | {p_all:>9.4%} | {p_odd:>10.4%} | {p_oop:>17.4%} | "
            f"{p_f2:>12.4%} | {lift:>13.4f}x"
        )

    # ------------------------------------------------------------------
    # EXPÉRIENCE 4 : Déformation par retenues : Delta = (a * b) - (a (x) b)
    # ------------------------------------------------------------------
    print("\n" + "=" * 80)
    print("EXPÉRIENCE 4 : Déformation par les retenues sur tous les produits a, b dans [2, 255]")
    print("=" * 80)
    total_pairs = 0
    zero_carry_pairs = 0
    max_ratio = 0.0
    sum_rel_shift = 0.0
    even_delta_ok = True
    for a in range(2, 256):
        for b in range(a, 256):
            prod_z = a * b
            prod_f2 = clmul(a, b)
            delta = prod_z - prod_f2
            total_pairs += 1
            if delta == 0:
                zero_carry_pairs += 1
            if delta % 2 != 0:
                even_delta_ok = False
            rel = delta / prod_z
            sum_rel_shift += rel
            if rel > max_ratio:
                max_ratio = rel
    print(f"Paires testées (2 <= a <= b <= 255)    : {total_pairs:,}")
    print(f"Paires avec AUCUNE retenue (a*b = a⊗b) : {zero_carry_pairs:,} ({zero_carry_pairs/total_pairs:.2%})")
    print(f"Delta = (a*b) - (a⊗b) toujours pair ?  : {even_delta_ok}")
    print(f"Part moyenne des retenues (Delta / a*b): {sum_rel_shift/total_pairs:.2%}")
    print(f"Part maximale des retenues             : {max_ratio:.2%}")


if __name__ == "__main__":
    main()
