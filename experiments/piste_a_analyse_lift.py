"""
Analyse de l'anomalie observée dans l'Expérience 3 :
Pourquoi les irréductibles de F_2[T] sont-ils plus souvent premiers dans Z ?
Est-ce un biais de petits facteurs (3, 5, 7, 11, 13...) qui décroît avec d, ou un effet persistant ?
"""

import math
from piste_a_retenues import sieve_z_primes, sieve_f2_irreducibles


def main() -> None:
    max_deg = 18  # n < 2^19 = 524 288
    limit = 1 << (max_deg + 1)
    is_prime_z = sieve_z_primes(limit)
    is_irred_f2 = sieve_f2_irreducibles(max_deg)

    print("1) Taux de divisibilité par 3, 5, 7, 11, 13 dans Z")
    print("   parmi les IMPAIRS vs parmi les IRRÉDUCTIBLES de F_2[T] :")
    print("=" * 96)
    small_primes = [3, 5, 7, 11, 13, 15, 17, 31]
    print(f"{'d':>2} | " + " | ".join(f"p={p:<2} (F2/imp)" for p in [3, 5, 7, 11, 13, 17, 31]))
    print("-" * 96)

    for d in range(8, max_deg + 1):
        lo, hi = 1 << d, 1 << (d + 1)
        f2_nums = [n for n in range(lo + 1, hi, 2) if is_irred_f2[n]]
        n_f2 = len(f2_nums)
        odd_nums = range(lo + 1, hi, 2)
        n_odd = len(odd_nums)

        ratios = []
        for p in [3, 5, 7, 11, 13, 17, 31]:
            rate_f2 = sum(1 for n in f2_nums if n % p == 0) / n_f2
            rate_odd = (1 / p)
            ratios.append(f"{rate_f2 / rate_odd:>11.3f}")
        print(f"{d:>2} | " + " | ".join(ratios))

    print("\n2) Le 'Lift' disparaît-il si on compare UNIQUEMENT aux nombres déjà filtrés")
    print("   (non divisibles par 2, 3, 5, 7, 11, 13, 17, 31 dans Z) ?")
    print("=" * 94)
    print(
        f"{'d':>2} | {'Lift brut (vs imp)':>18} | {'Lift filtré (3,5,7)':>20} | "
        f"{'Lift filtré (<=31)':>19} | {'Nb F2 irred':>11}"
    )
    print("-" * 94)

    filt_small = (3, 5, 7)
    filt_med = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)

    for d in range(8, max_deg + 1):
        lo, hi = 1 << d, 1 << (d + 1)

        odd_tot = odd_z = 0
        f2_tot = f2_z = 0

        s_odd_tot = s_odd_z = 0
        s_f2_tot = s_f2_z = 0

        m_odd_tot = m_odd_z = 0
        m_f2_tot = m_f2_z = 0

        for n in range(lo + 1, hi, 2):
            pz = is_prime_z[n]
            pf2 = is_irred_f2[n]
            odd_tot += 1
            odd_z += pz
            if pf2:
                f2_tot += 1
                f2_z += pz

            if n % 3 and n % 5 and n % 7:
                s_odd_tot += 1
                s_odd_z += pz
                if pf2:
                    s_f2_tot += 1
                    s_f2_z += pz

                if (
                    n % 11
                    and n % 13
                    and n % 17
                    and n % 19
                    and n % 23
                    and n % 29
                    and n % 31
                ):
                    m_odd_tot += 1
                    m_odd_z += pz
                    if pf2:
                        m_f2_tot += 1
                        m_f2_z += pz

        lift_raw = (f2_z / f2_tot) / (odd_z / odd_tot)
        lift_s = (s_f2_z / s_f2_tot) / (s_odd_z / s_odd_tot)
        lift_m = (m_f2_z / m_f2_tot) / (m_odd_z / m_odd_tot)
        print(
            f"{d:>2} | {lift_raw:>17.4f}x | {lift_s:>19.4f}x | "
            f"{lift_m:>18.4f}x | {f2_tot:>11,}"
        )


if __name__ == "__main__":
    main()
