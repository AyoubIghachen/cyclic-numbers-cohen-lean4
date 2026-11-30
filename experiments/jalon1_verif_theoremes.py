"""
Jalon 1 : Vérification numérique complète des Théorèmes 1, 2 et 3
  - Théorème 2 : Formule fermée exacte de l'anisotropie directionnelle A_K(N)
                 vérifiée empiriquement sur les premiers d'Eisenstein Z[w] (R = 600)
  - Théorème 3A : Constante asymptotique exacte C_K de max_{N<=X} A_K(N) / sqrt(ln ln X)
  - Théorème 3B : Proportion asymptotique exacte des cercles isotropes delta_iso(K)
  - Cas singulier d = 7 (O_K = Z[(1+sqrt(-7))/2]) : coexistence de directions interdites
    et autorisées sur le même cercle N = 4, 8, 16...
"""

import math
from collections import defaultdict
from typing import Dict, List, Tuple


EULER_GAMMA = 0.5772156649015328606


def sieve_primes(limit: int) -> bytearray:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return is_p


# ---------------------------------------------------------------------------
# 1. Vérification empirique de A_{Z[w]}(N) sur les premiers d'Eisenstein Z[w]
# ---------------------------------------------------------------------------
def get_eisenstein_prime_ideals(max_norm: int, is_p: bytearray) -> List[Tuple[int, int, int]]:
    """
    Un représentant (a, b, norm) par idéal premier de Z[w] de norme <= max_norm.
      - (1, -1, 3) pour l'idéal ramifié lambda = 1 - w (norme 3)
      - (q, 0, q^2) pour les inertes q == 2 (mod 3)
      - (a, b, p) et (a-b, -b, p) (conjugués) pour les décomposés p == 1 (mod 3)
        Note : conjugué de a + b*w = a + b*w^2 = (a - b) - b*w (même norme a^2 - ab + b^2).
    """
    ideals: List[Tuple[int, int, int]] = [(1, -1, 3)]
    for q in range(2, math.isqrt(max_norm) + 1):
        if is_p[q] and (q % 3) == 2:
            ideals.append((q, 0, q * q))

    # Pour p == 1 (mod 3), trouver une représentation unique (a, b) avec 0 < b < a/2
    # (dans le secteur fondamental d'angle 0 < theta < pi/6 => 0 < b < a et b < a - b => 2b < a)
    # Vérifions : w = e^{2i*pi/3}, donc a + b*w pour a > 0, b > 0 a angle dans ]0, 2pi/3[.
    # Les 6 associés + 2 conjugués forment une orbite de taille 12 pour p == 1 (mod 3).
    # En imposant 0 < b < a et a > 2*b (soit angle dans ]pi/6, pi/3[ ? non : x = a - b/2, y = b*sqrt(3)/2,
    # b < a/2 => tan(theta) = b*sqrt(3)/(2a - b) < sqrt(3)/3 = tan(pi/6), donc 0 < theta < pi/6 !).
    # Exactement 1 représentant par premier p == 1 (mod 3) dans {0 < 2b < a}, et son conjugué est (a-b, -b)
    # ou de façon équivalente dans le même secteur (a, a-b) ! Vérifions :
    # (a + (a-b)w) a norme a^2 - a(a-b) + (a-b)^2 = a^2 - ab + b^2, et est associé à conj(a + b*w) = (a-b) - b*w
    # car (-w^2)*((a-b) - b*w) = (1+w)((a-b)-bw) = (a-b) + (a-2b)w - b*w^2 = (a-b+b) + (a-b)w = a + (a-b)w ! EXACT !
    max_b = int(math.sqrt(max_norm / 3.0)) + 2
    seen_p = set()
    for b in range(1, max_b + 1):
        # a >= 2*b + 1
        a = 2 * b + 1
        while True:
            n = a * a - a * b + b * b
            if n > max_norm:
                break
            if is_p[n] and (n % 3) == 1 and n not in seen_p:
                seen_p.add(n)
                ideals.append((a, b, n))
                ideals.append((a, a - b, n))
            a += 1
    return ideals


def eisenstein_divides(pa: int, pb: int, pnorm: int, da: int, db: int) -> bool:
    """
    Teste si (pa + pb*w) divise (da + db*w) dans Z[w].
    Conjugué de (pa + pb*w) = (pa - pb) - pb*w.
    Produit (da + db*w) * ((pa - pb) - pb*w) :
      terme constant : da*(pa - pb) + db*pb   (car -db*pb*w^2 = db*pb*(1+w))
      terme en w     : db*(pa - pb) - da*pb + db*pb = db*pa - da*pb
    Divisible <=> les deux numérateurs sont divisibles par pnorm.
    """
    num_a = da * (pa - pb) + db * pb
    num_b = db * pa - da * pb
    return (num_a % pnorm == 0) and (num_b % pnorm == 0)


def singular_series_eisenstein(da: int, db: int, ideals: List[Tuple[int, int, int]]) -> Tuple[float, List[str]]:
    prod = 1.0
    divs = []
    for pa, pb, n in ideals:
        if eisenstein_divides(pa, pb, n, da, db):
            prod *= n / (n - 1.0)
            if n <= 100:
                divs.append(f"({pa},{pb})[N={n}]")
        else:
            prod *= (n * (n - 2.0)) / ((n - 1.0) * (n - 1.0))
    return prod, divs


def verify_eisenstein_anisotropy() -> None:
    print("=" * 94)
    print("PARTIE 1 : VÉRIFICATION EMPIRIQUE DU THÉORÈME 2 SUR LES PREMIERS D'EISENSTEIN Z[w]")
    print("=" * 94)
    R = 550
    R_in = 530
    max_norm = R * R + 20
    is_p = sieve_primes(max_norm)

    # Grille indexée par (a, b) dans [-M, M]^2
    M = int(math.ceil(2.0 * R / math.sqrt(3.0))) + 5
    stride = 2 * M + 1
    off = M
    ep_grid = bytearray(stride * stride)
    interior_primes: List[Tuple[int, int]] = []
    ring_p = [0] * (R + 1)
    ring_s = [0] * (R + 1)

    R2 = R * R
    R_in2 = R_in * R_in
    max_b = int(math.floor(2.0 * R / math.sqrt(3.0))) + 1
    total_ep = 0
    for b in range(-max_b, max_b + 1):
        rem = R2 - 0.75 * b * b
        if rem < 0:
            continue
        span = math.sqrt(rem)
        a_min = int(math.ceil(0.5 * b - span))
        a_max = int(math.floor(0.5 * b + span))
        for a in range(a_min, a_max + 1):
            if a == 0 and b == 0:
                continue
            norm = a * a - a * b + b * b
            if norm > R2:
                continue
            rb = math.isqrt(norm)
            ring_s[rb] += 1
            if a == 0 or b == 0 or a == b:
                m = max(abs(a), abs(b))
                is_ep = bool(is_p[m] and (m % 3) == 2)
            else:
                is_ep = bool(is_p[norm])
            if is_ep:
                ep_grid[(a + off) * stride + (b + off)] = 1
                total_ep += 1
                ring_p[rb] += 1
                if norm <= R_in2:
                    interior_primes.append((a, b))

    ring_rho = [ring_p[r] / ring_s[r] if ring_s[r] else 0.0 for r in range(R + 1)]
    ideals = get_eisenstein_prime_ideals(40_000, is_p)
    print(f"Premiers d'Eisenstein dans R = {R} : {total_ep:,} (intérieurs : {len(interior_primes):,})")

    def exp_pairs(d2: int) -> float:
        d = math.sqrt(d2)
        n_ang = 24
        cos_vals = [math.cos(2.0 * math.pi * k / n_ang) for k in range(n_ang)]
        tot = 0.0
        for r in range(1, R_in + 1):
            if not ring_s[r] or not ring_rho[r]:
                continue
            rc = r + 0.5
            avg_s = 0.0
            for c in cos_vals:
                rb = min(R, int(math.sqrt(max(0.0, rc * rc + d2 + 2.0 * rc * d * c))))
                avg_s += ring_rho[rb]
            tot += ring_s[r] * ring_rho[r] * (avg_s / n_ang)
        return tot

    def d6_orbit(da: int, db: int) -> List[Tuple[int, int]]:
        """Orbite sous les 6 unités + conjugaison dans Z[w] (groupe D_6, jusqu'à 12 directions)."""
        # Multiplication par w : (a + b*w)*w = -b + (a - b)*w
        # Conjugaison : (a + b*w) -> (a - b) - b*w
        pts = set()
        for start in [(da, db), (da - db, -db)]:
            x, y = start
            for _ in range(6):
                pts.add((x, y))
                # multiplier par -w (= e^{i*pi/3}) : (x + y*w)*(-w) = y + (y - x)*w
                x, y = y, y - x
        return list(pts)

    # Tester des cercles clés dans Z[w] :
    # N = 49 = 7^2 (premier décomposé au carré => A(49) = 6/5 = 1.2000!)
    # N = 91 = 7 * 13 (sans carré => A(91) = 1.0000!)
    # N = 147 = 3 * 7^2 (A(147) = 6/5 = 1.2000!)
    # N = 169 = 13^2 (A(169) = 12/11 = 1.0909!)
    # N = 196 = 2^2 * 7^2 (A(196) = 6/5 = 1.2000!)
    test_circles = [
        (49, [(7, 0), (8, 3)]),          # (8,3): 64-24+9=49; 8+3w = (3+w)^2 ? (3+w)^2 = 9+6w-1-w = 8+5w -> 64-40+25=49, (8,3) est conjugué
        (91, [(10, 1), (11, 5)]),        # 100-10+1=91 ; 121-55+25=91 (sans carré => isotrope!)
        (147, [(14, 7), (13, 2)]),       # 196-98+49=147 ; 169-26+4=147 (A = 6/5 = 1.2000!)
        (169, [(13, 0), (15, 7)]),       # 169 ; 225-105+49=169 (A = 12/11 = 1.0909!)
        (196, [(14, 0), (16, 6)]),       # 196 ; 256-96+36=196 (A = 6/5 = 1.2000!)
    ]

    print(f"\n{'N':>4} {'d':>6} | {'δ=(a,b)':<9} | {'g_emp':>7} {'S_théo':>7} {'Résidu':>7} | Diviseurs (N<=100)")
    print("-" * 94)
    for norm, vecs in test_circles:
        ex = exp_pairs(norm)
        vals = []
        for da, db in vecs:
            assert da * da - da * db + db * db == norm
            orb = d6_orbit(da, db)
            obs = 0
            for xa, xb in orb:
                for a, b in interior_primes:
                    if ep_grid[(a + xa + off) * stride + (b + xb + off)]:
                        obs += 1
            g_emp = (obs / len(orb)) / ex
            s_theo, divs = singular_series_eisenstein(da, db, ideals)
            vals.append((g_emp, s_theo))
            print(f"{norm:>4} {math.sqrt(norm):>6.3f} | ({da:>2},{db:>2})   | {g_emp:>7.4f} {s_theo:>7.4f} {g_emp/s_theo:>7.4f} | {', '.join(divs)}")
        r_emp = vals[0][0] / vals[1][0]
        r_theo = vals[0][1] / vals[1][1]
        print(f"     -> Anisotropie A_Z[w]({norm}) : empirique = {r_emp:.4f}x | Théorème 2 = {r_theo:.4f}x")
        print("-" * 94)


# ---------------------------------------------------------------------------
# 2. Vérification numérique du Théorème 3A (constante asymptotique exacte C_K)
#    et du Théorème 3B (densité exacte des cercles isotropes delta_iso(K))
# ---------------------------------------------------------------------------
def verify_theorem_3() -> None:
    print("\n" + "=" * 94)
    print("PARTIE 2 : VÉRIFICATION DES THÉORÈMES 3A (CONSTANTE C_K) ET 3B (DENSITÉ ISOTROPE)")
    print("=" * 94)

    P_MAX = 1_000_000
    is_p = sieve_primes(P_MAX)
    primes = [p for p in range(2, P_MAX + 1) if is_p[p]]

    configs = [
        ("Gauss Z[i] (D=-4)", math.pi / 4.0, lambda p: 0 if p == 2 else (1 if p % 4 == 1 else -1)),
        ("Eisenstein Z[w] (D=-3)", math.pi / (3.0 * math.sqrt(3.0)), lambda p: 0 if p == 3 else (1 if p % 3 == 1 else -1)),
    ]

    for name, L1, chi in configs:
        prod_ram = 1.0
        prod_inert = 1.0
        prod_corr = 1.0
        delta_iso_euler = 1.0

        for p in primes:
            c = chi(p)
            if c == 0:
                prod_ram *= (1.0 - 1.0 / p)
            elif c == -1:
                prod_inert *= (1.0 - 1.0 / (p * p))
            else:
                if p >= 3:
                    prod_corr *= 1.0 + 1.0 / (p * (p - 2.0))
                delta_iso_euler *= (1.0 - 1.0 / (p * p))

        C_K = math.sqrt(math.exp(EULER_GAMMA) * L1 * prod_ram * prod_inert) * prod_corr
        print(f"\n[{name}]")
        print(f"  Constante analytique exacte C_K = {C_K:.6f}")

        # Convergence de A_K(N_y) / sqrt(ln ln N_y) vers C_K pour les records de primorielle décomposée au carré
        log_N = math.log(2.0) if "Gauss" in name else 0.0
        A_val = 1.0
        checkpoints = [100, 1_000, 10_000, 100_000, 1_000_000]
        cp_idx = 0
        for p in primes:
            if chi(p) == 1 and p >= 3:
                log_N += 2.0 * math.log(p)
                A_val *= (p - 1.0) / (p - 2.0)
            if cp_idx < len(checkpoints) and p >= checkpoints[cp_idx]:
                ratio = A_val / math.sqrt(math.log(log_N))
                print(f"    y <= {checkpoints[cp_idx]:>9,} : A_K(N) = {A_val:.5f} | A_K/sqrt(ln ln N) = {ratio:.6f} (écart vs C_K : {ratio - C_K:+.6f})")
                cp_idx += 1

        # Vérification Théorème 3B : proportion empirique des cercles isotropes jusqu'à X = 500 000
        X = 500_000
        # Crible de représentabilité et de présence d'un carré de premier décomposé
        adm = bytearray(b"\x01") * (X + 1)
        iso = bytearray(b"\x01") * (X + 1)
        adm[0] = 0
        if "Gauss" in name:
            # Admissible <=> 2 | N et v_q(N) pair pour tout q == 3 (mod 4)
            for n in range(1, X + 1, 2):
                adm[n] = 0
        for p in primes:
            if p > X:
                break
            c = chi(p)
            if c == -1:
                # v_p(N) doit être pair => exclure multiples impairs de p (p^(2k+1) || N)
                pk = p
                while pk <= X:
                    for m in range(pk, X + 1, pk):
                        if (m // pk) % p != 0:
                            adm[m] = 0
                    pk *= p * p
            elif c == 1:
                p2 = p * p
                if p2 <= X:
                    iso[p2 : X + 1 : p2] = bytearray(len(range(p2, X + 1, p2)))

        n_adm = sum(adm)
        n_iso = sum(1 for n in range(1, X + 1) if adm[n] and iso[n])
        emp_iso = n_iso / n_adm
        print(f"  Théorème 3B — Proportion de cercles isotropes (N <= {X:,}) :")
        print(f"    Admissibles = {n_adm:,} | Isotropes = {n_iso:,} | Empirique = {emp_iso:.6f} | Produit eulérien = {delta_iso_euler:.6f}")


# ---------------------------------------------------------------------------
# 3. Vérification du cas singulier d = 7 : O_K = Z[(1 + sqrt(-7)) / 2]
# ---------------------------------------------------------------------------
def verify_heegner_d7() -> None:
    print("\n" + "=" * 94)
    print("PARTIE 3 : CAS SINGULIER HEEGNER d = 7 (O_K = Z[(1+sqrt(-7))/2], 2 décomposé)")
    print("=" * 94)
    # Norme de a + b*w avec w = (1 + sqrt(-7))/2 : N = a^2 + a*b + 2*b^2
    # Idéaux premiers de norme 2 : pi_2 = w (a=0,b=1, N=2) et bar(pi_2) = 1 - w (a=1,b=-1, N=2)
    # Sur le cercle N = 4 :
    #   delta_1 = (2, 0) = 2 = pi_2 * bar(pi_2) : divisible par les DEUX idéaux de norme 2 => S > 0 !
    #   delta_2 = (-2, 1) = w^2 = -2 + w ? Vérif : w^2 = w - 2 => a=-2, b=1, N = 4 - 2 + 2 = 4 !
    #   delta_2 est divisible par w (pi_2) mais PAS par 1-w (bar(pi_2)) => S = 0 !
    R = 120
    max_n = 4 * R * R + 100
    is_p = sieve_primes(max_n)

    # Liste des éléments premiers de O_K (hors axes de 2 ? ici 2 est décomposé, pas inerte !)
    # Un élément x = a + b*w de norme N est premier dans O_K ssi :
    #   - N est un nombre premier rationnel, OU
    #   - x est associé à un premier inerte q (i.e. a=+-q, b=0 avec q premier et (-7/q) = -1)
    primes_set = set()
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            if a == 0 and b == 0:
                continue
            n = a * a + a * b + 2 * b * b
            if n > R * R:
                continue
            if b == 0:
                aa = abs(a)
                # (-7/p) = -1 pour p impair <=> p mod 7 in {3, 5, 6}
                if is_p[aa] and aa > 2 and (aa % 7) in (3, 5, 6):
                    primes_set.add((a, b))
            else:
                if is_p[n]:
                    primes_set.add((a, b))

    c_allowed = sum(1 for (a, b) in primes_set if (a + 2, b) in primes_set)
    c_forbid = sum(1 for (a, b) in primes_set if (a - 2, b + 1) in primes_set)
    print(f"Premiers dans O_Q(sqrt(-7)) pour N <= {R*R:,} : {len(primes_set):,}")
    print(f"Sur le MÊME cercle de rayon d = 2 (norme N = 4) :")
    print(f"  - Direction autorisée δ₁ = 2 = π₂·π̄₂   (a=2, b=0)  : {c_allowed:,} paires de premiers !")
    print(f"  - Direction interdite δ₂ = π₂² = -2+w  (a=-2, b=1) : {c_forbid:,} paires de premiers (uniquement issues de norme 2) !")


if __name__ == "__main__":
    verify_eisenstein_anisotropy()
    verify_theorem_3()
    verify_heegner_d7()
