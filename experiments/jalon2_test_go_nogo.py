"""
Jalon 2 — TEST DÉCISIF « GO / NO-GO »
Hiérarchie de modèles nuls criblés S_{K, Q} (Q = 0, 2, 5, 13, 29, 61, 101)
à densité radiale exacte, avec M = 10 réalisations Monte-Carlo par Q (z-scores exacts).

4 familles d'observables spatiales testées sur les Premiers de Gauss Z[i] (R = 300)
et d'Eisenstein Z[w] (R = 250) :
  1. NND (plus proche voisin : moyenne, max)
  2. Percolation / clusters DBSCAN aux rayons critiques D
  3. Facteur de Fano multi-échelle F(W) corrigé du gradient radial (hyperuniformité)
  4. Fonction d'espace vide / plus grande cavité circulaire (transformée de distance 2D exacte, proxy H_1)
"""

import math
import random
from collections import Counter, defaultdict
from typing import Dict, List, Sequence, Tuple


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
# 1. Idéaux premiers et crible S_{K, Q} dans Z[i] et Z[w]
# ---------------------------------------------------------------------------
def gaussian_ideals(max_q: int, is_p: bytearray) -> List[Tuple[int, int, int]]:
    ideals = [(1, 1, 2)] if max_q >= 2 else []
    for p in range(3, math.isqrt(max_q) + 1, 4):
        if is_p[p]:
            ideals.append((p, 0, p * p))
    for a in range(2, math.isqrt(max_q) + 1):
        for b in range(1, a):
            n = a * a + b * b
            if n > max_q:
                break
            if is_p[n]:
                ideals.append((a, b, n))
                ideals.append((a, -b, n))
    ideals.sort(key=lambda t: t[2])
    return ideals


def eisenstein_ideals(max_q: int, is_p: bytearray) -> List[Tuple[int, int, int]]:
    ideals = [(1, -1, 3)] if max_q >= 3 else []
    for q in range(2, math.isqrt(max_q) + 1):
        if is_p[q] and (q % 3) == 2:
            ideals.append((q, 0, q * q))
    seen = set()
    for b in range(1, int(math.sqrt(max_q / 3.0)) + 2):
        a = 2 * b + 1
        while True:
            n = a * a - a * b + b * b
            if n > max_q:
                break
            if is_p[n] and (n % 3) == 1 and n not in seen:
                seen.add(n)
                ideals.append((a, b, n))
                ideals.append((a, a - b, n))
            a += 1
    ideals.sort(key=lambda t: t[2])
    return ideals


def build_gaussian_universe(R: int, is_p: bytearray, Q_list: Sequence[int]):
    """
    Précalcule tous les sites (a, b) dans le disque R, les vrais premiers de Gauss,
    et pour chaque site la norme du plus petit idéal premier <= max(Q_list) qui le divise
    (ou INF si aucun).
    """
    max_q = max(Q_list)
    ideals = gaussian_ideals(max_q, is_p)
    R2 = R * R
    INF = 10**9

    sites: List[Tuple[float, float]] = []
    min_div: List[int] = []
    prime_indices: List[int] = []

    for a in range(-R, R + 1):
        max_b = math.isqrt(R2 - a * a)
        a2 = a * a
        for b in range(-max_b, max_b + 1):
            if a == 0 and b == 0:
                continue
            n2 = a2 + b * b
            idx = len(sites)
            sites.append((float(a), float(b)))

            # Plus petit idéal premier divisant strictement (a, b) (crible d'Ératosthène : pn < n2)
            md = INF
            for pa, pb, pn in ideals:
                if pn < n2 and (a * pa + b * pb) % pn == 0 and (b * pa - a * pb) % pn == 0:
                    md = pn
                    break
            min_div.append(md)

            if a == 0:
                ab = abs(b)
                if is_p[ab] and (ab & 3) == 3:
                    prime_indices.append(idx)
            elif b == 0:
                aa = abs(a)
                if is_p[aa] and (aa & 3) == 3:
                    prime_indices.append(idx)
            else:
                if is_p[n2]:
                    prime_indices.append(idx)

    return sites, min_div, prime_indices


def build_eisenstein_universe(R: int, is_p: bytearray, Q_list: Sequence[int]):
    max_q = max(Q_list)
    ideals = eisenstein_ideals(max_q, is_p)
    R2 = R * R
    INF = 10**9
    sqrt3_2 = math.sqrt(3.0) / 2.0
    max_b = int(math.floor(2.0 * R / math.sqrt(3.0))) + 1

    sites: List[Tuple[float, float]] = []
    min_div: List[int] = []
    prime_indices: List[int] = []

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
            idx = len(sites)
            sites.append((a - 0.5 * b, b * sqrt3_2))

            md = INF
            for pa, pb, pn in ideals:
                if pn < norm and (a * (pa - pb) + b * pb) % pn == 0 and (b * pa - a * pb) % pn == 0:
                    md = pn
                    break
            min_div.append(md)

            if a == 0 or b == 0 or a == b:
                m = max(abs(a), abs(b))
                if is_p[m] and (m % 3) == 2:
                    prime_indices.append(idx)
            else:
                if is_p[norm]:
                    prime_indices.append(idx)

    return sites, min_div, prime_indices


def sample_from_pools(
    sites: Sequence[Tuple[float, float]],
    pools: Sequence[Sequence[int]],
    prime_ring_counts: Sequence[int],
    rng: random.Random,
) -> List[Tuple[float, float]]:
    out: List[Tuple[float, float]] = []
    for k, cnt in enumerate(prime_ring_counts):
        pool = pools[k]
        if cnt <= 0 or not pool:
            continue
        chosen = pool if cnt >= len(pool) else rng.sample(pool, cnt)
        for i in chosen:
            out.append(sites[i])
    return out


# ---------------------------------------------------------------------------
# 2. Observables spatiales rapides et exactes
# ---------------------------------------------------------------------------
def compute_nnd(points: Sequence[Tuple[float, float]], cell_size: float = 5.0) -> Tuple[float, float, float]:
    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for i, (x, y) in enumerate(points):
        grid[(math.floor(x / cell_size), math.floor(y / cell_size))].append(i)

    dists = []
    for i, (x, y) in enumerate(points):
        cx, cy = math.floor(x / cell_size), math.floor(y / cell_size)
        best = float("inf")
        ring = 0
        while True:
            if ring == 0:
                cells = [(cx, cy)]
            else:
                cells = []
                for dx in range(-ring, ring + 1):
                    cells.append((cx + dx, cy - ring))
                    cells.append((cx + dx, cy + ring))
                for dy in range(-ring + 1, ring):
                    cells.append((cx - ring, cy + dy))
                    cells.append((cx + ring, cy + dy))
            for c in cells:
                b = grid.get(c)
                if not b:
                    continue
                for j in b:
                    if j == i:
                        continue
                    dx = points[j][0] - x
                    dy = points[j][1] - y
                    d2 = dx * dx + dy * dy
                    if d2 < best:
                        best = d2
            if ring >= 1 and best <= (ring * cell_size) ** 2:
                break
            ring += 1
            if ring > 25:
                break
        dists.append(math.sqrt(best))
    dists.sort()
    n = len(dists)
    return sum(dists) / n, dists[int(0.95 * n)], dists[-1]


def compute_percolation(points: Sequence[Tuple[float, float]], D: float) -> Tuple[float, float, float]:
    """Retourne (largest_cluster_frac, isolated_frac, origin_reach)."""
    n = len(points)
    parent = list(range(n))
    size = [1] * n

    def find(u: int) -> int:
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    def union(u: int, v: int) -> None:
        ru, rv = find(u), find(v)
        if ru == rv:
            return
        if size[ru] < size[rv]:
            ru, rv = rv, ru
        parent[rv] = ru
        size[ru] += size[rv]

    D2 = D * D + 1e-9
    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for i, (x, y) in enumerate(points):
        grid[(math.floor(x / D), math.floor(y / D))].append(i)

    offsets = ((1, 0), (-1, 1), (0, 1), (1, 1))
    for (cx, cy), b in grid.items():
        m = len(b)
        for ia in range(m):
            i = b[ia]
            xi, yi = points[i]
            for ib in range(ia + 1, m):
                j = b[ib]
                dx = points[j][0] - xi
                dy = points[j][1] - yi
                if dx * dx + dy * dy <= D2:
                    union(i, j)
        for ox, oy in offsets:
            other = grid.get((cx + ox, cy + oy))
            if not other:
                continue
            for i in b:
                xi, yi = points[i]
                for j in other:
                    dx = points[j][0] - xi
                    dy = points[j][1] - yi
                    if dx * dx + dy * dy <= D2:
                        union(i, j)

    comp = Counter()
    max_r = defaultdict(float)
    orig_roots = set()
    for i, (x, y) in enumerate(points):
        r = find(i)
        comp[r] += 1
        rad = math.hypot(x, y)
        if rad > max_r[r]:
            max_r[r] = rad
        if rad <= D + 1e-6:
            orig_roots.add(r)

    largest = max(comp.values()) / n if comp else 0.0
    isolated = sum(1 for v in comp.values() if v == 1) / n if comp else 0.0
    reach = max((max_r[r] for r in orig_roots), default=0.0)
    return largest, isolated, reach


def precompute_box_expectations(
    sites: Sequence[Tuple[float, float]],
    site_rings: Sequence[int],
    ring_rho: Sequence[float],
    R_safe: float,
    W_list: Sequence[int],
) -> Dict[int, Dict[Tuple[int, int], float]]:
    """
    Pour chaque taille de fenêtre W, précalcule l'espérance exacte mu_b = sum_{z in b} rho(|z|)
    sur toutes les boîtes carrées [bx*W, (bx+1)*W[ x [by*W, (by+1)*W[ entièrement incluses dans B(0, R_safe).
    """
    res: Dict[int, Dict[Tuple[int, int], float]] = {}
    for W in W_list:
        mu_map: Dict[Tuple[int, int], float] = defaultdict(float)
        # Identifier les boîtes entièrement dans B(0, R_safe) (4 coins <= R_safe)
        max_b = int(R_safe // W) + 1
        valid_boxes = set()
        for bx in range(-max_b, max_b + 1):
            for by in range(-max_b, max_b + 1):
                x0, x1 = bx * W, (bx + 1) * W
                y0, y1 = by * W, (by + 1) * W
                if (
                    x0 * x0 + y0 * y0 <= R_safe * R_safe
                    and x1 * x1 + y0 * y0 <= R_safe * R_safe
                    and x0 * x0 + y1 * y1 <= R_safe * R_safe
                    and x1 * x1 + y1 * y1 <= R_safe * R_safe
                ):
                    valid_boxes.add((bx, by))
        for idx, (x, y) in enumerate(sites):
            key = (math.floor(x / W), math.floor(y / W))
            if key in valid_boxes:
                mu_map[key] += ring_rho[site_rings[idx]]
        res[W] = dict(mu_map)
    return res


def compute_fano_multiscale(
    points: Sequence[Tuple[float, float]],
    box_exps: Dict[int, Dict[Tuple[int, int], float]],
    W_list: Sequence[int],
) -> Dict[int, float]:
    """Facteur de Fano corrigé du gradient radial : mean_b (N_b - mu_b)^2 / mu_b."""
    out: Dict[int, float] = {}
    for W in W_list:
        mu_map = box_exps[W]
        counts: Dict[Tuple[int, int], int] = defaultdict(int)
        for x, y in points:
            key = (math.floor(x / W), math.floor(y / W))
            if key in mu_map:
                counts[key] += 1
        tot = 0.0
        for key, mu in mu_map.items():
            if mu > 0:
                diff = counts.get(key, 0) - mu
                tot += (diff * diff) / mu
        out[W] = tot / len(mu_map) if mu_map else 0.0
    return out


def compute_cavity_stats(
    points: Sequence[Tuple[float, float]],
    R_inner: int,
    step: float = 2.0,
) -> Tuple[float, float, float]:
    """
    Fonction d'espace vide (spherical contact distribution / rayon des cavités) :
    sur une grille régulière de pas `step` dans le disque de rayon R_inner,
    calcule la distance au point le plus proche (= rayon du plus grand disque vide centré là).
    Retourne (moyenne, P99, maximum).
    """
    cell = 6.0
    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for i, (x, y) in enumerate(points):
        grid[(math.floor(x / cell), math.floor(y / cell))].append(i)

    radii = []
    R2 = R_inner * R_inner
    n_steps = int(R_inner / step)
    for ix in range(-n_steps, n_steps + 1):
        qx = ix * step
        qx2 = qx * qx
        for iy in range(-n_steps, n_steps + 1):
            qy = iy * step
            if qx2 + qy * qy > R2:
                continue
            cx, cy = math.floor(qx / cell), math.floor(qy / cell)
            best = float("inf")
            ring = 0
            while True:
                if ring == 0:
                    cells = [(cx, cy)]
                else:
                    cells = []
                    for dx in range(-ring, ring + 1):
                        cells.append((cx + dx, cy - ring))
                        cells.append((cx + dx, cy + ring))
                    for dy in range(-ring + 1, ring):
                        cells.append((cx - ring, cy + dy))
                        cells.append((cx + ring, cy + dy))
                for c in cells:
                    b = grid.get(c)
                    if not b:
                        continue
                    for j in b:
                        dx = points[j][0] - qx
                        dy = points[j][1] - qy
                        d2 = dx * dx + dy * dy
                        if d2 < best:
                            best = d2
                if ring >= 1 and best <= (ring * cell) ** 2:
                    break
                ring += 1
                if ring > 20:
                    break
            radii.append(math.sqrt(best))

    radii.sort()
    m = len(radii)
    return sum(radii) / m, radii[int(0.99 * m)], radii[-1]


# ---------------------------------------------------------------------------
# 3. Exécution complète d'un banc d'essai avec z-scores exacts
# ---------------------------------------------------------------------------
def run_benchmark(
    label: str,
    R: int,
    sites: Sequence[Tuple[float, float]],
    min_div: Sequence[int],
    prime_indices: Sequence[int],
    Q_list: Sequence[int],
    D_list: Sequence[float],
    W_list: Sequence[int],
    M_runs: int = 10,
) -> None:
    ring_width = 5.0
    n_rings = int(math.ceil(R / ring_width)) + 1
    site_rings = [min(int(math.hypot(x, y) / ring_width), n_rings - 1) for x, y in sites]
    ring_site_cnt = [0] * n_rings
    for r in site_rings:
        ring_site_cnt[r] += 1

    prime_ring_cnt = [0] * n_rings
    for idx in prime_indices:
        prime_ring_cnt[site_rings[idx]] += 1
    ring_rho = [prime_ring_cnt[k] / ring_site_cnt[k] if ring_site_cnt[k] else 0.0 for k in range(n_rings)]

    prime_xy = [sites[i] for i in prime_indices]
    box_exps = precompute_box_expectations(sites, site_rings, ring_rho, R - 10.0, W_list)
    R_cav = R - 20

    def measure_all(pts: Sequence[Tuple[float, float]]) -> Dict[str, float]:
        nnd_mean, nnd_p95, nnd_max = compute_nnd(pts)
        res = {"nnd_mean": nnd_mean, "nnd_max": nnd_max}
        for D in D_list:
            lg, iso, reach = compute_percolation(pts, D)
            res[f"perc_{D:.2f}_max"] = 100.0 * lg
            res[f"perc_{D:.2f}_reach"] = reach
        fanos = compute_fano_multiscale(pts, box_exps, W_list)
        for W in W_list:
            res[f"fano_{W}"] = fanos[W]
        c_mean, c_p99, c_max = compute_cavity_stats(pts, R_cav, step=2.5)
        res["cav_p99"] = c_p99
        res["cav_max"] = c_max
        return res

    print("\n" + "=" * 106)
    print(f"BANC GO / NO-GO : {label} (R = {R}, N = {len(prime_xy):,} premiers, M = {M_runs} tirages par Q)")
    print("=" * 106)

    # Vérifier la densité de S_{K,Q} vs densité des premiers
    prime_dens = len(prime_xy) / len(sites)
    print(f"Densité globale des vrais premiers sur le réseau : {prime_dens:.4f}")
    for Q in Q_list:
        surv = sum(1 for md in min_div if md > Q)
        print(f"  S_{{K, Q={Q:<3}}} : survie = {surv/len(sites):.4f} (taux d'amincissement p = {len(prime_xy)/surv:.3f}, 1-p = {1 - len(prime_xy)/surv:.3f})")

    obs_prime = measure_all(prime_xy)

    # Pour chaque Q, M_runs tirages indépendants
    null_means: Dict[int, Dict[str, float]] = {}
    null_stds: Dict[int, Dict[str, float]] = {}
    rng = random.Random(2026)

    for Q in Q_list:
        pools: List[List[int]] = [[] for _ in range(n_rings)]
        for idx, md in enumerate(min_div):
            if md > Q:
                pools[site_rings[idx]].append(idx)
        runs = []
        for _ in range(M_runs):
            sample_xy = sample_from_pools(sites, pools, prime_ring_cnt, rng)
            runs.append(measure_all(sample_xy))
        means, stds = {}, {}
        for k in obs_prime:
            vals = [r[k] for r in runs]
            m = sum(vals) / len(vals)
            v = sum((x - m) ** 2 for x in vals) / max(1, len(vals) - 1)
            means[k] = m
            stds[k] = math.sqrt(v)
        null_means[Q] = means
        null_stds[Q] = stds

    # Affichage clair par famille d'observables avec z-score à Q_max !
    Q_max = Q_list[-1]
    headers = ["Observable", "VRAIS"] + [f"Q={Q}" for Q in Q_list] + [f"z(Q={Q_max})"]
    print("\n" + " | ".join(f"{h:>10}" if i > 0 else f"{h:<16}" for i, h in enumerate(headers)))
    print("-" * 106)

    keys_order = (
        ["nnd_mean", "nnd_max"]
        + [f"perc_{D:.2f}_max" for D in D_list]
        + [f"perc_{D:.2f}_reach" for D in D_list]
        + [f"fano_{W}" for W in W_list]
        + ["cav_p99", "cav_max"]
    )
    for k in keys_order:
        v_p = obs_prime[k]
        row = [f"{k:<16}", f"{v_p:>10.3f}"]
        for Q in Q_list:
            row.append(f"{null_means[Q][k]:>10.3f}")
        sd = null_stds[Q_max][k]
        z = (v_p - null_means[Q_max][k]) / sd if sd > 1e-9 else 0.0
        flag = " ***" if abs(z) >= 4.0 else (" *" if abs(z) >= 2.5 else "")
        row.append(f"{z:>+7.2f}σ{flag}")
        print(" | ".join(row))


def main() -> None:
    R_g = 260
    R_e = 220
    is_p = sieve_primes(max(R_g * R_g, R_e * R_e) + 100)

    Q_g = [0, 2, 5, 13, 29, 61, 101]
    sites_g, md_g, pi_g = build_gaussian_universe(R_g, is_p, Q_g)
    run_benchmark(
        label="GAUSS Z[i] (Grille carrée)",
        R=R_g,
        sites=sites_g,
        min_div=md_g,
        prime_indices=pi_g,
        Q_list=Q_g,
        D_list=[2.00, 2.83, 3.17],
        W_list=[6, 12, 24, 48],
        M_runs=8,
    )

    Q_e = [0, 3, 4, 7, 19, 43, 103]
    sites_e, md_e, pi_e = build_eisenstein_universe(R_e, is_p, Q_e)
    run_benchmark(
        label="EISENSTEIN Z[w] (Grille hexagonale)",
        R=R_e,
        sites=sites_e,
        min_div=md_e,
        prime_indices=pi_e,
        Q_list=Q_e,
        D_list=[1.74, 2.00, 2.65],
        W_list=[6, 12, 24, 48],
        M_runs=8,
    )


if __name__ == "__main__":
    main()
