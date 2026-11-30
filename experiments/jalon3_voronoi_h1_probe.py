"""
Jalon 3 — DERNIER TEST DÉCISIF (OPTION 1) :
Géométrie exacte des cellules de Voronoï + Homologie Persistante exacte (H_0 et H_1, Complexe Alpha 2D)
sur les Premiers de Gauss Z[i] et d'Eisenstein Z[w] vs la hiérarchie de modèles nuls criblés S_{K, Q}.

Fenêtre loin de l'origine ([180, 290]^2 pour Gauss, [180, 275]^2 pour Eisenstein) afin que :
  1. Tous les points aient norme N >= 64 800 (sqrt(N) >= 254 >> Q_max = 67),
     donc AUCUN artefact où S_{K,Q} coïnciderait déjà avec les vrais premiers !
  2. La densité radiale soit quasi uniforme (et malgré tout calibrée par anneaux exacts).
  3. Zéro effet de bord sur Voronoï (seules les cellules strictement intérieures sont mesurées).
"""

import math
import random
from collections import defaultdict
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


# ---------------------------------------------------------------------------
# 1. Triangulation de Delaunay 2D exacte (Bowyer-Watson + perturbation symbolique)
# ---------------------------------------------------------------------------
def circumcircle(ax: float, ay: float, bx: float, by: float, cx: float, cy: float) -> Tuple[float, float, float]:
    """Retourne (ux, uy, r^2) du cercle circonscrit au triangle (a, b, c)."""
    d = 2.0 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by))
    if abs(d) < 1e-12:
        return 0.0, 0.0, 1e30
    a2 = ax * ax + ay * ay
    b2 = bx * bx + by * by
    c2 = cx * cx + cy * cy
    ux = (a2 * (by - cy) + b2 * (cy - ay) + c2 * (ay - by)) / d
    uy = (a2 * (cx - bx) + b2 * (ax - cx) + c2 * (bx - ax)) / d
    dx = ax - ux
    dy = ay - uy
    return ux, uy, dx * dx + dy * dy


def delaunay_bowyer_watson(pts: Sequence[Tuple[float, float]], seed: int = 7) -> List[Tuple[int, int, int]]:
    """
    Calcule la triangulation de Delaunay exacte de `pts` via Bowyer-Watson
    avec micro-perturbation 1e-7 pour lever proprement les dégénérescences cocirculaires des réseaux.
    """
    n = len(pts)
    rng = random.Random(seed)
    # Coordonnées légèrement perturbées pour triangulation sans dégénérescence
    xs = [p[0] + (rng.random() - 0.5) * 1e-6 for p in pts]
    ys = [p[1] + (rng.random() - 0.5) * 1e-6 for p in pts]

    min_x, max_x = min(xs), max(xs)
    min_y, max_y = min(ys), max(ys)
    dx = max_x - min_x
    dy = max_y - min_y
    delta = max(dx, dy, 1.0) * 10.0
    mid_x = 0.5 * (min_x + max_x)
    mid_y = 0.5 * (min_y + max_y)

    # Super-triangle (indices n, n+1, n+2)
    xs.extend([mid_x - 2.0 * delta, mid_x, mid_x + 2.0 * delta])
    ys.extend([mid_y - delta, mid_y + 2.0 * delta, mid_y - delta])

    # Liste des triangles actifs : (i, j, k, ux, uy, r2, r)
    ux0, uy0, r20 = circumcircle(xs[n], ys[n], xs[n + 1], ys[n + 1], xs[n + 2], ys[n + 2])
    triangles: List[Tuple[int, int, int, float, float, float, float]] = [
        (n, n + 1, n + 2, ux0, uy0, r20, math.sqrt(r20))
    ]

    # Ordre d'insertion par x croissant (réduit considérablement le nb de triangles actifs inspectés)
    order = sorted(range(n), key=lambda i: (xs[i], ys[i]))
    completed: List[Tuple[int, int, int]] = []

    for idx in order:
        px, py = xs[idx], ys[idx]
        bad_edges: Dict[Tuple[int, int], int] = {}
        next_active = []

        for tri in triangles:
            i, j, k, ux, uy, r2, r = tri
            # Comme les points sont insérés par x croissant :
            # si ux + r < px, aucun futur point ne pourra jamais entrer dans ce cercle circonscrit !
            if ux + r < px:
                if i < n and j < n and k < n:
                    completed.append((i, j, k))
                continue
            dxp = px - ux
            dyp = py - uy
            if dxp * dxp + dyp * dyp < r2:
                # Mauvais triangle -> ses arêtes forment la cavité polygonale
                for u, v in ((i, j), (j, k), (k, i)):
                    e = (u, v) if u < v else (v, u)
                    bad_edges[e] = bad_edges.get(e, 0) + 1
            else:
                next_active.append(tri)

        for (u, v), cnt in bad_edges.items():
            if cnt == 1:
                ux, uy, r2 = circumcircle(xs[u], ys[u], xs[v], ys[v], px, py)
                next_active.append((u, v, idx, ux, uy, r2, math.sqrt(r2)))
        triangles = next_active

    for i, j, k, *_ in triangles:
        if i < n and j < n and k < n:
            completed.append((i, j, k))

    return completed


# ---------------------------------------------------------------------------
# 2. Géométrie de Voronoï + Homologie Persistante exacte (H_0, H_1) sur Complexe Alpha
# ---------------------------------------------------------------------------
def analyze_voronoi_and_persistence(
    pts: Sequence[Tuple[float, float]],
    box_min_x: float,
    box_max_x: float,
    box_min_y: float,
    box_max_y: float,
    margin: float = 12.0,
) -> Dict[str, float]:
    n = len(pts)
    tris = delaunay_bowyer_watson(pts)
    n_t = len(tris)

    # 1) Calcul exact des centres et rayons circonscrits sur les VRAIES coordonnées
    tri_cc: List[Tuple[float, float, float]] = []  # (ux, uy, alpha_t = R_circ)
    edge_tris: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    vert_tris: List[List[int]] = [[] for _ in range(n)]

    for t_idx, (i, j, k) in enumerate(tris):
        ax, ay = pts[i]
        bx, by = pts[j]
        cx, cy = pts[k]
        ux, uy, r2 = circumcircle(ax, ay, bx, by, cx, cy)
        r = math.sqrt(r2)
        tri_cc.append((ux, uy, r))
        vert_tris[i].append(t_idx)
        vert_tris[j].append(t_idx)
        vert_tris[k].append(t_idx)
        for u, v in ((i, j), (j, k), (k, i)):
            e = (u, v) if u < v else (v, u)
            edge_tris[e].append(t_idx)

    # 2) Filtration Alpha exacte de chaque arête e = (u, v)
    edge_alpha: Dict[Tuple[int, int], float] = {}
    for (u, v), inc in edge_tris.items():
        ux, uy = pts[u]
        vx, vy = pts[v]
        half_len = 0.5 * math.hypot(vx - ux, vy - uy)
        alpha_e = half_len
        for t_idx in inc:
            i, j, k = tris[t_idx]
            w = i ^ j ^ k ^ u ^ v
            wx, wy = pts[w]
            # Angle opposé en w obtus <=> (u - w) . (v - w) < 0
            dot = (ux - wx) * (vx - wx) + (uy - wy) * (vy - wy)
            if dot < -1e-9:
                alpha_e = max(alpha_e, tri_cc[t_idx][2])
        edge_alpha[(u, v)] = alpha_e

    # 3) Homologie persistante H_1 exacte par Union-Find dual (ordre DÉCROISSANT de alpha_e)
    # Les nœuds duaux sont 0..n_t-1 (triangles) et n_t (face extérieure infinie).
    OUT = n_t
    d_parent = list(range(n_t + 1))
    d_max = [tri_cc[t][2] for t in range(n_t)] + [float("inf")]

    def d_find(x: int) -> int:
        while d_parent[x] != x:
            d_parent[x] = d_parent[d_parent[x]]
            x = d_parent[x]
        return x

    # Filtrer les triangles qui sont à l'intérieur de la boîte de sécurité (éviter les artefacts de l'enveloppe convexe)
    def in_inner(x: float, y: float) -> bool:
        return (
            box_min_x + margin <= x <= box_max_x - margin
            and box_min_y + margin <= y <= box_max_y - margin
        )

    tri_inside = [in_inner(tri_cc[t][0], tri_cc[t][1]) for t in range(n_t)]

    # Trier toutes les arêtes par alpha_e décroissant
    edges_desc = sorted(edge_alpha.items(), key=lambda kv: -kv[1])
    h1_bars: List[Tuple[float, float]] = []  # (birth, death) pour cycles intérieurs

    for (u, v), a_e in edges_desc:
        inc = edge_tris[(u, v)]
        t1 = inc[0]
        t2 = inc[1] if len(inc) == 2 else OUT
        r1 = d_find(t1)
        r2 = d_find(t2)
        if r1 == r2:
            continue
        # Le plus ancien en temps inverse (plus grand d_max) absorbe le plus jeune
        if d_max[r1] < d_max[r2]:
            r1, r2 = r2, r1
        # r2 est absorbé par r1 -> cycle H_1 né à a_e et mort à d_max[r2]
        death = d_max[r2]
        birth = a_e
        # Garder uniquement les vrais cycles non dégénérés (pers > 1e-4) et intérieurs
        # On vérifie que le triangle représentant la cavité n'est pas extérieur/bord
        if death < float("inf") and (death - birth) > 1e-4:
            # Position approximative du cycle = milieu de l'arête de naissance
            mx = 0.5 * (pts[u][0] + pts[v][0])
            my = 0.5 * (pts[u][1] + pts[v][1])
            if in_inner(mx, my):
                h1_bars.append((birth, death))
        d_parent[r2] = r1

    # Statistiques H_1
    n_inner_pts = sum(1 for x, y in pts if in_inner(x, y))
    h1_pers = [d - b for b, d in h1_bars]
    h1_deaths = [d for _, d in h1_bars]
    h1_count_per_pt = len(h1_bars) / max(1, n_inner_pts)
    h1_mean_pers = sum(h1_pers) / len(h1_pers) if h1_pers else 0.0
    h1_max_pers = max(h1_pers) if h1_pers else 0.0
    h1_mean_death = sum(h1_deaths) / len(h1_deaths) if h1_deaths else 0.0
    h1_max_death = max(h1_deaths) if h1_deaths else 0.0

    # Entropie de persistance H_1 (normalisée)
    sum_p = sum(h1_pers)
    if sum_p > 0:
        h1_entropy = -sum((p / sum_p) * math.log(p / sum_p) for p in h1_pers)
    else:
        h1_entropy = 0.0

    # Pic de la courbe de Betti beta_1(r) = max_r #{cycles vivants à l'échelle r} / n_inner_pts
    events = []
    for b, d in h1_bars:
        events.append((b, 1))
        events.append((d, -1))
    events.sort(key=lambda kv: (kv[0], kv[1]))
    cur_b1 = 0
    max_b1 = 0
    peak_r_b1 = 0.0
    for r_ev, delta in events:
        cur_b1 += delta
        if cur_b1 > max_b1:
            max_b1 = cur_b1
            peak_r_b1 = r_ev

    # 4) Statistiques exactes des cellules de Voronoï intérieures
    # Une cellule de Voronoï autour de pts[i] a pour sommets les circumcentres des triangles incidents,
    # ordonnés angulairement autour de pts[i]. On fusionne les sommets confondus (< 1e-4, cocircularité !).
    areas = []
    sides_list = []
    circs = []
    for i in range(n):
        px, py = pts[i]
        if not in_inner(px, py):
            continue
        ts = vert_tris[i]
        if len(ts) < 3:
            continue
        # Vérifier qu'aucun triangle incident n'a son circumcentre hors boîte
        verts_ang = []
        valid = True
        for t_idx in ts:
            ux, uy, _ = tri_cc[t_idx]
            if not (box_min_x <= ux <= box_max_x and box_min_y <= uy <= box_max_y):
                valid = False
                break
            verts_ang.append((math.atan2(uy - py, ux - px), ux, uy))
        if not valid:
            continue
        verts_ang.sort(key=lambda t: t[0])
        # Fusionner sommets cocirculaires (distance < 1e-4)
        poly: List[Tuple[float, float]] = []
        for _, ux, uy in verts_ang:
            if not poly or math.hypot(ux - poly[-1][0], uy - poly[-1][1]) > 1e-4:
                poly.append((ux, uy))
        if len(poly) >= 2 and math.hypot(poly[0][0] - poly[-1][0], poly[0][1] - poly[-1][1]) <= 1e-4:
            poly.pop()
        k = len(poly)
        if k < 3:
            continue
        # Aire (shoelace) et périmètre
        area2 = 0.0
        perim = 0.0
        for idx_p in range(k):
            x1, y1 = poly[idx_p]
            x2, y2 = poly[(idx_p + 1) % k]
            area2 += x1 * y2 - x2 * y1
            perim += math.hypot(x2 - x1, y2 - y1)
        area = 0.5 * abs(area2)
        if area <= 1e-9 or perim <= 1e-9:
            continue
        areas.append(area)
        sides_list.append(k)
        circs.append(4.0 * math.pi * area / (perim * perim))

    mean_a = sum(areas) / len(areas)
    norm_a = [a / mean_a for a in areas]
    var_norm_a = sum((x - 1.0) ** 2 for x in norm_a) / len(norm_a)
    max_norm_a = max(norm_a)
    mean_sides = sum(sides_list) / len(sides_list)
    var_sides = sum((s - mean_sides) ** 2 for s in sides_list) / len(sides_list)
    mean_circ = sum(circs) / len(circs)

    return {
        "vor_var_area": var_norm_a,
        "vor_max_area": max_norm_a,
        "vor_var_sides": var_sides,
        "vor_circ": mean_circ,
        "h1_per_pt": h1_count_per_pt,
        "h1_mean_pers": h1_mean_pers,
        "h1_max_pers": h1_max_pers,
        "h1_entropy": h1_entropy,
        "h1_peak_b1": max_b1 / max(1, n_inner_pts),
        "h1_peak_r": peak_r_b1,
        "h1_max_death": h1_max_death,
    }


# ---------------------------------------------------------------------------
# 3. Univers fenêtrés (Gauss & Eisenstein loin de l'origine) + Benchmark
# ---------------------------------------------------------------------------
def run_window_benchmark(
    label: str,
    sites: Sequence[Tuple[float, float]],
    min_div: Sequence[int],
    prime_indices: Sequence[int],
    Q_list: Sequence[int],
    box: Tuple[float, float, float, float],
    M_runs: int = 8,
) -> None:
    x0, x1, y0, y1 = box
    # Anneaux radiaux de largeur 10 dans la fenêtre pour conserver exactement la légère pente radiale
    r_vals = [math.hypot(x, y) for x, y in sites]
    r_min, r_max = min(r_vals), max(r_vals)
    rw = 10.0
    n_rings = int((r_max - r_min) / rw) + 2
    site_rings = [int((r - r_min) / rw) for r in r_vals]

    prime_ring_cnt = [0] * n_rings
    for idx in prime_indices:
        prime_ring_cnt[site_rings[idx]] += 1

    prime_xy = [sites[i] for i in prime_indices]
    print("\n" + "=" * 108)
    print(f"TEST OPTION 1 (VORONOÏ + HOMOLOGIE PERSISTANTE H_1) : {label}")
    print(f"Fenêtre [{x0},{x1}] x [{y0},{y1}] | N = {len(prime_xy):,} premiers | r in [{r_min:.1f}, {r_max:.1f}] | M = {M_runs} tirages/Q")
    print("=" * 108)
    for Q in Q_list:
        surv = sum(1 for md in min_div if md > Q)
        print(f"  Q = {Q:<2} : survie = {surv/len(sites):.4f} (amincissement p = {len(prime_xy)/surv:.3f})")

    obs_prime = analyze_voronoi_and_persistence(prime_xy, x0, x1, y0, y1, margin=12.0)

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
            sample = []
            for k, cnt in enumerate(prime_ring_cnt):
                pool = pools[k]
                if cnt > 0 and pool:
                    chosen = pool if cnt >= len(pool) else rng.sample(pool, cnt)
                    for i in chosen:
                        sample.append(sites[i])
            runs.append(analyze_voronoi_and_persistence(sample, x0, x1, y0, y1, margin=12.0))
        means, stds = {}, {}
        for k in obs_prime:
            vals = [r[k] for r in runs]
            m = sum(vals) / len(vals)
            v = sum((x - m) ** 2 for x in vals) / max(1, len(vals) - 1)
            means[k] = m
            stds[k] = math.sqrt(v)
        null_means[Q] = means
        null_stds[Q] = stds

    Q_max = Q_list[-1]
    headers = ["Observable", "VRAIS"] + [f"Q={Q}" for Q in Q_list] + [f"z(Q={Q_max})"]
    print("\n" + " | ".join(f"{h:>9}" if i > 0 else f"{h:<14}" for i, h in enumerate(headers)))
    print("-" * 108)
    for k in obs_prime:
        vp = obs_prime[k]
        row = [f"{k:<14}", f"{vp:>9.4f}"]
        for Q in Q_list:
            row.append(f"{null_means[Q][k]:>9.4f}")
        sd = null_stds[Q_max][k]
        z = (vp - null_means[Q_max][k]) / sd if sd > 1e-9 else 0.0
        flag = " ***" if abs(z) >= 4.0 else (" *" if abs(z) >= 2.5 else "")
        row.append(f"{z:>+6.2f}σ{flag}")
        print(" | ".join(row))


def main() -> None:
    # Norme max dans [180, 290]^2 : 290^2 + 290^2 = 168 200
    is_p = sieve_primes(200_000)

    # 1) GAUSS dans [180, 290] x [180, 290]
    Q_g = [0, 2, 5, 13, 29, 61]
    ideals_g = gaussian_ideals(max(Q_g), is_p)
    INF = 10**9
    sites_g, md_g, pi_g = [], [], []
    for a in range(180, 291):
        for b in range(180, 291):
            n2 = a * a + b * b
            idx = len(sites_g)
            sites_g.append((float(a), float(b)))
            md = INF
            for pa, pb, pn in ideals_g:
                if (a * pa + b * pb) % pn == 0 and (b * pa - a * pb) % pn == 0:
                    md = pn
                    break
            md_g.append(md)
            if is_p[n2]:
                pi_g.append(idx)

    run_window_benchmark(
        label="GAUSS Z[i] (Grille carrée)",
        sites=sites_g,
        min_div=md_g,
        prime_indices=pi_g,
        Q_list=Q_g,
        box=(180.0, 290.0, 180.0, 290.0),
        M_runs=8,
    )

    # 2) EISENSTEIN dans [180, 275] x [180, 275]
    Q_e = [0, 3, 4, 7, 19, 67]
    ideals_e = eisenstein_ideals(max(Q_e), is_p)
    sqrt3_2 = math.sqrt(3.0) / 2.0
    sites_e, md_e, pi_e = [], [], []
    b_min = int(math.floor(180.0 / sqrt3_2)) - 2
    b_max = int(math.ceil(275.0 / sqrt3_2)) + 2
    for b in range(b_min, b_max + 1):
        y = b * sqrt3_2
        if not (180.0 <= y <= 275.0):
            continue
        a_min = int(math.floor(180.0 + 0.5 * b)) - 1
        a_max = int(math.ceil(275.0 + 0.5 * b)) + 1
        for a in range(a_min, a_max + 1):
            x = a - 0.5 * b
            if not (180.0 <= x <= 275.0):
                continue
            norm = a * a - a * b + b * b
            idx = len(sites_e)
            sites_e.append((x, y))
            md = INF
            for pa, pb, pn in ideals_e:
                if (a * (pa - pb) + b * pb) % pn == 0 and (b * pa - a * pb) % pn == 0:
                    md = pn
                    break
            md_e.append(md)
            if a == 0 or b == 0 or a == b:
                m = max(abs(a), abs(b))
                if is_p[m] and (m % 3) == 2:
                    pi_e.append(idx)
            else:
                if is_p[norm]:
                    pi_e.append(idx)

    run_window_benchmark(
        label="EISENSTEIN Z[w] (Grille hexagonale)",
        sites=sites_e,
        min_div=md_e,
        prime_indices=pi_e,
        Q_list=Q_e,
        box=(180.0, 275.0, 180.0, 275.0),
        M_runs=8,
    )


if __name__ == "__main__":
    main()
