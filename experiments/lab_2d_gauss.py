"""
Laboratoire Spatial 2D : Premiers de Gauss Z[i] et d'Eisenstein Z[w]
vs Modèles Nuls de Poisson / Cramér 2D (même grille, même densité radiale exacte).

Génère également :
  - observatoire_2d.html : observatoire spatial interactif autonome (Canvas 2D, vue comparée côte à côte)
  - gauss_primes_R100.geojson & eisenstein_primes_R100.geojson : couches GeoJSON prêtes pour QGIS
"""

import json
import math
import random
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Crible des nombres premiers rationnels
# ---------------------------------------------------------------------------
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
# 2. Génération des réseaux 2D et des nombres premiers 2D
# ---------------------------------------------------------------------------
def generate_gaussian(R: int, is_p: bytearray) -> Tuple[List[Tuple[float, float, int, int, int]], List[Tuple[float, float]], List[Tuple[float, float]]]:
    """
    Retourne :
      - primes : liste de (x, y, a, b, norme) dans le disque x^2+y^2 <= R^2
      - all_sites : tous les sites du réseau Z^2 dans le disque
      - checker_sites : sites de parité impaire (a+b impair) + sites sur axes
    """
    R2 = R * R
    primes = []
    all_sites = []
    checker_sites = []

    for a in range(-R, R + 1):
        max_b = math.isqrt(R2 - a * a)
        for b in range(-max_b, max_b + 1):
            if a == 0 and b == 0:
                continue
            n2 = a * a + b * b
            all_sites.append((float(a), float(b)))
            if ((a + b) & 1) == 1 or n2 == 2:
                checker_sites.append((float(a), float(b)))

            # Critère exact de primalité dans Z[i]
            if a == 0:
                ab = abs(b)
                if is_p[ab] and (ab & 3) == 3:
                    primes.append((float(a), float(b), a, b, n2))
            elif b == 0:
                aa = abs(a)
                if is_p[aa] and (aa & 3) == 3:
                    primes.append((float(a), float(b), a, b, n2))
            else:
                if is_p[n2]:
                    primes.append((float(a), float(b), a, b, n2))

    return primes, all_sites, checker_sites


def generate_eisenstein(R: int, is_p: bytearray) -> Tuple[List[Tuple[float, float, int, int, int]], List[Tuple[float, float]], List[Tuple[float, float]]]:
    """
    Réseau hexagonal Z[w] avec w = (-1 + i*sqrt(3)) / 2.
    Coordonnées euclidiennes : x = a - b/2, y = b * sqrt(3)/2.
    Norme : N(a + b*w) = a^2 - a*b + b^2 = x^2 + y^2.
    """
    R2 = R * R
    sqrt3_2 = math.sqrt(3.0) / 2.0
    max_b = int(math.floor(2.0 * R / math.sqrt(3.0))) + 1

    primes = []
    all_sites = []
    sieved_sites = []  # sites non divisibles par 2 dans Z[w] (i.e. pas (a pair et b pair))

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
            x = a - 0.5 * b
            y = b * sqrt3_2
            all_sites.append((x, y))
            if (a & 1) or (b & 1):
                sieved_sites.append((x, y))

            # Critère exact de primalité dans Z[w]
            if a == 0 or b == 0 or a == b:
                m = max(abs(a), abs(b))
                if is_p[m] and (m % 3) == 2:
                    primes.append((x, y, a, b, norm))
            else:
                if is_p[norm]:
                    primes.append((x, y, a, b, norm))

    return primes, all_sites, sieved_sites


# ---------------------------------------------------------------------------
# 3. Modèle nul radial exact (Processus de Poisson/Bernoulli inhomogène)
# ---------------------------------------------------------------------------
def build_radial_null_model(
    prime_xy: Sequence[Tuple[float, float]],
    candidate_sites: Sequence[Tuple[float, float]],
    R: int,
    ring_width: float = 5.0,
    seed: int = 42,
) -> List[Tuple[float, float]]:
    """
    Tire aléatoirement sur la même grille exactement le même nombre de points
    que les premiers dans chaque anneau radial [k*dr, (k+1)*dr[.
    """
    rng = random.Random(seed)
    n_rings = int(math.ceil(R / ring_width)) + 1
    prime_counts = [0] * n_rings
    for x, y in prime_xy:
        idx = min(int(math.hypot(x, y) / ring_width), n_rings - 1)
        prime_counts[idx] += 1

    ring_sites: List[List[Tuple[float, float]]] = [[] for _ in range(n_rings)]
    for x, y in candidate_sites:
        idx = min(int(math.hypot(x, y) / ring_width), n_rings - 1)
        ring_sites[idx].append((x, y))

    sampled: List[Tuple[float, float]] = []
    for k in range(n_rings):
        cnt = prime_counts[k]
        pool = ring_sites[k]
        if cnt <= 0 or not pool:
            continue
        if cnt >= len(pool):
            sampled.extend(pool)
        else:
            sampled.extend(rng.sample(pool, cnt))
    return sampled


# ---------------------------------------------------------------------------
# 4. Statistiques spatiales rapides par hachage de grille
# ---------------------------------------------------------------------------
def nearest_neighbor_stats(points: Sequence[Tuple[float, float]], cell_size: float = 5.0) -> Dict[str, float]:
    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for i, (x, y) in enumerate(points):
        grid[(math.floor(x / cell_size), math.floor(y / cell_size))].append(i)

    n = len(points)
    dists: List[float] = []
    for i, (x, y) in enumerate(points):
        cx, cy = math.floor(x / cell_size), math.floor(y / cell_size)
        best_d2 = float("inf")
        ring = 0
        while True:
            # Parcourt les cellules à distance de Chebyshev == ring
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
                bucket = grid.get(c)
                if not bucket:
                    continue
                for j in bucket:
                    if j == i:
                        continue
                    dx = points[j][0] - x
                    dy = points[j][1] - y
                    d2 = dx * dx + dy * dy
                    if d2 < best_d2:
                        best_d2 = d2
            # Arrêt garanti dès que le bord intérieur du prochain anneau dépasse sqrt(best_d2)
            if ring >= 1 and best_d2 <= (ring * cell_size) ** 2:
                break
            ring += 1
            if ring > 30:
                break
        dists.append(math.sqrt(best_d2))

    dists.sort()
    mean_d = sum(dists) / n
    median_d = dists[n // 2]
    p95_d = dists[int(0.95 * n)]
    max_d = dists[-1]
    min_d = dists[0]
    frac_d1 = sum(1 for d in dists if abs(d - 1.0) < 1e-6) / n
    frac_le_sqrt2 = sum(1 for d in dists if d <= math.sqrt(2.0) + 1e-6) / n
    return {
        "mean": mean_d,
        "median": median_d,
        "min": min_d,
        "p95": p95_d,
        "max": max_d,
        "frac_d1": frac_d1,
        "frac_le_sqrt2": frac_le_sqrt2,
    }


def connected_components_radius(points: Sequence[Tuple[float, float]], D: float) -> Dict[str, float]:
    """Composantes connexes (DBSCAN / graphe de voisinage de rayon D) via Union-Find."""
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

    cell = D
    D2 = D * D + 1e-9
    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for i, (x, y) in enumerate(points):
        grid[(math.floor(x / cell), math.floor(y / cell))].append(i)

    # Ne vérifier que la moitié des 9 cellules voisines pour éviter les doublons
    offsets = ((0, 0), (1, 0), (-1, 1), (0, 1), (1, 1))
    edges = 0
    for (cx, cy), bucket in grid.items():
        m = len(bucket)
        for idx_a in range(m):
            i = bucket[idx_a]
            xi, yi = points[i]
            for idx_b in range(idx_a + 1, m):
                j = bucket[idx_b]
                dx = points[j][0] - xi
                dy = points[j][1] - yi
                if dx * dx + dy * dy <= D2:
                    union(i, j)
                    edges += 1
        for ox, oy in offsets[1:]:
            other = grid.get((cx + ox, cy + oy))
            if not other:
                continue
            for i in bucket:
                xi, yi = points[i]
                for j in other:
                    dx = points[j][0] - xi
                    dy = points[j][1] - yi
                    if dx * dx + dy * dy <= D2:
                        union(i, j)
                        edges += 1

    comp_sizes: Dict[int, int] = Counter()
    comp_max_r: Dict[int, float] = defaultdict(float)
    origin_roots = set()
    for i, (x, y) in enumerate(points):
        r = find(i)
        comp_sizes[r] += 1
        dist_o = math.hypot(x, y)
        if dist_o > comp_max_r[r]:
            comp_max_r[r] = dist_o
        if dist_o <= D + 1e-6:
            origin_roots.add(r)

    largest = max(comp_sizes.values()) if comp_sizes else 0
    isolated = sum(1 for s in comp_sizes.values() if s == 1)
    origin_reach = max((comp_max_r[r] for r in origin_roots), default=0.0)
    origin_size = sum(comp_sizes[r] for r in origin_roots)

    return {
        "n_clusters": len(comp_sizes),
        "largest_cluster": largest,
        "largest_frac": largest / n if n else 0.0,
        "isolated_frac": isolated / n if n else 0.0,
        "mean_degree": (2.0 * edges) / n if n else 0.0,
        "origin_reach": origin_reach,
        "origin_size": origin_size,
    }


def pair_correlation_shells(
    points: Sequence[Tuple[float, float]],
    R_inner: float,
    shells: Sequence[Tuple[float, float]],
) -> List[float]:
    """
    Nombre moyen de voisins dans chaque couronne de distance [r1, r2[
    pour les points intérieurs (r <= R_inner, pour éviter les effets de bord !).
    """
    max_r = max(hi for _, hi in shells)
    cell = max_r
    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for i, (x, y) in enumerate(points):
        grid[(math.floor(x / cell), math.floor(y / cell))].append(i)

    counts = [0] * len(shells)
    n_inner = 0
    shells_sq = [(lo * lo - 1e-9, hi * hi - 1e-9) for lo, hi in shells]
    max_r2 = max_r * max_r

    for i, (x, y) in enumerate(points):
        if x * x + y * y > R_inner * R_inner:
            continue
        n_inner += 1
        cx, cy = math.floor(x / cell), math.floor(y / cell)
        for dx_c in (-1, 0, 1):
            for dy_c in (-1, 0, 1):
                bucket = grid.get((cx + dx_c, cy + dy_c))
                if not bucket:
                    continue
                for j in bucket:
                    if j == i:
                        continue
                    dx = points[j][0] - x
                    dy = points[j][1] - y
                    d2 = dx * dx + dy * dy
                    if d2 >= max_r2:
                        continue
                    for s_idx, (lo2, hi2) in enumerate(shells_sq):
                        if lo2 <= d2 < hi2:
                            counts[s_idx] += 1
                            break
    return [c / n_inner if n_inner else 0.0 for c in counts]


# ---------------------------------------------------------------------------
# 5. Export GeoJSON (prêt pour QGIS)
# ---------------------------------------------------------------------------
def export_geojson(path: Path, primes: Sequence[Tuple[float, float, int, int, int]], kind: str) -> None:
    features = []
    for x, y, a, b, norm in primes:
        features.append(
            {
                "type": "Feature",
                "geometry": {"type": "Point", "coordinates": [round(x, 6), round(y, 6)]},
                "properties": {
                    "type": kind,
                    "a": a,
                    "b": b,
                    "norm": norm,
                    "radius": round(math.hypot(x, y), 4),
                },
            }
        )
    fc = {"type": "FeatureCollection", "features": features}
    path.write_text(json.dumps(fc), encoding="utf-8")


# ---------------------------------------------------------------------------
# 6. Génération de l'Observatoire Web Interactif autonome
# ---------------------------------------------------------------------------
def build_observatory_html(
    out_path: Path,
    vis_data: dict,
    summary_stats: dict,
) -> None:
    payload_json = json.dumps(
        {"vis": vis_data, "stats": summary_stats},
        separators=(",", ":"),
    )

    html = f"""<!DOCTYPE html>
<html lang="fr">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>Observatoire Spatial 2D — Premiers de Gauss &amp; d'Eisenstein</title>
<style>
  :root {{
    --bg: #0b1020;
    --panel: #121933;
    --border: #25315c;
    --text: #e6ecff;
    --muted: #8fa1d1;
    --accent: #38bdf8;
    --accent2: #f472b6;
    --good: #34d399;
    --warn: #fbbf24;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0; font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
    background: var(--bg); color: var(--text);
    display: flex; flex-direction: column; height: 100vh; overflow: hidden;
  }}
  header {{
    padding: 10px 18px; background: var(--panel); border-bottom: 1px solid var(--border);
    display: flex; flex-wrap: wrap; align-items: center; gap: 14px; justify-content: space-between;
  }}
  header h1 {{ margin: 0; font-size: 16px; font-weight: 700; letter-spacing: 0.2px; }}
  header .sub {{ font-size: 12px; color: var(--muted); }}
  .controls {{
    display: flex; flex-wrap: wrap; align-items: center; gap: 10px;
    padding: 8px 18px; background: #0e152b; border-bottom: 1px solid var(--border);
    font-size: 13px;
  }}
  select, button {{
    background: #1a2447; color: var(--text); border: 1px solid var(--border);
    border-radius: 6px; padding: 5px 10px; font-size: 12.5px; cursor: pointer;
  }}
  button:hover, select:hover {{ border-color: var(--accent); }}
  button.active {{ background: #1e3a5f; border-color: var(--accent); color: #fff; }}
  .slider-wrap {{ display: flex; align-items: center; gap: 8px; }}
  input[type="range"] {{ width: 170px; accent-color: var(--accent); }}
  .presets {{ display: flex; gap: 4px; flex-wrap: wrap; }}
  .presets button {{ padding: 3px 7px; font-size: 11.5px; }}
  .main {{
    flex: 1; display: grid; grid-template-columns: 1fr 330px; min-height: 0;
  }}
  .canvases {{
    display: grid; grid-template-columns: 1fr 1fr; gap: 1px; background: var(--border);
    position: relative; min-height: 0;
  }}
  .canvases.single {{ grid-template-columns: 1fr; }}
  .pane {{
    position: relative; background: #070b16; overflow: hidden;
  }}
  .pane canvas {{ width: 100%; height: 100%; display: block; cursor: grab; }}
  .pane canvas:active {{ cursor: grabbing; }}
  .pane-badge {{
    position: absolute; top: 10px; left: 10px; pointer-events: none;
    background: rgba(11, 16, 32, 0.86); border: 1px solid var(--border);
    border-radius: 6px; padding: 6px 10px; font-size: 12px;
  }}
  .pane-badge .title {{ font-weight: 700; color: var(--accent); }}
  .pane-badge .metrics {{ color: var(--muted); margin-top: 2px; font-variant-numeric: tabular-nums; }}
  .tooltip {{
    position: fixed; pointer-events: none; display: none; z-index: 20;
    background: rgba(11, 16, 32, 0.95); border: 1px solid var(--accent);
    border-radius: 6px; padding: 7px 10px; font-size: 12px; line-height: 1.45;
    box-shadow: 0 6px 24px rgba(0,0,0,0.5);
  }}
  aside {{
    background: var(--panel); border-left: 1px solid var(--border);
    padding: 12px 14px; overflow-y: auto; font-size: 12.5px; line-height: 1.45;
  }}
  aside h2 {{
    font-size: 13px; text-transform: uppercase; letter-spacing: 0.6px;
    color: var(--accent); margin: 12px 0 6px 0; border-bottom: 1px solid var(--border); padding-bottom: 4px;
  }}
  aside h2:first-child {{ margin-top: 0; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 11.5px; margin-bottom: 8px; font-variant-numeric: tabular-nums; }}
  th, td {{ padding: 4px 5px; border-bottom: 1px solid #1e284c; text-align: right; }}
  th:first-child, td:first-child {{ text-align: left; color: var(--muted); }}
  th {{ color: var(--text); font-weight: 600; }}
  .tag {{ display: inline-block; padding: 1px 6px; border-radius: 4px; font-size: 11px; font-weight: 600; }}
  .tag-g {{ background: rgba(56,189,248,0.18); color: #7dd3fc; }}
  .tag-e {{ background: rgba(244,114,182,0.18); color: #f9a8d4; }}
  .note {{ color: var(--muted); font-size: 11.5px; }}
  .bar-row {{ display: flex; align-items: center; gap: 6px; margin: 3px 0; font-size: 11.5px; }}
  .bar-lbl {{ width: 72px; color: var(--muted); font-variant-numeric: tabular-nums; }}
  .bar-track {{ flex: 1; height: 10px; background: #1a2447; border-radius: 3px; position: relative; overflow: hidden; }}
  .bar-fill {{ height: 100%; border-radius: 3px; }}
  .bar-val {{ width: 42px; text-align: right; font-variant-numeric: tabular-nums; }}
  .midline {{ position: absolute; left: 50%; top: 0; bottom: 0; width: 1px; background: rgba(255,255,255,0.35); }}
</style>
</head>
<body>
<header>
  <div>
    <h1>Observatoire Spatial 2D — Nombres Premiers (Gauss ℤ[i] &amp; Eisenstein ℤ[ω])</h1>
    <div class="sub">Comparaison synchronisée : Vrais Premiers 2D vs Modèle Nul Spatial (même grille, même densité radiale exacte) — Disque R = 100 (visuel) / R = 300 (stats)</div>
  </div>
  <div class="sub">Molette = zoom &bull; Clic-glissé = pan &bull; Survol = inspecter un point</div>
</header>

<div class="controls">
  <label>Monde :
    <select id="worldSelect">
      <option value="gauss">Gauss Z[i] (Grille carrée) vs Nul Damier</option>
      <option value="eisenstein">Eisenstein Z[ω] (Grille hexagonale) vs Nul Hex</option>
      <option value="gauss_vs_eisenstein">Gauss Z[i] vs Eisenstein Z[ω]</option>
    </select>
  </label>

  <div class="slider-wrap">
    <span>Rayon D = <strong id="dLabel">2.00</strong></span>
    <input id="dSlider" type="range" min="1.0" max="6.5" step="0.05" value="2.00" />
  </div>

  <div class="presets">
    <button data-d="1.00">1</button>
    <button data-d="1.42">&radic;2</button>
    <button data-d="2.00" class="active">2</button>
    <button data-d="2.24">&radic;5</button>
    <button data-d="2.83">&radic;8</button>
    <button data-d="3.17">&radic;10</button>
    <button data-d="4.00">4</button>
    <button data-d="4.48">&radic;20</button>
    <button data-d="6.00">6</button>
  </div>

  <label><input type="checkbox" id="showEdges" checked /> Arêtes &le; D</label>
  <label><input type="checkbox" id="highlightOrigin" checked /> Composante de l'origine (douve)</label>
  <button id="resetView">Recentrer</button>
</div>

<div class="main">
  <div class="canvases" id="canvases">
    <div class="pane">
      <canvas id="canvasL"></canvas>
      <div class="pane-badge" id="badgeL"></div>
    </div>
    <div class="pane">
      <canvas id="canvasR"></canvas>
      <div class="pane-badge" id="badgeR"></div>
    </div>
  </div>

  <aside>
    <h2>1. Clusters temps réel (R = 100)</h2>
    <table id="liveTable">
      <thead><tr><th>Indicateur</th><th>Gauche</th><th>Droite</th></tr></thead>
      <tbody></tbody>
    </table>
    <p class="note">La composante connectée au voisinage de l'origine est surlignée en <strong>jaune vif</strong>. Augmentez D pour observer la transition de percolation et les « douves ».</p>

    <h2>2. Statistiques exactes (R = 300)</h2>
    <div id="statsSummary"></div>

    <h2>3. Corrélation de paires g(r) vs Nul (R = 300)</h2>
    <p class="note">Ratio (&gt;1 = agrégation, &lt;1 = répulsion) par couronne de distance par rapport au modèle nul filtré :</p>
    <div id="pairCorrBars"></div>
  </aside>
</div>

<div class="tooltip" id="tooltip"></div>

<script>
const APP_DATA = {payload_json};

// Palette distincte pour les plus gros clusters
const CLUSTER_COLORS = [
  "#38bdf8", "#f472b6", "#34d399", "#a78bfa", "#fb923c",
  "#22d3ee", "#e879f9", "#4ade80", "#60a5fa", "#f87171"
];

const state = {{
  mode: "gauss",
  D: 2.0,
  showEdges: true,
  highlightOrigin: true,
  zoom: 1.0,
  panX: 0,
  panY: 0,
  dragging: false,
  dragStartX: 0,
  dragStartY: 0,
  panStartX: 0,
  panStartY: 0,
}};

const canvasL = document.getElementById("canvasL");
const canvasR = document.getElementById("canvasR");
const ctxL = canvasL.getContext("2d");
const ctxR = canvasR.getContext("2d");
const badgeL = document.getElementById("badgeL");
const badgeR = document.getElementById("badgeR");
const tooltip = document.getElementById("tooltip");

function getDatasets() {{
  const v = APP_DATA.vis;
  if (state.mode === "gauss") {{
    return [
      {{ title: "Premiers de Gauss Z[i] (grille carrée)", pts: v.gauss_primes, isPrime: true }},
      {{ title: "Modèle Nul Damier Z² (même densité radiale)", pts: v.gauss_null_checker, isPrime: false }}
    ];
  }}
  if (state.mode === "eisenstein") {{
    return [
      {{ title: "Premiers d'Eisenstein Z[ω] (hexagonal)", pts: v.eisenstein_primes, isPrime: true }},
      {{ title: "Modèle Nul Hexagonal (même densité radiale)", pts: v.eisenstein_null_sieved, isPrime: false }}
    ];
  }}
  return [
    {{ title: "Premiers de Gauss Z[i] (grille carrée)", pts: v.gauss_primes, isPrime: true }},
    {{ title: "Premiers d'Eisenstein Z[ω] (hexagonal)", pts: v.eisenstein_primes, isPrime: true }}
  ];
}}

function computeGraph(pts, D) {{
  const n = pts.length;
  const parent = new Int32Array(n);
  const size = new Int32Array(n);
  for (let i = 0; i < n; i++) {{ parent[i] = i; size[i] = 1; }}
  function find(u) {{
    while (parent[u] !== u) {{ parent[u] = parent[parent[u]]; u = parent[u]; }}
    return u;
  }}
  function union(u, v) {{
    let ru = find(u), rv = find(v);
    if (ru === rv) return;
    if (size[ru] < size[rv]) {{ const t = ru; ru = rv; rv = t; }}
    parent[rv] = ru;
    size[ru] += size[rv];
  }}

  const cell = Math.max(D, 1.0);
  const D2 = D * D + 1e-6;
  const grid = new Map();
  for (let i = 0; i < n; i++) {{
    const cx = Math.floor(pts[i][0] / cell);
    const cy = Math.floor(pts[i][1] / cell);
    const key = cx * 100003 + cy;
    let arr = grid.get(key);
    if (!arr) {{ arr = []; grid.set(key, arr); }}
    arr.push(i);
  }}

  const edges = [];
  const offsets = [[0,0],[1,0],[-1,1],[0,1],[1,1]];
  // Iterate cells
  const visited = new Set();
  for (let i = 0; i < n; i++) {{
    const cx = Math.floor(pts[i][0] / cell);
    const cy = Math.floor(pts[i][1] / cell);
    const key = cx * 100003 + cy;
    if (visited.has(key)) continue;
    visited.add(key);
    const bucket = grid.get(key);
    const m = bucket.length;
    for (let a = 0; a < m; a++) {{
      const u = bucket[a], xu = pts[u][0], yu = pts[u][1];
      for (let b = a + 1; b < m; b++) {{
        const v = bucket[b];
        const dx = pts[v][0] - xu, dy = pts[v][1] - yu;
        if (dx*dx + dy*dy <= D2) {{
          union(u, v);
          edges.push(u, v);
        }}
      }}
    }}
    for (let o = 1; o < offsets.length; o++) {{
      const nKey = (cx + offsets[o][0]) * 100003 + (cy + offsets[o][1]);
      const other = grid.get(nKey);
      if (!other) continue;
      for (let a = 0; a < m; a++) {{
        const u = bucket[a], xu = pts[u][0], yu = pts[u][1];
        for (let b = 0; b < other.length; b++) {{
          const v = other[b];
          const dx = pts[v][0] - xu, dy = pts[v][1] - yu;
          if (dx*dx + dy*dy <= D2) {{
            union(u, v);
            edges.push(u, v);
          }}
        }}
      }}
    }}
  }}

  const compMap = new Map();
  const originRoots = new Set();
  const rootMaxR = new Map();
  for (let i = 0; i < n; i++) {{
    const r = find(i);
    compMap.set(r, (compMap.get(r) || 0) + 1);
    const distO = Math.hypot(pts[i][0], pts[i][1]);
    if (distO > (rootMaxR.get(r) || 0)) rootMaxR.set(r, distO);
    if (distO <= D + 1e-6) originRoots.add(r);
  }}

  const sortedComps = Array.from(compMap.entries()).sort((a, b) => b[1] - a[1]);
  const rankColor = new Map();
  for (let k = 0; k < Math.min(10, sortedComps.length); k++) {{
    rankColor.set(sortedComps[k][0], CLUSTER_COLORS[k]);
  }}

  let originSize = 0, originReach = 0;
  for (const r of originRoots) {{
    originSize += compMap.get(r) || 0;
    const mr = rootMaxR.get(r) || 0;
    if (mr > originReach) originReach = mr;
  }}

  return {{
    parent, find, compMap, rankColor, originRoots, edges,
    nClusters: compMap.size,
    largest: sortedComps.length ? sortedComps[0][1] : 0,
    isolated: Array.from(compMap.values()).filter(s => s === 1).length,
    meanDeg: n ? (edges.length / n) : 0,
    originSize, originReach
  }};
}}

let cache = {{ key: "", left: null, right: null }};

function ensureGraphs() {{
  const key = state.mode + "|" + state.D.toFixed(2);
  if (cache.key === key) return;
  const [dsL, dsR] = getDatasets();
  cache = {{
    key,
    left: computeGraph(dsL.pts, state.D),
    right: computeGraph(dsR.pts, state.D),
  }};
}}

function resizeCanvas(canvas) {{
  const rect = canvas.parentElement.getBoundingClientRect();
  const dpr = window.devicePixelRatio || 1;
  canvas.width = Math.max(1, Math.floor(rect.width * dpr));
  canvas.height = Math.max(1, Math.floor(rect.height * dpr));
  return {{ w: rect.width, h: rect.height, dpr }};
}}

function worldToScreen(x, y, w, h) {{
  const baseScale = Math.min(w, h) / 215.0;
  const s = baseScale * state.zoom;
  return [w / 2 + (x + state.panX) * s, h / 2 - (y + state.panY) * s, s];
}}

function screenToWorld(sx, sy, w, h) {{
  const baseScale = Math.min(w, h) / 215.0;
  const s = baseScale * state.zoom;
  return [(sx - w / 2) / s - state.panX, -(sy - h / 2) / s - state.panY];
}}

function drawPane(canvas, ctx, badge, ds, graph) {{
  const {{ w, h, dpr }} = resizeCanvas(canvas);
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.fillStyle = "#070b16";
  ctx.fillRect(0, 0, w, h);

  const [cx0, cy0, scale] = worldToScreen(0, 0, w, h);

  // Cercles de repère R = 25, 50, 75, 100
  ctx.strokeStyle = "rgba(148,163,184,0.12)";
  ctx.lineWidth = 1;
  for (const rad of [25, 50, 75, 100]) {{
    ctx.beginPath();
    ctx.arc(cx0, cy0, rad * scale, 0, Math.PI * 2);
    ctx.stroke();
  }}
  // Axes
  ctx.strokeStyle = "rgba(148,163,184,0.18)";
  ctx.beginPath();
  ctx.moveTo(0, cy0); ctx.lineTo(w, cy0);
  ctx.moveTo(cx0, 0); ctx.lineTo(cx0, h);
  ctx.stroke();

  const pts = ds.pts;

  // Arêtes
  if (state.showEdges) {{
    ctx.lineWidth = Math.max(0.5, Math.min(1.8, scale * 0.2));
    for (let k = 0; k < graph.edges.length; k += 2) {{
      const u = graph.edges[k], v = graph.edges[k + 1];
      const ru = graph.find(u);
      const isOrig = state.highlightOrigin && graph.originRoots.has(ru);
      ctx.strokeStyle = isOrig ? "rgba(251,191,36,0.55)" : "rgba(148,163,184,0.20)";
      const x1 = cx0 + pts[u][0] * scale, y1 = cy0 - pts[u][1] * scale;
      const x2 = cx0 + pts[v][0] * scale, y2 = cy0 - pts[v][1] * scale;
      if ((x1 < -10 && x2 < -10) || (x1 > w+10 && x2 > w+10) || (y1 < -10 && y2 < -10) || (y1 > h+10 && y2 > h+10)) continue;
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.lineTo(x2, y2);
      ctx.stroke();
    }}
  }}

  // Points
  const ptR = Math.max(1.1, Math.min(4.2, scale * 0.38));
  for (let i = 0; i < pts.length; i++) {{
    const sx = cx0 + pts[i][0] * scale;
    const sy = cy0 - pts[i][1] * scale;
    if (sx < -5 || sx > w + 5 || sy < -5 || sy > h + 5) continue;
    const r = graph.find(i);
    let col = "#475569";
    if (state.highlightOrigin && graph.originRoots.has(r)) {{
      col = "#fbbf24";
    }} else if (graph.rankColor.has(r)) {{
      col = graph.rankColor.get(r);
    }} else if (graph.compMap.get(r) > 1) {{
      col = "#94a3b8";
    }}
    ctx.fillStyle = col;
    ctx.beginPath();
    ctx.arc(sx, sy, ptR, 0, Math.PI * 2);
    ctx.fill();
  }}

  // Origine
  ctx.fillStyle = "#ef4444";
  ctx.beginPath();
  ctx.arc(cx0, cy0, Math.max(2.5, ptR * 1.2), 0, Math.PI * 2);
  ctx.fill();

  badge.innerHTML =
    `<div class="title">${{ds.title}}</div>` +
    `<div class="metrics">N = ${{pts.length.toLocaleString()}} &bull; Clusters = ${{graph.nClusters.toLocaleString()}} &bull; Max = ${{graph.largest.toLocaleString()}} (${{(100*graph.largest/pts.length).toFixed(1)}}%) &bull; Portée origine = ${{graph.originReach.toFixed(1)}}</div>`;
}}

function updateLiveTable() {{
  const [dsL, dsR] = getDatasets();
  const gL = cache.left, gR = cache.right;
  const rows = [
    ["Points (R ≤ 100)", dsL.pts.length.toLocaleString(), dsR.pts.length.toLocaleString()],
    ["Nb clusters", gL.nClusters.toLocaleString(), gR.nClusters.toLocaleString()],
    ["Plus grand cluster", `${{gL.largest}} (${{(100*gL.largest/dsL.pts.length).toFixed(1)}}%)`, `${{gR.largest}} (${{(100*gR.largest/dsR.pts.length).toFixed(1)}}%)`],
    ["Points isolés", `${{(100*gL.isolated/dsL.pts.length).toFixed(1)}}%`, `${{(100*gR.isolated/dsR.pts.length).toFixed(1)}}%`],
    ["Degré moyen (≤ D)", gL.meanDeg.toFixed(2), gR.meanDeg.toFixed(2)],
    ["Portée origine", gL.originReach.toFixed(1), gR.originReach.toFixed(1)],
  ];
  const tbody = document.querySelector("#liveTable tbody");
  tbody.innerHTML = rows.map(r => `<tr><td>${{r[0]}}</td><td>${{r[1]}}</td><td>${{r[2]}}</td></tr>`).join("");
}}

function renderAll() {{
  ensureGraphs();
  const [dsL, dsR] = getDatasets();
  drawPane(canvasL, ctxL, badgeL, dsL, cache.left);
  drawPane(canvasR, ctxR, badgeR, dsR, cache.right);
  updateLiveTable();
}}

function renderStaticSidebar() {{
  const s = APP_DATA.stats;
  document.getElementById("statsSummary").innerHTML = `
    <table>
      <thead><tr><th>Métrique (R=300)</th><th>Gauss</th><th>Nul Damier</th><th>Eisen.</th><th>Nul Hex</th></tr></thead>
      <tbody>
        <tr><td>Points</td><td>${{s.gauss.n.toLocaleString()}}</td><td>${{s.gauss_null_checker.n.toLocaleString()}}</td><td>${{s.eisenstein.n.toLocaleString()}}</td><td>${{s.eisenstein_null_sieved.n.toLocaleString()}}</td></tr>
        <tr><td>NND moy.</td><td>${{s.gauss.nnd.mean.toFixed(2)}}</td><td>${{s.gauss_null_checker.nnd.mean.toFixed(2)}}</td><td>${{s.eisenstein.nnd.mean.toFixed(2)}}</td><td>${{s.eisenstein_null_sieved.nnd.mean.toFixed(2)}}</td></tr>
        <tr><td>NND max</td><td>${{s.gauss.nnd.max.toFixed(2)}}</td><td>${{s.gauss_null_checker.nnd.max.toFixed(2)}}</td><td>${{s.eisenstein.nnd.max.toFixed(2)}}</td><td>${{s.eisenstein_null_sieved.nnd.max.toFixed(2)}}</td></tr>
        <tr><td>% d = 1</td><td>${{(100*s.gauss.nnd.frac_d1).toFixed(2)}}%</td><td>${{(100*s.gauss_null_checker.nnd.frac_d1).toFixed(2)}}%</td><td>${{(100*s.eisenstein.nnd.frac_d1).toFixed(1)}}%</td><td>${{(100*s.eisenstein_null_sieved.nnd.frac_d1).toFixed(1)}}%</td></tr>
        <tr><td>% d &le; &radic;2</td><td>${{(100*s.gauss.nnd.frac_le_sqrt2).toFixed(1)}}%</td><td>${{(100*s.gauss_null_checker.nnd.frac_le_sqrt2).toFixed(1)}}%</td><td>${{(100*s.eisenstein.nnd.frac_le_sqrt2).toFixed(1)}}%</td><td>${{(100*s.eisenstein_null_sieved.nnd.frac_le_sqrt2).toFixed(1)}}%</td></tr>
      </tbody>
    </table>
  `;
  updatePairCorrBars();
}}

function updatePairCorrBars() {{
  const s = APP_DATA.stats;
  const isEis = state.mode === "eisenstein";
  const shells = s.pair_corr.shells;
  const ratios = isEis ? s.pair_corr.eisenstein_vs_sieved : s.pair_corr.gauss_vs_checker;
  const colorPos = isEis ? "#f472b6" : "#38bdf8";

  const container = document.getElementById("pairCorrBars");
  container.innerHTML = shells.map((sh, idx) => {{
    const val = ratios[idx];
    // Map ratio [0, 2] to [0%, 100%]
    const pct = Math.max(0, Math.min(100, val * 50));
    const col = val >= 1.0 ? colorPos : "#fbbf24";
    return `<div class="bar-row">
      <div class="bar-lbl">[${{sh[0].toFixed(1)}}, ${{sh[1].toFixed(1)}}[</div>
      <div class="bar-track"><div class="midline"></div><div class="bar-fill" style="width:${{pct.toFixed(1)}}%;background:${{col}}"></div></div>
      <div class="bar-val">${{val.toFixed(2)}}x</div>
    </div>`;
  }}).join("");
}}

// Interactions Pan / Zoom / Hover
function attachInteractions(canvas, side) {{
  canvas.addEventListener("wheel", (e) => {{
    e.preventDefault();
    const factor = e.deltaY < 0 ? 1.18 : 1 / 1.18;
    state.zoom = Math.max(0.5, Math.min(25, state.zoom * factor));
    renderAll();
  }}, {{ passive: false }});

  canvas.addEventListener("mousedown", (e) => {{
    state.dragging = true;
    state.dragStartX = e.clientX;
    state.dragStartY = e.clientY;
    state.panStartX = state.panX;
    state.panStartY = state.panY;
  }});

  window.addEventListener("mouseup", () => {{ state.dragging = false; }});

  window.addEventListener("mousemove", (e) => {{
    if (!state.dragging) return;
    const rect = canvasL.getBoundingClientRect();
    const baseScale = Math.min(rect.width, rect.height) / 215.0;
    const s = baseScale * state.zoom;
    state.panX = state.panStartX + (e.clientX - state.dragStartX) / s;
    state.panY = state.panStartY - (e.clientY - state.dragStartY) / s;
    renderAll();
  }});

  canvas.addEventListener("mousemove", (e) => {{
    if (state.dragging) {{ tooltip.style.display = "none"; return; }}
    const rect = canvas.getBoundingClientRect();
    const sx = e.clientX - rect.left;
    const sy = e.clientY - rect.top;
    const [wx, wy] = screenToWorld(sx, sy, rect.width, rect.height);
    const [dsL, dsR] = getDatasets();
    const ds = side === "L" ? dsL : dsR;
    const graph = side === "L" ? cache.left : cache.right;
    const pts = ds.pts;

    let bestI = -1, bestD2 = (4.0 / state.zoom) ** 2;
    for (let i = 0; i < pts.length; i++) {{
      const dx = pts[i][0] - wx, dy = pts[i][1] - wy;
      const d2 = dx*dx + dy*dy;
      if (d2 < bestD2) {{ bestD2 = d2; bestI = i; }}
    }}
    if (bestI >= 0) {{
      const p = pts[bestI];
      const root = graph.find(bestI);
      const cSize = graph.compMap.get(root);
      const rDist = Math.hypot(p[0], p[1]).toFixed(2);
      const extra = p.length >= 5
        ? `Coord. réseau : (${{p[2]}}, ${{p[3]}})<br>Norme : <strong>${{p[4]}}</strong>`
        : `Position : (${{p[0].toFixed(2)}}, ${{p[1].toFixed(2)}})`;
      tooltip.innerHTML = `${{extra}}<br>Rayon r = ${{rDist}}<br>Taille du cluster : <strong>${{cSize}}</strong>`;
      tooltip.style.left = (e.clientX + 14) + "px";
      tooltip.style.top = (e.clientY + 14) + "px";
      tooltip.style.display = "block";
    }} else {{
      tooltip.style.display = "none";
    }}
  }});

  canvas.addEventListener("mouseleave", () => {{ tooltip.style.display = "none"; }});
}}

attachInteractions(canvasL, "L");
attachInteractions(canvasR, "R");

document.getElementById("worldSelect").addEventListener("change", (e) => {{
  state.mode = e.target.value;
  updatePairCorrBars();
  renderAll();
}});

const dSlider = document.getElementById("dSlider");
const dLabel = document.getElementById("dLabel");
dSlider.addEventListener("input", () => {{
  state.D = parseFloat(dSlider.value);
  dLabel.textContent = state.D.toFixed(2);
  document.querySelectorAll(".presets button").forEach(b => b.classList.remove("active"));
  renderAll();
}});

document.querySelectorAll(".presets button").forEach(btn => {{
  btn.addEventListener("click", () => {{
    state.D = parseFloat(btn.dataset.d);
    dSlider.value = state.D;
    dLabel.textContent = state.D.toFixed(2);
    document.querySelectorAll(".presets button").forEach(b => b.classList.remove("active"));
    btn.classList.add("active");
    renderAll();
  }});
}});

document.getElementById("showEdges").addEventListener("change", (e) => {{
  state.showEdges = e.target.checked;
  renderAll();
}});
document.getElementById("highlightOrigin").addEventListener("change", (e) => {{
  state.highlightOrigin = e.target.checked;
  renderAll();
}});
document.getElementById("resetView").addEventListener("click", () => {{
  state.zoom = 1.0; state.panX = 0; state.panY = 0;
  renderAll();
}});
window.addEventListener("resize", renderAll);

renderStaticSidebar();
renderAll();
</script>
</body>
</html>
"""
    out_path.write_text(html, encoding="utf-8")


def main() -> None:
    R_stat = 300
    R_vis = 100
    max_norm = R_stat * R_stat + 10
    print(f"Crible des premiers jusqu'à {max_norm:,} et génération des réseaux 2D (R = {R_stat})...")
    is_p = sieve_primes(max_norm)

    # 1) Génération R = 300
    g_primes, g_all, g_checker = generate_gaussian(R_stat, is_p)
    e_primes, e_all, e_sieved = generate_eisenstein(R_stat, is_p)

    g_xy = [(p[0], p[1]) for p in g_primes]
    e_xy = [(p[0], p[1]) for p in e_primes]

    g_null_full = build_radial_null_model(g_xy, g_all, R_stat, ring_width=5.0, seed=42)
    g_null_checker = build_radial_null_model(g_xy, g_checker, R_stat, ring_width=5.0, seed=43)
    e_null_full = build_radial_null_model(e_xy, e_all, R_stat, ring_width=5.0, seed=44)
    e_null_sieved = build_radial_null_model(e_xy, e_sieved, R_stat, ring_width=5.0, seed=45)

    print(f"\nEffectifs dans le disque R = {R_stat} (norme <= {R_stat**2:,}) :")
    print(f"  - Premiers de Gauss Z[i]        : {len(g_xy):,}")
    print(f"  - Premiers d'Eisenstein Z[w]    : {len(e_xy):,}  (ratio Eisenstein/Gauss = {len(e_xy)/len(g_xy):.3f}, théorique ~ 1.500)")

    # 2) Distances au plus proche voisin (NND)
    print("\n" + "=" * 90)
    print("1. DISTANCE AU PLUS PROCHE VOISIN (NND) — Premiers vs Modèles Nuls de même densité radiale")
    print("=" * 90)
    nnd_g = nearest_neighbor_stats(g_xy)
    nnd_g_nf = nearest_neighbor_stats(g_null_full)
    nnd_g_nc = nearest_neighbor_stats(g_null_checker)
    nnd_e = nearest_neighbor_stats(e_xy)
    nnd_e_nf = nearest_neighbor_stats(e_null_full)
    nnd_e_ns = nearest_neighbor_stats(e_null_sieved)

    print(f"{'Jeu de points':<30} | {'Moy.':>6} | {'Méd.':>6} | {'P95':>6} | {'Max':>6} | {'% d=1':>7} | {'% d<=√2':>8}")
    print("-" * 90)
    for label, st in [
        ("Gauss Z[i] (réel)", nnd_g),
        ("  Nul grille complète Z²", nnd_g_nf),
        ("  Nul DAMIER (a+b impair)", nnd_g_nc),
        ("Eisenstein Z[w] (réel)", nnd_e),
        ("  Nul grille complète Z[w]", nnd_e_nf),
        ("  Nul FILTRÉ (non pairs)", nnd_e_ns),
    ]:
        print(
            f"{label:<30} | {st['mean']:>6.3f} | {st['median']:>6.3f} | {st['p95']:>6.3f} | "
            f"{st['max']:>6.2f} | {100*st['frac_d1']:>6.2f}% | {100*st['frac_le_sqrt2']:>7.2f}%"
        )

    # 3) Composantes connexes / percolation en fonction du rayon D
    print("\n" + "=" * 96)
    print("2. CLUSTERS / PERCOLATION PAR RAYON D (DBSCAN spatial) — R = 300")
    print("=" * 96)
    radii = [1.42, 2.0, 2.24, 2.83, 3.17, 4.0, 4.48, 6.0]
    print(
        f"{'D':>5} | {'Gauss max%':>10} {'NulDam%':>8} | {'Gauss port.':>11} {'NulDam p.':>9} | "
        f"{'Eisen max%':>10} {'NulHex%':>8} | {'Eisen port.':>11} {'NulHex p.':>9}"
    )
    print("-" * 96)
    for D in radii:
        cg = connected_components_radius(g_xy, D)
        cgn = connected_components_radius(g_null_checker, D)
        ce = connected_components_radius(e_xy, D)
        cen = connected_components_radius(e_null_sieved, D)
        print(
            f"{D:>5.2f} | {100*cg['largest_frac']:>9.2f}% {100*cgn['largest_frac']:>7.2f}% | "
            f"{cg['origin_reach']:>11.1f} {cgn['origin_reach']:>9.1f} | "
            f"{100*ce['largest_frac']:>9.2f}% {100*cen['largest_frac']:>7.2f}% | "
            f"{ce['origin_reach']:>11.1f} {cen['origin_reach']:>9.1f}"
        )

    # 4) Fonction de corrélation de paires g(r) (Ripley différentiel)
    shells = [
        (0.9, 1.5),
        (1.5, 2.5),
        (2.5, 3.5),
        (3.5, 4.5),
        (4.5, 6.0),
        (6.0, 8.0),
        (8.0, 10.0),
        (10.0, 14.0),
    ]
    R_in = R_stat - 15.0
    pc_g = pair_correlation_shells(g_xy, R_in, shells)
    pc_g_nc = pair_correlation_shells(g_null_checker, R_in, shells)
    pc_e = pair_correlation_shells(e_xy, R_in, shells)
    pc_e_ns = pair_correlation_shells(e_null_sieved, R_in, shells)

    g_ratios = [a / b if b > 0 else 0.0 for a, b in zip(pc_g, pc_g_nc)]
    e_ratios = [a / b if b > 0 else 0.0 for a, b in zip(pc_e, pc_e_ns)]

    print("\n" + "=" * 86)
    print("3. CORRÉLATION DE PAIRES g(r) (Premiers / Modèle Nul Filtré — sans effet de bord)")
    print("   > 1.00 = agrégation arithmétique  |  < 1.00 = répulsion arithmétique")
    print("=" * 86)
    print(f"{'Couronne [r1, r2[':<18} | {'Gauss moy':>9} {'NulDam':>8} {'Ratio G':>8} | {'Eisen moy':>9} {'NulHex':>8} {'Ratio E':>8}")
    print("-" * 86)
    for idx, (lo, hi) in enumerate(shells):
        print(
            f"[{lo:>4.1f}, {hi:>4.1f}[      | {pc_g[idx]:>9.3f} {pc_g_nc[idx]:>8.3f} {g_ratios[idx]:>7.3f}x | "
            f"{pc_e[idx]:>9.3f} {pc_e_ns[idx]:>8.3f} {e_ratios[idx]:>7.3f}x"
        )

    # 5) Exports visuels (R = 100) + GeoJSON QGIS
    base_dir = Path(__file__).resolve().parent
    g_vis = [p for p in g_primes if p[4] <= R_vis * R_vis]
    e_vis = [p for p in e_primes if p[4] <= R_vis * R_vis]

    g_vis_xy = [(p[0], p[1]) for p in g_vis]
    e_vis_xy = [(p[0], p[1]) for p in e_vis]
    g_checker_vis = [pt for pt in g_checker if pt[0] ** 2 + pt[1] ** 2 <= R_vis * R_vis]
    e_sieved_vis = [pt for pt in e_sieved if pt[0] ** 2 + pt[1] ** 2 <= R_vis * R_vis]

    g_null_vis = build_radial_null_model(g_vis_xy, g_checker_vis, R_vis, ring_width=5.0, seed=101)
    e_null_vis = build_radial_null_model(e_vis_xy, e_sieved_vis, R_vis, ring_width=5.0, seed=102)

    export_geojson(base_dir / "gauss_primes_R100.geojson", g_vis, "gaussian_prime")
    export_geojson(base_dir / "eisenstein_primes_R100.geojson", e_vis, "eisenstein_prime")

    vis_data = {
        "gauss_primes": [[round(p[0], 3), round(p[1], 3), p[2], p[3], p[4]] for p in g_vis],
        "gauss_null_checker": [[round(x, 3), round(y, 3)] for x, y in g_null_vis],
        "eisenstein_primes": [[round(p[0], 3), round(p[1], 3), p[2], p[3], p[4]] for p in e_vis],
        "eisenstein_null_sieved": [[round(x, 3), round(y, 3)] for x, y in e_null_vis],
    }
    summary_stats = {
        "gauss": {"n": len(g_xy), "nnd": nnd_g},
        "gauss_null_checker": {"n": len(g_null_checker), "nnd": nnd_g_nc},
        "eisenstein": {"n": len(e_xy), "nnd": nnd_e},
        "eisenstein_null_sieved": {"n": len(e_null_sieved), "nnd": nnd_e_ns},
        "pair_corr": {
            "shells": shells,
            "gauss_vs_checker": [round(r, 4) for r in g_ratios],
            "eisenstein_vs_sieved": [round(r, 4) for r in e_ratios],
        },
    }

    obs_path = base_dir / "observatoire_2d.html"
    build_observatory_html(obs_path, vis_data, summary_stats)
    print(f"\nFichiers générés :")
    print(f"  - Observatoire web : {obs_path}")
    print(f"  - GeoJSON Gauss    : {base_dir / 'gauss_primes_R100.geojson'}")
    print(f"  - GeoJSON Eisenst. : {base_dir / 'eisenstein_primes_R100.geojson'}")


if __name__ == "__main__":
    main()
