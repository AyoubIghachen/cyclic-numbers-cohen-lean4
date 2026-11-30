"""
Champ vectoriel de corrélation 2D g(da, db) sur les Premiers de Gauss Z[i]
vs Série Singulière Théorique Exacte S(da, db) (Hardy-Littlewood 2D)
et Carte Résiduelle R(da, db) = g_emp / S_theo.

Génère également : champ_vectoriel_2d.html (variogramme directionnel 2D interactif).
"""

import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Tuple


def sieve_primes(limit: int) -> bytearray:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return is_p


def get_gaussian_prime_ideals(max_norm: int, is_p: bytearray) -> List[Tuple[int, int, int]]:
    """
    Liste un représentant (a, b, norm) par idéal premier de Z[i] de norme <= max_norm.
      - (1, 1, 2) pour le premier ramifié 1+i
      - (p, 0, p^2) pour les premiers inertes p == 3 (mod 4) avec p^2 <= max_norm
      - (a, b, p) et (b, a, p) (conjugués) pour les premiers décomposés p == 1 (mod 4)
    """
    ideals: List[Tuple[int, int, int]] = [(1, 1, 2)]
    # Inertes : p == 3 (mod 4), norme p^2
    for p in range(3, math.isqrt(max_norm) + 1, 4):
        if is_p[p]:
            ideals.append((p, 0, p * p))
    # Décomposés : p = a^2 + b^2 == 1 (mod 4), 0 < b < a
    max_a = math.isqrt(max_norm)
    for a in range(2, max_a + 1):
        a2 = a * a
        for b in range(1, a):
            n = a2 + b * b
            if n > max_norm:
                break
            if is_p[n]:
                # a+bi et a-bi sont deux idéaux premiers distincts de norme n
                ideals.append((a, b, n))
                ideals.append((a, -b, n))
    return ideals


def gauss_divides(pa: int, pb: int, pnorm: int, da: int, db: int) -> bool:
    """Teste si (pa + i*pb) divise (da + i*db) dans Z[i]."""
    # (da + i*db) / (pa + i*pb) = ((da*pa + db*pb) + i*(db*pa - da*pb)) / pnorm
    re_num = da * pa + db * pb
    im_num = db * pa - da * pb
    return (re_num % pnorm == 0) and (im_num % pnorm == 0)


def singular_series_2d(da: int, db: int, ideals: List[Tuple[int, int, int]]) -> Tuple[float, List[str]]:
    """
    Calcule la constante singulière de Hardy-Littlewood 2D :
      S(delta) = prod_pi f_pi(delta)
      f_pi(delta) = N(pi)/(N(pi)-1)           si pi | delta
                  = N(pi)*(N(pi)-2)/(N(pi)-1)^2 sinon
    Retourne aussi les petits diviseurs premiers de delta (norme <= 100).
    """
    if ((da + db) & 1) == 1:
        # 1+i ne divise pas delta => f_{1+i}(delta) = 0
        return 0.0, []

    prod = 1.0
    divisors: List[str] = []
    for pa, pb, n in ideals:
        if gauss_divides(pa, pb, n, da, db):
            prod *= n / (n - 1.0)
            if n <= 100:
                sign = "+" if pb >= 0 else "-"
                lbl = f"{pa}" if pb == 0 else f"{pa}{sign}{abs(pb)}i"
                divisors.append(f"{lbl} (N={n})")
        else:
            prod *= (n * (n - 2.0)) / ((n - 1.0) * (n - 1.0))
    return prod, divisors


def build_html(
    out_path: Path,
    max_delta: int,
    R: int,
    n_primes: int,
    grid_emp: List[List[float]],
    grid_theo: List[List[float]],
    grid_res: List[List[float]],
    aniso_rows: List[dict],
) -> None:
    payload = json.dumps(
        {
            "max_delta": max_delta,
            "R": R,
            "n_primes": n_primes,
            "emp": grid_emp,
            "theo": grid_theo,
            "res": grid_res,
            "aniso": aniso_rows,
        },
        separators=(",", ":"),
    )

    html = f"""<!DOCTYPE html>
<html lang="fr">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>Champ Vectoriel 2D g(Δa, Δb) — Premiers de Gauss vs Série Singulière</title>
<style>
  :root {{
    --bg: #0b1020; --panel: #121933; --border: #25315c;
    --text: #e6ecff; --muted: #8fa1d1; --accent: #38bdf8;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0; font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
    background: var(--bg); color: var(--text); padding: 18px 22px;
  }}
  h1 {{ margin: 0 0 4px 0; font-size: 19px; }}
  .sub {{ color: var(--muted); font-size: 13px; margin-bottom: 16px; }}
  .maps {{
    display: grid; grid-template-columns: repeat(3, minmax(260px, 1fr));
    gap: 16px; margin-bottom: 20px;
  }}
  .card {{
    background: var(--panel); border: 1px solid var(--border); border-radius: 10px;
    padding: 12px 14px;
  }}
  .card h2 {{ margin: 0 0 4px 0; font-size: 14px; color: var(--accent); }}
  .card .desc {{ font-size: 12px; color: var(--muted); margin-bottom: 10px; min-height: 32px; }}
  canvas {{ width: 100%; aspect-ratio: 1 / 1; display: block; border-radius: 6px; background: #070b16; cursor: crosshair; }}
  .legend {{ display: flex; justify-content: space-between; font-size: 11px; color: var(--muted); margin-top: 6px; }}
  .grad {{ height: 8px; border-radius: 4px; margin-top: 4px; }}
  .inspector {{
    background: var(--panel); border: 1px solid var(--border); border-radius: 10px;
    padding: 12px 16px; margin-bottom: 18px; font-size: 13px;
    display: flex; flex-wrap: wrap; gap: 22px; align-items: center;
  }}
  .inspector strong {{ color: var(--accent); }}
  table {{ width: 100%; border-collapse: collapse; font-size: 12.5px; font-variant-numeric: tabular-nums; }}
  th, td {{ padding: 6px 8px; border-bottom: 1px solid #1e284c; text-align: right; }}
  th:first-child, td:first-child, td:nth-child(2), th:nth-child(2), td:last-child, th:last-child {{ text-align: left; }}
  th {{ color: var(--accent); }}
  .pos {{ color: #34d399; font-weight: 600; }}
  .neg {{ color: #fbbf24; font-weight: 600; }}
</style>
</head>
<body>
<h1>Champ Vectoriel de Corrélation 2D g(Δa, Δb) — Premiers de Gauss ℤ[i]</h1>
<div class="sub">Variogramme directionnel exact sur le disque R = {R} ({n_primes:,} premiers de Gauss) comparé au produit eulérien théorique S(Δa, Δb). Survolez une case pour inspecter le vecteur δ = Δa + i·Δb.</div>

<div class="inspector" id="inspector">
  <span>Survolez n'importe quel vecteur (Δa, Δb) sur une des trois cartes pour comparer <strong>g_emp</strong>, <strong>S_théo</strong> et le résidu <strong>g_emp / S_théo</strong>.</span>
</div>

<div class="maps">
  <div class="card">
    <h2>1. Champ empirique g_emp(Δa, Δb)</h2>
    <div class="desc">Nombre observé de paires (z, z+δ) divisé par le modèle de Cramér 2D (grille complète). Noir = interdit (damier).</div>
    <canvas id="cEmp" width="420" height="420"></canvas>
    <div class="grad" style="background:linear-gradient(90deg,#1e3a8a,#38bdf8,#fef08a,#f97316,#ef4444)"></div>
    <div class="legend"><span>1.4 (répulsion)</span><span>2.0 (neutre damier)</span><span>3.2+ (forte agrégation)</span></div>
  </div>
  <div class="card">
    <h2>2. Théorie exacte S(Δa, Δb)</h2>
    <div class="desc">Produit eulérien de Hardy-Littlewood 2D calculé à partir de la factorisation de δ dans ℤ[i].</div>
    <canvas id="cTheo" width="420" height="420"></canvas>
    <div class="grad" style="background:linear-gradient(90deg,#1e3a8a,#38bdf8,#fef08a,#f97316,#ef4444)"></div>
    <div class="legend"><span>1.4</span><span>2.0</span><span>3.2+</span></div>
  </div>
  <div class="card">
    <h2>3. Résidu R = g_emp / S_théo</h2>
    <div class="desc">Si la théorie explique 100 % de la structure spatiale, cette carte doit être uniformément grise (= 1.00).</div>
    <canvas id="cRes" width="420" height="420"></canvas>
    <div class="grad" style="background:linear-gradient(90deg,#2563eb,#64748b,#ef4444)"></div>
    <div class="legend"><span>0.95 (-5%)</span><span>1.00 (accord parfait)</span><span>1.05 (+5%)</span></div>
  </div>
</div>

<div class="card">
  <h2>Anisotropie pure : vecteurs de MÊME distance euclidienne |δ| mais de directions différentes</h2>
  <div class="desc">Preuve expérimentale et théorique que la corrélation spatiale 2D ne dépend pas seulement de la distance r = |δ|, mais de la direction (factorisation dans ℤ[i]).</div>
  <table>
    <thead>
      <tr>
        <th>Norme |δ|² (distance)</th>
        <th>Vecteur δ</th>
        <th>Angle</th>
        <th>g_emp</th>
        <th>S_théo</th>
        <th>Résidu</th>
        <th>Petits facteurs premiers de δ dans ℤ[i]</th>
      </tr>
    </thead>
    <tbody id="anisoBody"></tbody>
  </table>
</div>

<script>
const D = {payload};
const M = D.max_delta;
const SIZE = 2 * M + 1;

function colorHeat(v) {{
  if (v <= 0) return "#070b16";
  const t = Math.max(0, Math.min(1, (v - 1.4) / 1.8));
  const stops = [
    [30, 58, 138],
    [56, 189, 248],
    [254, 240, 138],
    [249, 115, 22],
    [239, 68, 68]
  ];
  const x = t * (stops.length - 1);
  const i = Math.min(stops.length - 2, Math.floor(x));
  const f = x - i;
  const r = Math.round(stops[i][0] + f * (stops[i+1][0] - stops[i][0]));
  const g = Math.round(stops[i][1] + f * (stops[i+1][1] - stops[i][1]));
  const b = Math.round(stops[i][2] + f * (stops[i+1][2] - stops[i][2]));
  return `rgb(${{r}},${{g}},${{b}})`;
}}

function colorResidual(v) {{
  if (v <= 0) return "#070b16";
  // Map [0.95, 1.00, 1.05] -> blue / neutral slate / red
  const diff = Math.max(-0.05, Math.min(0.05, v - 1.0)) / 0.05;
  if (diff < 0) {{
    const t = -diff;
    const r = Math.round(100 * (1 - t) + 37 * t);
    const g = Math.round(116 * (1 - t) + 99 * t);
    const b = Math.round(139 * (1 - t) + 235 * t);
    return `rgb(${{r}},${{g}},${{b}})`;
  }} else {{
    const t = diff;
    const r = Math.round(100 * (1 - t) + 239 * t);
    const g = Math.round(116 * (1 - t) + 68 * t);
    const b = Math.round(139 * (1 - t) + 68 * t);
    return `rgb(${{r}},${{g}},${{b}})`;
  }}
}}

function drawGrid(canvas, mat, colorFn, hoverCell) {{
  const ctx = canvas.getContext("2d");
  const W = canvas.width, H = canvas.height;
  const cell = W / SIZE;
  ctx.clearRect(0, 0, W, H);
  for (let row = 0; row < SIZE; row++) {{
    for (let col = 0; col < SIZE; col++) {{
      const da = col - M;
      const db = M - row;
      const val = mat[row][col];
      ctx.fillStyle = (da === 0 && db === 0) ? "#ffffff" : colorFn(val);
      ctx.fillRect(col * cell, row * cell, Math.ceil(cell), Math.ceil(cell));
    }}
  }}
  if (hoverCell) {{
    ctx.strokeStyle = "#ffffff";
    ctx.lineWidth = 2;
    ctx.strokeRect(hoverCell.col * cell + 1, hoverCell.row * cell + 1, cell - 2, cell - 2);
  }}
}}

const cEmp = document.getElementById("cEmp");
const cTheo = document.getElementById("cTheo");
const cRes = document.getElementById("cRes");
const inspector = document.getElementById("inspector");

function redrawAll(hover) {{
  drawGrid(cEmp, D.emp, colorHeat, hover);
  drawGrid(cTheo, D.theo, colorHeat, hover);
  drawGrid(cRes, D.res, colorResidual, hover);
}}

[cEmp, cTheo, cRes].forEach(c => {{
  c.addEventListener("mousemove", (e) => {{
    const rect = c.getBoundingClientRect();
    const col = Math.floor(((e.clientX - rect.left) / rect.width) * SIZE);
    const row = Math.floor(((e.clientY - rect.top) / rect.height) * SIZE);
    if (col < 0 || col >= SIZE || row < 0 || row >= SIZE) return;
    const da = col - M, db = M - row;
    const norm = da*da + db*db;
    const emp = D.emp[row][col];
    const theo = D.theo[row][col];
    const res = D.res[row][col];
    inspector.innerHTML = (da === 0 && db === 0)
      ? `<span>Origine <strong>δ = (0, 0)</strong></span>`
      : `<span>Vecteur <strong>δ = (${{da}}, ${{db}})</strong> &bull; |δ|² = ${{norm}} (d = ${{Math.sqrt(norm).toFixed(3)}})</span>` +
        `<span>g_emp = <strong>${{emp.toFixed(4)}}</strong></span>` +
        `<span>S_théo = <strong>${{theo.toFixed(4)}}</strong></span>` +
        `<span>Résidu g_emp / S_théo = <strong>${{res > 0 ? res.toFixed(4) : "N/A (interdit)"}}</strong></span>`;
    redrawAll({{ row, col }});
  }});
  c.addEventListener("mouseleave", () => redrawAll(null));
}});

document.getElementById("anisoBody").innerHTML = D.aniso.map(r => `
  <tr>
    <td><strong>${{r.norm}}</strong> (d = ${{Math.sqrt(r.norm).toFixed(3)}})</td>
    <td>(${{r.da}}, ${{r.db}})</td>
    <td>${{r.angle.toFixed(1)}}°</td>
    <td>${{r.emp.toFixed(4)}}</td>
    <td>${{r.theo.toFixed(4)}}</td>
    <td class="${{Math.abs(r.res - 1) < 0.015 ? 'pos' : 'neg'}}">${{r.res.toFixed(4)}}</td>
    <td>${{r.divs}}</td>
  </tr>
`).join("");

redrawAll(null);
</script>
</body>
</html>
"""
    out_path.write_text(html, encoding="utf-8")


def main() -> None:
    R = 700
    max_delta = 12  # Fenêtre [-12, +12] x [-12, +12] (couvre jusqu'à |delta|^2 = 288)
    R_in = R - int(math.ceil(math.sqrt(2) * max_delta)) - 2
    max_norm = R * R + 10

    print(f"1) Crible des premiers jusqu'à {max_norm:,} et construction de la grille Z[i] (R = {R})...")
    is_p = sieve_primes(max_norm)

    stride = 2 * R + 1
    offset = R
    gp_grid = bytearray(stride * stride)
    interior_primes: List[Tuple[int, int]] = []
    ring_prime_counts = [0] * (R + 1)
    ring_site_counts = [0] * (R + 1)
    total_primes = 0

    R2 = R * R
    R_in2 = R_in * R_in
    for a in range(-R, R + 1):
        max_b = math.isqrt(R2 - a * a)
        row_base = (a + offset) * stride + offset
        a2 = a * a
        for b in range(-max_b, max_b + 1):
            if a == 0 and b == 0:
                continue
            n2 = a2 + b * b
            r_bin = math.isqrt(n2)
            ring_site_counts[r_bin] += 1

            is_gp = False
            if a == 0:
                ab = abs(b)
                is_gp = bool(is_p[ab] and (ab & 3) == 3)
            elif b == 0:
                aa = abs(a)
                is_gp = bool(is_p[aa] and (aa & 3) == 3)
            else:
                is_gp = bool(is_p[n2])

            if is_gp:
                gp_grid[row_base + b] = 1
                total_primes += 1
                ring_prime_counts[r_bin] += 1
                if n2 <= R_in2:
                    interior_primes.append((a, b))

    # Densité radiale exacte par anneau r_bin (modèle nul de Cramér 2D sur grille complète)
    ring_rho = [
        (ring_prime_counts[r] / ring_site_counts[r]) if ring_site_counts[r] > 0 else 0.0
        for r in range(R + 1)
    ]

    # Pré-calcul exact de l'espérance indépendante E_indep(d) = sum_{z in Omega} rho(|z|)*rho(|z+delta|)
    def expected_pairs_for_norm(d2: int) -> float:
        d = math.sqrt(d2)
        n_ang = 24
        cos_vals = [math.cos(2.0 * math.pi * k / n_ang) for k in range(n_ang)]
        total_exp = 0.0
        for r in range(1, R_in + 1):
            cnt = ring_site_counts[r]
            if cnt == 0:
                continue
            rho_r = ring_rho[r]
            if rho_r == 0.0:
                continue
            r_center = r + 0.5
            avg_rho_shift = 0.0
            for c in cos_vals:
                r2_shift = r_center * r_center + d2 + 2.0 * r_center * d * c
                rb = min(R, int(math.sqrt(max(0.0, r2_shift))))
                avg_rho_shift += ring_rho[rb]
            avg_rho_shift /= n_ang
            total_exp += cnt * rho_r * avg_rho_shift
        return total_exp

    print(f"   Premiers de Gauss dans R = {R} : {total_primes:,} (dont {len(interior_primes):,} intérieurs R_in = {R_in})")
    print("2) Calcul du produit eulérien théorique S(da, db) (idéaux premiers jusqu'à norme 50 000)...")
    ideals = get_gaussian_prime_ideals(50_000, is_p)

    # Liste des vecteurs canoniques (0 <= db <= da <= max_delta, non nuls)
    canonical_results: Dict[Tuple[int, int], dict] = {}
    exp_cache: Dict[int, float] = {}

    for da in range(0, max_delta + 1):
        for db in range(0, da + 1):
            if da == 0 and db == 0:
                continue
            d2 = da * da + db * db
            if d2 not in exp_cache:
                exp_cache[d2] = expected_pairs_for_norm(d2)

            # Générer toutes les directions symétriques D_4 distinctes pour réduire la variance x8
            sym_dirs = set()
            for sa in (-1, 1):
                for sb in (-1, 1):
                    sym_dirs.add((sa * da, sb * db))
                    sym_dirs.add((sa * db, sb * da))

            obs_total = 0
            for xa, xb in sym_dirs:
                for a, b in interior_primes:
                    if gp_grid[(a + xa + offset) * stride + (b + xb + offset)]:
                        obs_total += 1
            obs_avg = obs_total / len(sym_dirs)
            exp_val = exp_cache[d2]
            g_emp = obs_avg / exp_val if exp_val > 0 else 0.0
            s_theo, divs = singular_series_2d(da, db, ideals)
            res = (g_emp / s_theo) if s_theo > 0 else 0.0

            canonical_results[(da, db)] = {
                "da": da,
                "db": db,
                "norm": d2,
                "obs": obs_avg,
                "exp": exp_val,
                "emp": g_emp,
                "theo": s_theo,
                "res": res,
                "divs": ", ".join(divs) if divs else "aucun <= 100",
                "angle": math.degrees(math.atan2(db, da)),
            }

    # 3) Statistiques globales sur le résidu R = g_emp / S_theo (vecteurs pairs autorisés)
    valid = [v for v in canonical_results.values() if v["theo"] > 0]
    residuals = [v["res"] for v in valid]
    mean_res = sum(residuals) / len(residuals)
    std_res = math.sqrt(sum((x - mean_res) ** 2 for x in residuals) / len(residuals))
    max_dev = max(valid, key=lambda v: abs(v["res"] - 1.0))

    print("\n" + "=" * 96)
    print(f"TEST GLOBAL DU RÉSIDU R(δ) = g_emp(δ) / S_théo(δ) sur {len(valid)} vecteurs canoniques (|da|,|db| <= {max_delta})")
    print("=" * 96)
    print(f"  Moyenne du résidu g_emp / S_théo : {mean_res:.5f}   (théorie pure = 1.00000)")
    print(f"  Écart-type relatif entre vecteurs: {std_res:.5f}   ({100*std_res:.2f} %)")
    print(f"  Plus grand écart observé         : δ=({max_dev['da']},{max_dev['db']}) |δ|²={max_dev['norm']} -> R={max_dev['res']:.4f}")

    # 4) Détection de TOUTES les normes avec anisotropie pure (plusieurs vecteurs canoniques de même |δ|² !)
    by_norm: Dict[int, List[dict]] = defaultdict(list)
    for v in valid:
        by_norm[v["norm"]].append(v)

    aniso_norms = sorted(n for n, lst in by_norm.items() if len(lst) >= 2)
    print("\n" + "=" * 98)
    print("PREUVE D'ANISOTROPIE DIRECTIONNELLE PURE (vecteurs de MÊME distance euclidienne |δ|)")
    print("=" * 98)
    print(f"{'Norme':>5} {'Dist':>6} | {'δ=(da,db)':<10} {'Angle':>6} | {'g_emp':>7} {'S_théo':>7} {'Résidu':>7} | Diviseurs dans Z[i]")
    print("-" * 98)
    aniso_rows = []
    for n in aniso_norms:
        lst = sorted(by_norm[n], key=lambda v: -v["theo"])
        for v in lst:
            print(
                f"{n:>5} {math.sqrt(n):>6.3f} | ({v['da']:>2},{v['db']:>2})    {v['angle']:>5.1f}° | "
                f"{v['emp']:>7.4f} {v['theo']:>7.4f} {v['res']:>7.4f} | {v['divs']}"
            )
            aniso_rows.append(v)
        ratio_emp = lst[0]["emp"] / lst[-1]["emp"]
        ratio_theo = lst[0]["theo"] / lst[-1]["theo"]
        print(f"      -> Ratio max/min à distance FIXE d={math.sqrt(n):.3f} : empirique = {ratio_emp:.4f}x | théorique = {ratio_theo:.4f}x")
        print("-" * 98)

    # 5) Vérifier une tendance éventuelle du résidu R(δ) en fonction de la distance |δ| !
    print("\nTENDANCE DU RÉSIDU R(δ) = g_emp / S_théo EN FONCTION DE LA DISTANCE |δ| :")
    bins = [(0, 4), (4, 7), (7, 10), (10, 13), (13, 18)]
    for lo, hi in bins:
        sub = [v["res"] for v in valid if lo <= math.sqrt(v["norm"]) < hi]
        if sub:
            avg_b = sum(sub) / len(sub)
            print(f"  d in [{lo:>2}, {hi:>2}[ ({len(sub):>2} vecteurs) : résidu moyen = {avg_b:.5f}  (écart = {100*(avg_b-1):+.3f} %)")

    # 6) Construction des grilles 25x25 pour l'observatoire HTML
    size = 2 * max_delta + 1
    grid_emp = [[0.0] * size for _ in range(size)]
    grid_theo = [[0.0] * size for _ in range(size)]
    grid_res = [[0.0] * size for _ in range(size)]
    for row in range(size):
        db = max_delta - row
        for col in range(size):
            da = col - max_delta
            if da == 0 and db == 0:
                continue
            key = (max(abs(da), abs(db)), min(abs(da), abs(db)))
            v = canonical_results[key]
            grid_emp[row][col] = round(v["emp"], 5)
            grid_theo[row][col] = round(v["theo"], 5)
            grid_res[row][col] = round(v["res"], 5)

    out_html = Path(__file__).resolve().parent / "champ_vectoriel_2d.html"
    build_html(out_html, max_delta, R, total_primes, grid_emp, grid_theo, grid_res, aniso_rows)
    print(f"\nCarte interactive générée : {out_html}")


if __name__ == "__main__":
    main()
