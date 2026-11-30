# Preuves complètes et pédagogiques — Résolutions et contre-exemples pour les conjectures de Cohen (2025) sur les nombres cycliques

**Référence cible** : Joel E. Cohen, *Conjectures about Primes and Cyclic Numbers*, Journal of Integer Sequences, Vol. 28 (2025), Article 25.4.7 (`arXiv:2508.08335`).  
**Numérotation** : tous les numéros de conjectures ci-dessous correspondent à la **numérotation publiée** du document LaTeX de Cohen (compteur partagé `\newtheorem{conjecture}[theorem]{Conjecture}`).

---

## Rappel fondamental (niveau prépa)

Un entier $n \ge 1$ est dit **cyclique** ($n \in \mathcal{C}$) si tout groupe d'ordre $n$ est cyclique. Par le théorème de Szele (1947), cela équivaut à :
$$\gcd(n, \varphi(n)) = 1,$$
c'est-à-dire :
1. $n$ est **sans facteur carré** ($p^2 \nmid n$ pour tout premier $p$), et
2. pour tous diviseurs premiers distincts $p, q \mid n$, **$p \nmid (q - 1)$**.

Conséquences immédiates :
- Tout nombre premier est cyclique ($\mathbb{P} \subset \mathcal{C}$).
- $1$ et $2$ sont cycliques, et **aucun nombre pair $> 2$ n'est cyclique** (si $n = 2m$ avec $m > 1$, soit $4 \mid n$, soit $m$ a un facteur premier impair $q$ et $2 \mid (q - 1)$).
- On note $c_1 < c_2 < c_3 < \dots$ la suite croissante des nombres cycliques : $1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, \dots$
- Par le théorème d'Erdős (1948), la fonction de comptage $C(x) = \#\{c \in \mathcal{C} : c \le x\}$ vérifie :
  $$C(x) \sim \frac{e^{-\gamma} x}{\ln\ln\ln x} \qquad \Longleftrightarrow \qquad c_n \sim e^\gamma n \ln\ln\ln n \qquad (n \to \infty).$$

---

## Bloc 1 — Théorème Maître : nombres cycliques dans les intervalles courts $(x - x^{0{,}45}, x]$

### L'idée simple (en 3 phrases)
On connaît (Iwaniec & Laborde, 1981) un théorème fort qui garantit au moins $\gg x^{0{,}45}/\ln x$ nombres $P_2$ (premiers ou produits $pq$ de deux grands premiers $\ge x^{0{,}09}$) dans l'intervalle court $(x - x^{0{,}45}, x]$. Un tel nombre $m = pq$ ne peut échouer à être cyclique que si $p = q$ ou si $p \mid (q - 1)$. Notre **Lemme 1** (6 lignes d'arithmétique élémentaire) montre que ces « mauvais $P_2$ » sont au plus $O(x^{0{,}36})$ — infiniment moins que $x^{0{,}45}/\ln x$ — donc presque tous ces $P_2$ sont **cycliques** !

### Lemme 1 (Majoration élémentaire des $P_2$ non cycliques dans un intervalle court)
Soient $x \ge 10$, $1 \le H \le x/2$, et $z \ge 2$. Notons $\mathcal{N}_2(x - H, H; z)$ le nombre d'entiers **non cycliques** $m \in (x - H, x]$ tels que $\Omega(m) \le 2$ (au plus deux facteurs premiers avec multiplicité) et dont tout facteur premier vérifie $p \ge z$. Alors :
$$\mathcal{N}_2(x - H, H; z) \;\le\; 1 + \frac{H}{2\sqrt{x - H}} + \frac{2H}{z} + 3 x^{1/3} + 2 H x^{-1/3}.$$

#### Démonstration
Soit $m \in (x - H, x]$ vérifiant $\Omega(m) \le 2$, $P^-(m) \ge z$, et $m \notin \mathcal{C}$. Comme tout nombre premier est cyclique, $\Omega(m) = 2$ et deux cas seulement sont possibles :

1. **$m = p^2$ (carré d'un nombre premier)** :
   Les racines $\sqrt{m}$ tombent dans $(\sqrt{x - H}, \sqrt{x}]$, intervalle de longueur
   $$\sqrt{x} - \sqrt{x - H} = \frac{H}{\sqrt{x} + \sqrt{x - H}} \le \frac{H}{2\sqrt{x - H}},$$
   qui contient donc au plus $1 + \dfrac{H}{2\sqrt{x - H}}$ entiers.

2. **$m = pq$ avec $z \le p < q$ premiers et $p \mid (q - 1)$** :
   Découpons selon le seuil $Y = x^{1/3}$.
   * **Sous-cas 2a ($z \le p \le x^{1/3}$)** :
     Pour un tel $p$ fixé, $q = m / p$ appartient à l'intervalle $\left(\frac{x - H}{p},\; \frac{x}{p}\right]$ (de longueur $\frac{H}{p}$) et vérifie $q \equiv 1 \pmod p$. Un intervalle semi-ouvert de longueur $L$ contient au plus $\lfloor L/p \rfloor + 1 \le \frac{L}{p} + 1$ entiers dans une classe de congruence donnée modulo $p$. Il y a donc au plus $\frac{H}{p^2} + 1$ choix pour $q$. En sommant sur tous les entiers $p \in [z, x^{1/3}]$ :
     $$\sum_{z \le p \le x^{1/3}} \left(\frac{H}{p^2} + 1\right) \le H \left(\frac{1}{z^2} + \int_z^\infty \frac{dt}{t^2}\right) + x^{1/3} \le \frac{2H}{z} + x^{1/3}.$$
   * **Sous-cas 2b ($x^{1/3} < p < q$)** :
     Écrivons $q = 1 + t p$ avec $t \in \mathbb{N}^*$. Alors $m = t p^2 + p \in (x - H, x]$. Comme $p > x^{1/3}$ et $t p^2 < m \le x$, on a nécessairement $1 \le t \le \lfloor x^{1/3} \rfloor$.
     Fixons un tel $t \ge 1$, et posons $f_t(u) = t u^2 + u$ pour $u > 0$. Pour tout $u > x^{1/3}$ tel que $f_t(u) > x - H \ge x/2$, on a $u < u^2 \le t u^2$, donc $2 t u^2 > t u^2 + u > x/2$, d'où $u > \frac{1}{2}\sqrt{x/t}$ et :
     $$f_t'(u) = 2 t u + 1 > \sqrt{t x}.$$
     Par le théorème des accroissements finis, si $K_t \ge 1$ entiers $u$ vérifient $f_t(u) \in (x - H, x]$, alors la distance entre le plus petit et le plus grand vaut au moins $K_t - 1$, donc $H > (K_t - 1)\sqrt{t x}$, soit $K_t \le 1 + \frac{H}{\sqrt{t x}}$.
     En sommant sur $1 \le t \le T := \lfloor x^{1/3} \rfloor$ et en utilisant $\sum_{t=1}^T t^{-1/2} \le 2\sqrt{T} \le 2 x^{1/6}$ :
     $$\sum_{t=1}^T K_t \le T + \frac{H}{\sqrt{x}} \cdot 2 x^{1/6} \le x^{1/3} + 2 H x^{-1/3}.$$

En additionnant les bornes des cas 1, 2a et 2b (avec $x^{1/3} + x^{1/3} \le 3 x^{1/3}$), on obtient l'inégalité annoncée. $\square$

---

### Théorème 1 (Nombres cycliques dans $(x - x^{0{,}45}, x]$)
Il existe une constante absolue $c_0 > 0$ (par exemple $c_0 = \frac{1}{121}$) telle que, pour tout $x$ suffisamment grand, l'intervalle $(x - x^{0{,}45}, x]$ contienne au moins $c_0 \dfrac{x^{0{,}45}}{\ln x}$ nombres cycliques.  
En particulier, pour tout $n$ suffisamment grand :
$$c_{n+1} - c_n < c_{n+1}^{0{,}45} \qquad \text{et} \qquad c_{n+1} - c_n < 2\, c_n^{0{,}45}.$$

#### Démonstration
D'après la preuve du Théorème 2 d'Iwaniec et Laborde (*Ann. Inst. Fourier*, 31(4), 1981, §2 p. 39 et §7 p. 54), pour $\theta = 0{,}45$, en posant $y = x^{0{,}45}$ et $D = x^{\frac{28\theta - 5}{14} - 2\varepsilon} = x^{\frac{19}{35} - 2\varepsilon}$ (avec $\varepsilon > 0$ assez petit pour que $D^{1/6} \ge x^{0{,}09}$), la somme pondérée $W(\mathcal{A})$ compte avec un poids dans $[0, 1]$ uniquement des entiers $m \in (x - x^{0{,}45}, x]$ vérifiant $\Omega(m) \le 2$ et $P^-(m) \ge D^{1/6} \ge x^{0{,}09}$, et satisfait pour $x$ assez grand :
$$\sum_{\substack{m \in (x - x^{0{,}45},\, x] \\ \Omega(m) \le 2,\; P^-(m) \ge x^{0{,}09}}} 1 \;\ge\; W(\mathcal{A}) \;\ge\; \frac{x^{0{,}45}}{\ln D}\cdot \frac{12}{2c - b - 1}\big[G(b, c) - \varepsilon\big] \;\ge\; \frac{1}{120}\frac{x^{0{,}45}}{\ln x}$$
(avec $b \approx 4{,}8698$, $c \approx 5{,}1828$, $G(b, c) \approx 0{,}00177$ et $\ln D \approx 0{,}5429 \ln x$).

En appliquant le Lemme 1 avec $H = x^{0{,}45}$ et $z = x^{0{,}09}$, le nombre d'éléments non cycliques parmi ceux-ci est au plus :
$$\mathcal{N}_2(x - x^{0{,}45}, x^{0{,}45};\; x^{0{,}09}) \;\le\; 2 + 2 x^{0{,}36} + 3 x^{1/3} + 2 x^{0{,}117} = O(x^{0{,}36}) = o\!\left(\frac{x^{0{,}45}}{\ln x}\right).$$
Par soustraction, pour tout $x$ assez grand, l'intervalle $(x - x^{0{,}45}, x]$ contient au moins $\frac{1}{121} \frac{x^{0{,}45}}{\ln x}$ nombres cycliques.

En choisissant $x = c_{n+1}$ assez grand pour que $\frac{1}{121}\frac{c_{n+1}^{0{,}45}}{\ln c_{n+1}} \ge 2$, l'intervalle $(c_{n+1} - c_{n+1}^{0{,}45}, c_{n+1}]$ contient au moins un autre nombre cyclique strictement inférieur à $c_{n+1}$, donc inférieur ou égal à $c_n$. Ainsi $c_n > c_{n+1} - c_{n+1}^{0{,}45}$, soit $c_{n+1} - c_n < c_{n+1}^{0{,}45}$. Comme $c_{n+1} < 2 c_n$ (par le postulat de Bertrand puisque $\mathbb{P} \subset \mathcal{C}$), on en déduit $c_{n+1} - c_n < 2^{0{,}45} c_n^{0{,}45} < 2 c_n^{0{,}45}$. $\square$

---

### Corollaire 1 (Effet domino sur 11 conjectures de Cohen, 2025)
Le Théorème 1 entraîne immédiatement :

1. **Résolution complète de la Conjecture 46 (`conj:Ribenboim4cyclics`)** — *et même son renforcement à tout $t \in (0, 0{,}55)$* :
   Pour tout réel $t \in (0, 0{,}55)$ (en particulier tout $t \in (0, 1/2]$), par concavité de $u \mapsto u^t$ sur $]0, +\infty[$ :
   $$0 < c_{n+1}^t - c_n^t \le t\, c_n^{t - 1}(c_{n+1} - c_n) < 2t\, c_n^{t - 0{,}55} \xrightarrow[n \to \infty]{} 0.$$
2. **Résolution complète de la partie générale de la Conjecture 47 (`conj:Visser4cyclics`)** :
   En prenant $t = 1/2$ ci-dessus, $\sqrt{c_{n+1}} - \sqrt{c_n} \to 0$, donc pour tout $\varepsilon > 0$ il existe $N(\varepsilon)$ tel que $\sqrt{c_{n+1}} - \sqrt{c_n} < \varepsilon$ pour tout $n > N(\varepsilon)$.
3. **Résolution complète de la partie générale de la Conjecture 49 (`conj:KMSZ4cyclics`)** :
   Pour tout $k \in \mathbb{Z}$, comme $2 c_n^{0{,}45} - \sqrt{c_n} \to -\infty$, il existe $N(k)$ tel que $c_{n+1} - c_n < \sqrt{c_n} + k$ pour tout $n > N(k)$.
4. **Résolution complète de la Conjecture 24 (`conj:Brocardkcyclic`, $k$-fold Brocard)** :
   Pour tout $n \ge 3$, $c_{n+1} \ge c_n + 2$, donc l'intervalle $(c_n^2, c_{n+1}^2)$ est de longueur $\ge 4 c_n + 4 > 4 (c_{n+1}^2)^{0{,}45}$ pour $n$ grand. Par le Théorème 1, il contient $\gg c_n^{0{,}9}/\ln c_n \to +\infty$ nombres cycliques ; donc pour tout $k \in \mathbb{N}$ il existe $C(k)$ tel que $(c_n^2, c_{n+1}^2)$ contienne au moins $k$ nombres cycliques pour tout $n \ge C(k)$.
5. **Résolutions asymptotiques (pour tout $n$ suffisamment grand)** des **Conjectures 6** (Legendre), **7** (Desboves), **19** (existence dans Oppermann : $[n^2 - n, n^2]$ et $[n^2, n^2 + n]$ sont de longueur $n = (n^2)^{1/2} \gg (n^2)^{0{,}45}$), **23** (Brocard), **25** (Schinzel $P_1$), **44** (Andrica) et **50** (Carneiro).

---

## Bloc 2 — Preuves complètes (pour TOUT $n$) des Conjectures 54 et 56

### L'idée simple
Tout nombre premier est cyclique. Or on connaît des théorèmes classiques qui garantissent un nombre premier dans $(x, \alpha x)$ dès que $x \ge x_0$. Cela majore immédiatement $c_{n+k} < \alpha^k c_n$ pour tout $c_n \ge x_0$, et il ne reste qu'une petite poignée de cas finis $c_n < x_0$ à vérifier directement !

### Théorème 2 (Résolution complète de la Conjecture 54 — Ishikawa pour les cycliques)
Pour tout entier $n > 2$, on a $c_n + c_{n+1} > c_{n+2}$.

#### Démonstration
Par le théorème de Nagura (*Proc. Japan Acad.* 28, 1952, pp. 177–181), pour tout réel $x \ge 25$, l'intervalle $(x, \frac{6}{5} x)$ contient au moins un nombre premier, donc au moins un nombre cyclique.  
Pour tout $n \ge 12$, on a $c_n \ge c_{12} = 29 \ge 25$, donc :
$$c_{n+1} < \frac{6}{5} c_n \qquad \text{et} \qquad c_{n+2} < \frac{6}{5} c_{n+1} < \frac{36}{25} c_n = 1{,}44\, c_n < 2 c_n < c_n + c_{n+1}.$$
Les 9 cas restants ($n = 3, \dots, 11$) se vérifient directement sur $(c_3, \dots, c_{13}) = (3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31)$ : $3+5>7$, $5+7>11$, $7+11>13$, $11+13>15$, $13+15>17$, $15+17>19$, $17+19>23$, $19+23>29$, $23+29>31$. $\square$

---

### Théorème 3 (Résolution complète de la Conjecture 56 — Somme de 3 vs Somme de 2)
Pour tout entier $n > 9$, on a $c_n + c_{n+1} + c_{n+2} > c_{n+3} + c_{n+4}$.

#### Démonstration
Par le théorème de Rohrbach et Weis (*J. Reine Angew. Math.* 214/215, 1964, pp. 432–440), pour tout réel $x \ge 118$, l'intervalle $(x, \frac{14}{13} x)$ contient au moins un nombre premier, donc au moins un nombre cyclique.  
Pour tout $n \ge 44$, on a $c_n \ge c_{44} = 119 \ge 118$. En appliquant ce résultat 4 fois par récurrence, on obtient $c_{n+k} < \left(\frac{14}{13}\right)^k c_n$ pour $k \in \{1, 2, 3, 4\}$, d'où :
$$c_{n+3} + c_{n+4} < \left[\left(\frac{14}{13}\right)^3 + \left(\frac{14}{13}\right)^4\right] c_n = \frac{74\,088}{28\,561}\, c_n < 2{,}60\, c_n < 3 c_n < c_n + c_{n+1} + c_{n+2}.$$
Les 34 cas finis $n = 10, 11, \dots, 43$ sont vérifiés exhaustivement (marge minimale $+7$ atteinte en $n = 10$, vérifiée par [verify_all_proofs_cohen.py](file:///c:/Users/Pc/Documents/HarmoniePremier/verify_all_proofs_cohen.py)). $\square$

---

## Bloc 3 — Réfutation et version corrigée de la Conjecture 59 (Panaitopol pour les cycliques)

### L'idée simple
Cohen affirmait que $c_{mn} < c_m c_n$ pour tous $3 \le m \le n$ sauf $(3, 3)$ et $(5, 5..10)$. En réalité :
- Pour $m = 3$, comme $c_3 = 3$, supposer $c_{3n} \le 3 c_n$ pour tout grand $n$ forcerait $c_{3^k N_0} / (3^k N_0)$ à rester borné, ce qui est impossible car $c_k/k \to +\infty$ ! Donc la conjecture échoue pour une **infinité** de $n$ (dès $(3, 4)$ : $c_{12} = 29 > 15 = c_3 c_4$).
- Pour $m \ge 4$, comme tout pair $> 2$ est non cyclique, on a $c_m \ge 2m - 3$, donc $\frac{m}{c_m} \le \frac{4}{5} < 1$ uniformément pour tout $m \ge 4$ ! Cela force $c_{mn} < c_m c_n$ pour tous les couples $4 \le m \le n$ sauf au plus un nombre **fini** d'exceptions (dont les 8 exceptions $(4, 4), \dots, (4, 11)$ manquées par Cohen).

### Théorème 4 (Réfutation et rectification de la Conjecture 59)
1. **Réfutation pour $m = 3$** : L'inégalité $c_{3n} > c_3 c_n$ (soit $c_{3n} > 3 c_n$) a lieu pour une **infinité** d'entiers $n \ge 3$ (et en particulier pour chaque $n \in [3, 484\,521]$, à commencer par le contre-exemple manqué $(3, 4)$ où $c_{12} = 29 > 15 = c_3 c_4$). Plus précisément, toute suite géométrique $\{3^k r\}_{k \ge 0}$ ($r \ge 1$) contient une infinité de contre-exemples.
2. **Exceptions manquées pour $m = 4$** : Pour les 8 couples $(4, h)$ avec $h \in \{4, 5, 6, 7, 8, 9, 10, 11\}$, on a l'inégalité inverse $c_{4h} > c_4 c_h$ (de $c_{16} = 37 > 25 = c_4^2$ jusqu'à $c_{44} = 119 > 115 = c_4 c_{11}$).
3. **Théorème corrigé pour $m \ge 4$** : Il existe un entier $N_0$ tel que, pour **tout** couple $(m, n)$ vérifiant $4 \le m \le n$ et $n \ge N_0$, on ait $c_{m \cdot n} < c_m c_n$. En particulier, il n'existe qu'un nombre **fini** d'exceptions à $c_{mn} < c_m c_n$ pour $4 \le m \le n$ (aucune autre exception trouvée pour $mn \le 1\,453\,565$, i.e. $c_{mn} \le 5 \times 10^6$).

#### Démonstration
1. Supposons par l'absurde qu'il existe $r \ge 1$ et $K \ge 0$ tels que $c_{3 \cdot (3^k r)} \le 3 c_{3^k r}$ pour tout $k \ge K$. Par récurrence immédiate sur $j \ge 0$, on obtient $c_{3^{K+j} r} \le 3^j c_{3^K r}$, soit :
   $$\frac{c_{3^{K+j} r}}{3^{K+j} r} \;\le\; \frac{c_{3^K r}}{3^K r} \qquad (\forall j \ge 0).$$
   Or par le théorème d'Erdős (1948), $c_N / N \sim e^\gamma \ln\ln\ln N \to +\infty$ quand $N \to \infty$ : contradiction. Ainsi $c_{3n} > c_3 c_n$ pour une infinité d'éléments de chaque suite $\{3^k r\}$.

2. Vérification directe : $c_4 = 5$ et pour $h = 4, \dots, 11$, $(c_{4h}, 5 c_h)$ vaut respectivement $(37, 25)$, $(51, 35)$, $(65, 55)$, $(73, 65)$, $(85, 75)$, $(95, 85)$, $(107, 95)$ et $(119, 115)$ (avec $c_{4h} > 5 c_h$ dans les 8 cas ; à partir de $h = 12$, $c_{48} = 133 < 145 = 5 c_{12}$).

3. Comme $c_1 = 1$, $c_2 = 2$ et tout entier cyclique $c_j$ ($j \ge 3$) est impair et $\ge 3$, on a $c_j \ge 2j - 3$ pour tout $j \ge 3$. On vérifie aussitôt que :
   - pour $m = 4$ : $\frac{m}{c_m} = \frac{4}{5}$,
   - pour $m \ge 5$ : $4 c_m \ge 8m - 12 = 5m + (3m - 12) > 5m$, donc $\frac{m}{c_m} < \frac{4}{5}$.
   Ainsi $\frac{m}{c_m} \le \frac{4}{5}$ pour **tout** $m \ge 4$.

   D'après le théorème d'Erdős (1948), $c_k \sim e^\gamma k \ln\ln\ln k$. Il existe donc $N_0 \ge 16$ tel que pour tout $k \ge N_0$ :
   $$0{,}95\, e^\gamma k \ln\ln\ln k \;\le\; c_k \;\le\; 1{,}05\, e^\gamma k \ln\ln\ln k,$$
   et tel que pour tout $n \ge N_0$, $\dfrac{\ln\ln\ln(n^2)}{\ln\ln\ln n} \le 1{,}05$ (car $\ln\ln(n^2) = \ln\ln n + \ln 2$, donc le quotient tend vers $1$).

   Alors, pour **tout** couple $(m, n)$ vérifiant $4 \le m \le n$ et $n \ge N_0$, on a $N_0 \le n < mn \le n^2$, d'où :
   $$\frac{c_{mn}}{c_m c_n} = \frac{m}{c_m} \cdot \frac{c_{mn} / (mn)}{c_n / n} \;\le\; \frac{4}{5} \cdot \frac{1{,}05\, \ln\ln\ln(n^2)}{0{,}95\, \ln\ln\ln n} \;\le\; \frac{4}{5} \cdot \frac{1{,}05^2}{0{,}95} < 0{,}93 < 1.$$
   Donc $c_{mn} < c_m c_n$ dès que $4 \le m \le n$ et $n \ge N_0$. Il n'y a donc qu'un nombre fini d'exceptions dans la région $4 \le m \le n$. $\square$

---

## Bloc 4 — Preuves complètes des Conjectures 60 (Vrba) et 61 (Hassani)

### Théorème 5 (Résolution complète des Conjectures 60 et 61)
$$\lim_{n \to \infty} \frac{c_n}{\left(\prod_{j=1}^n c_j\right)^{1/n}} = e \qquad \text{et} \qquad \lim_{n \to \infty} \frac{(c_1 + \cdots + c_n)/n}{\left(\prod_{j=1}^n c_j\right)^{1/n}} = \frac{e}{2}.$$

#### Démonstration
Posons $h(t) = \ln(\ln\ln\ln t)$ pour $t \ge 16$ (fonction $C^1$, strictement croissante, telle que $h'(t) = \frac{1}{t \ln t \ln\ln t \ln\ln\ln t}$).  
Par le théorème d'Erdős (1948), $c_j = e^\gamma j \ln\ln\ln j \cdot e^{\eta_j}$ avec $\eta_j \to 0$, soit pour $j \ge 16$ :
$$\ln c_j = \gamma + \ln j + h(j) + \eta_j.$$
Calculons l'exposant :
$$E_n := \ln c_n - \frac{1}{n}\sum_{j=1}^n \ln c_j = \left(\ln n - \frac{1}{n}\sum_{j=1}^n \ln j\right) + \left(h(n) - \frac{1}{n}\sum_{j=16}^n h(j)\right) + \left(\eta_n - \frac{1}{n}\sum_{j=16}^n \eta_j\right) + O\!\left(\frac{h(n) + 1}{n}\right).$$
Étudions chaque terme quand $n \to \infty$ :
1. Par la formule de Stirling, $\sum_{j=1}^n \ln j = \ln(n!) = n \ln n - n + O(\ln n)$, donc le premier terme tend vers **$1$**.
2. Comme $\eta_j \to 0$, le théorème de Cesàro donne $\frac{1}{n}\sum_{j=16}^n \eta_j \to 0$, donc le troisième terme tend vers **$0$**.
3. Comme $h$ est croissante sur $[16, n]$, la comparaison série–intégrale donne :
   $$0 \le n h(n) - \sum_{j=16}^n h(j) \le \int_{16}^n \big(h(n) - h(t)\big)\,dt + O\big(h(n)\big).$$
   En intégrant par parties :
   $$\int_{16}^n \big(h(n) - h(t)\big)\,dt = -16\big(h(n) - h(16)\big) + \int_{16}^n t\, h'(t)\,dt \le \int_{16}^n \frac{dt}{\ln t \ln\ln t \ln\ln\ln t}.$$
   Or l'intégrande tend vers $0$ en $+\infty$, donc sa moyenne $\frac{1}{n}\int_{16}^n \frac{dt}{\ln t \ln\ln t \ln\ln\ln t} \to 0$. Ainsi le deuxième terme tend vers **$0$**.

On obtient donc $E_n \to 1$, d'où :
$$\frac{c_n}{\left(\prod_{j=1}^n c_j\right)^{1/n}} = e^{E_n} \xrightarrow[n \to \infty]{} e,$$
ce qui démontre la **Conjecture 60**.

Enfin, par le Théorème 1 de Cohen (2025, `thm:sumofcyclics`, pour $k = 1$), on sait déjà que $\frac{c_1 + \cdots + c_n}{n} \sim \frac{c_n}{2}$. En multipliant par la limite précédente :
$$\frac{(c_1 + \cdots + c_n)/n}{\left(\prod_{j=1}^n c_j\right)^{1/n}} = \frac{(c_1 + \cdots + c_n)/n}{c_n} \cdot \frac{c_n}{\left(\prod_{j=1}^n c_j\right)^{1/n}} \xrightarrow[n \to \infty]{} \frac{1}{2} \cdot e = \frac{e}{2},$$
ce qui démontre la **Conjecture 61**. $\square$
