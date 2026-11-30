# Jalon 1 — Formalisation et démonstrations : champ vectoriel criblé et anisotropie directionnelle sur les anneaux quadratiques imaginaires principaux

Ce document rassemble les définitions rigoureuses et les démonstrations complètes des **Théorèmes 1, 2, 3A et 3B** qui constituent le socle théorique de l'article. Toutes les formules ont été vérifiées numériquement par le script [jalon1_verif_theoremes.py](file:///c:/Users/Pc/Documents/HarmoniePremier/jalon1_verif_theoremes.py).

---

## 1. Cadre algébrique et notations

Soit $K = \mathbb{Q}(\sqrt{-d})$ un corps quadratique imaginaire de discriminant fondamental $D_K < 0$ dont l'anneau des entiers $O_K$ est **principal** (les 9 anneaux de Heegner : $d \in \{1, 2, 3, 7, 11, 19, 43, 67, 163\}$), en particulier :
- l'anneau des **entiers de Gauss** $O_K = \mathbb{Z}[i]$ ($d = 1$, $D_K = -4$, réseau carré),
- l'anneau des **entiers d'Eisenstein** $O_K = \mathbb{Z}[\omega]$ avec $\omega = \frac{-1+i\sqrt{3}}{2}$ ($d = 3$, $D_K = -3$, réseau hexagonal).

Pour tout $\alpha \in O_K$, on note $N(\alpha) = |\alpha|^2 = \alpha \bar{\alpha} \in \mathbb{N}$ sa norme algébrique (carré de la distance euclidienne dans $\mathbb{C}$). Pour un idéal non nul $\mathfrak{a} \subset O_K$, sa norme est $N(\mathfrak{a}) = |O_K / \mathfrak{a}|$ ; comme $O_K$ est principal, si $\mathfrak{a} = (\alpha)$, alors $N(\mathfrak{a}) = N(\alpha)$.

On note $\chi_K(p) = \left(\frac{D_K}{p}\right) \in \{-1, 0, +1\}$ le symbole de Kronecker associé à $K$. Pour tout nombre premier rationnel $p$ :
1. **Ramifié** ($\chi_K(p) = 0$) : $(p) = \mathfrak{p}^2$ avec un unique idéal premier $\mathfrak{p}$ de norme $N(\mathfrak{p}) = p$.
2. **Inerte** ($\chi_K(p) = -1$) : $(p)$ reste premier, d'unique idéal premier de norme $N((p)) = p^2$.
3. **Décomposé** ($\chi_K(p) = +1$) : $(p) = \mathfrak{p}\bar{\mathfrak{p}}$ avec deux idéaux premiers conjugués distincts $\mathfrak{p} \neq \bar{\mathfrak{p}}$ de norme $N(\mathfrak{p}) = N(\bar{\mathfrak{p}}) = p$.

---

## 2. Théorème 1 — Champ vectoriel de corrélation exact du modèle criblé fini $S_{K,Q}$

### Énoncé
Pour un seuil de crible $Q \ge 2$, soit $\mathcal{P}_Q$ l'ensemble des idéaux premiers $\mathfrak{p}$ de $O_K$ tels que $N(\mathfrak{p}) \le Q$, et posons :
$$M_Q = \prod_{\mathfrak{p} \in \mathcal{P}_Q} \mathfrak{p}, \qquad S_{K,Q} = \left\{ \alpha \in O_K : \forall \mathfrak{p} \in \mathcal{P}_Q,\; \mathfrak{p} \nmid \alpha \right\}.$$

1. L'ensemble $S_{K,Q}$ est périodique modulo le sous-réseau $M_Q \subset O_K$, de densité naturelle exacte :
   $$\rho_{K,Q} = \frac{|S_{K,Q} \bmod M_Q|}{N(M_Q)} = \prod_{\mathfrak{p} \in \mathcal{P}_Q} \left(1 - \frac{1}{N(\mathfrak{p})}\right).$$
2. Pour tout vecteur de translation $\delta \in O_K \setminus \{0\}$, la fonction de corrélation vectorielle de paires (densité des paires $(\alpha, \alpha + \delta) \in S_{K,Q}^2$ normalisée par $\rho_{K,Q}^2$) vaut **exactement** :
   $$g_{K,Q}(\delta) := \frac{\mathrm{dens}\big(\{\alpha \in O_K : \alpha \in S_{K,Q} \text{ et } \alpha + \delta \in S_{K,Q}\}\big)}{\rho_{K,Q}^2} = \mathfrak{S}_{K,Q}(\delta) := \prod_{\mathfrak{p} \in \mathcal{P}_Q} f_{\mathfrak{p}}(\delta),$$
   où le facteur local en $\mathfrak{p}$ est donné par :
   $$f_{\mathfrak{p}}(\delta) = \begin{cases} \dfrac{N(\mathfrak{p})}{N(\mathfrak{p}) - 1} & \text{si } \mathfrak{p} \mid \delta, \\[10pt] \dfrac{N(\mathfrak{p})\big(N(\mathfrak{p}) - 2\big)}{\big(N(\mathfrak{p}) - 1\big)^2} & \text{si } \mathfrak{p} \nmid \delta. \end{cases}$$
3. Lorsque $Q \to \infty$, le produit infini $\mathfrak{S}_K(\delta) := \lim_{Q \to \infty} \mathfrak{S}_{K,Q}(\delta)$ **converge absolument** vers une limite finie $\mathfrak{S}_K(\delta) \ge 0$, qui est **strictement positive si et seulement si tout idéal premier $\mathfrak{p}$ de norme $N(\mathfrak{p}) = 2$ divise $\delta$**.

### Démonstration
Les idéaux premiers $\mathfrak{p} \in \mathcal{P}_Q$ sont deux à deux étrangers (maximaux et distincts dans l'anneau principal $O_K$). Par le théorème des restes chinois, la projection canonique induit un isomorphisme d'anneaux :
$$O_K / M_Q \;\xrightarrow{\;\sim\;}\; \prod_{\mathfrak{p} \in \mathcal{P}_Q} O_K / \mathfrak{p}.$$
En particulier $N(M_Q) = \prod_{\mathfrak{p} \in \mathcal{P}_Q} N(\mathfrak{p})$. Un élément $\alpha \in O_K$ appartient à $S_{K,Q}$ si et seulement si sa classe $\alpha \bmod \mathfrak{p}$ est non nulle dans chaque corps fini $O_K / \mathfrak{p}$, ce qui laisse $N(\mathfrak{p}) - 1$ choix indépendants par facteur et prouve l'expression de $\rho_{K,Q}$.

Pour $\delta \in O_K \setminus \{0\}$ fixé, la condition simultanée $\alpha \in S_{K,Q}$ et $\alpha + \delta \in S_{K,Q}$ équivaut, dans chaque facteur $O_K / \mathfrak{p}$, à :
$$\alpha \not\equiv 0 \pmod{\mathfrak{p}} \qquad \text{et} \qquad \alpha \not\equiv -\delta \pmod{\mathfrak{p}}.$$
Deux cas disjoints se présentent :
- Si $\mathfrak{p} \mid \delta$, alors $-\delta \equiv 0 \pmod{\mathfrak{p}}$ : les deux classes interdites coïncident, laissant exactement $N(\mathfrak{p}) - 1$ classes valides. Le rapport local normalisé vaut :
  $$\frac{(N(\mathfrak{p}) - 1) / N(\mathfrak{p})}{\big((N(\mathfrak{p}) - 1) / N(\mathfrak{p})\big)^2} = \frac{N(\mathfrak{p})}{N(\mathfrak{p}) - 1}.$$
- Si $\mathfrak{p} \nmid \delta$, alors $0$ et $-\delta$ sont deux classes distinctes dans $O_K / \mathfrak{p}$, laissant exactement $N(\mathfrak{p}) - 2$ classes valides. Le rapport local normalisé vaut :
  $$\frac{(N(\mathfrak{p}) - 2) / N(\mathfrak{p})}{\big((N(\mathfrak{p}) - 1) / N(\mathfrak{p})\big)^2} = \frac{N(\mathfrak{p})(N(\mathfrak{p}) - 2)}{(N(\mathfrak{p}) - 1)^2}.$$

Par l'isomorphisme chinois, la densité de paires sur une maille fondamentale $O_K / M_Q$ (et donc la densité naturelle dans tout disque $B(0, R)$ lorsque $R \to \infty$) est exactement le produit des facteurs locaux, établissant $g_{K,Q}(\delta) = \mathfrak{S}_{K,Q}(\delta)$.

Enfin, $\delta$ n'a qu'un nombre fini d'idéaux premiers diviseurs. Pour tout $\mathfrak{p}$ suffisamment grand ($\mathfrak{p} \nmid \delta$ et $N(\mathfrak{p}) \ge 3$), on a :
$$f_{\mathfrak{p}}(\delta) = 1 - \frac{1}{(N(\mathfrak{p}) - 1)^2} \in (0, 1).$$
Comme au-dessus de chaque premier rationnel $p$ il existe au plus deux idéaux premiers de norme $\ge p$, la série $\sum_{\mathfrak{p}} (N(\mathfrak{p}) - 1)^{-2} \le 2 \sum_{p \ge 3} (p - 1)^{-2}$ converge. Le produit infini $\mathfrak{S}_K(\delta)$ converge donc absolument, et ne s'annule que si un facteur $f_{\mathfrak{p}}(\delta)$ vaut $0$, c'est-à-dire si et seulement s'il existe $\mathfrak{p}$ de norme $N(\mathfrak{p}) = 2$ tel que $\mathfrak{p} \nmid \delta$. $\square$

---

## 3. Théorème 2 — Formule fermée exacte de l'anisotropie directionnelle sur un cercle fixe

Pour tout entier $N \ge 1$ représenté par la norme dans $O_K$, notons le cercle discret de rayon euclidien $\sqrt{N}$ :
$$C_K(N) = \{\delta \in O_K : N(\delta) = N\} \neq \emptyset.$$
On dit que le rayon $\sqrt{N}$ est **admissible** s'il existe au moins un $\delta \in C_K(N)$ tel que $\mathfrak{S}_K(\delta) > 0$. On définit l'**anisotropie directionnelle maximale** sur le cercle $C_K(N)$ par :
$$A_K(N) := \frac{\max_{\delta \in C_K(N)} \mathfrak{S}_K(\delta)}{\min_{\delta \in C_K(N)} \mathfrak{S}_K(\delta)} \in [1, +\infty].$$

### Énoncé
1. **Cas non singulier ($D_K \not\equiv 1 \pmod 8$, soit $2$ ramifié ou inerte — incluant $\mathbb{Z}[i]$, $\mathbb{Z}[\omega]$ et 8 des 9 anneaux de Heegner)** :
   Pour tout $N$ admissible représenté dans $O_K$, tous les vecteurs de $C_K(N)$ vérifient $\mathfrak{S}_K(\delta) > 0$, et l'anisotropie maximale est donnée par la **formule fermée exacte** :
   $$A_K(N) = \prod_{\substack{\chi_K(p) = +1 \\ p^2 \mid N}} \frac{p - 1}{p - 2}.$$
   En particulier :
   - **Critère d'isotropie** : $\mathfrak{S}_K(\delta)$ est constante sur tout le cercle $C_K(N)$ ($A_K(N) = 1$) **si et seulement si** aucun nombre premier décomposé $p$ ne vérifie $p^2 \mid N$.
   - **Cardinal du spectre directionnel** : si $s_2(N) = \#\{p : \chi_K(p) = +1 \text{ et } p^2 \mid N\}$, alors l'application $\delta \mapsto \mathfrak{S}_K(\delta)$ sur $C_K(N)$ prend au plus $2^{s_2(N)}$ valeurs distinctes (exactement $2^{s_2(N)}$ dès que les produits $\prod_{p \in T} \frac{p-1}{p-2}$ sont distincts pour $T \subseteq \{p : \chi_K(p)=1,\, p^2 \mid N\}$).
2. **Cas singulier ($D_K \equiv 1 \pmod 8$, soit $2$ décomposé — le 9e anneau de Heegner $K = \mathbb{Q}(\sqrt{-7})$)** :
   Un rayon $\sqrt{N}$ est admissible si et seulement si $4 \mid N$ (et $N$ représentable). Sur **tout** cercle admissible $C_K(N)$, des directions totalement interdites ($\mathfrak{S}_K(\delta) = 0$) coexistent avec des directions autorisées ($\mathfrak{S}_K(\delta) > 0$), de sorte que **$A_K(N) = +\infty$**. En restreignant le minimum aux seules directions autorisées, le ratio fini $A_K^+(N)$ redonne exactement le produit ci-dessus sur les premiers impairs décomposés $p \ge 3$ tels que $p^2 \mid N$.

### Démonstration
Décomposons $N = \prod_q q^{v_q(N)}$ dans $\mathbb{N}$. L'anneau $O_K$ étant principal (donc factoriel), tout élément $\delta \in C_K(N)$ admet une unique factorisation en idéaux premiers $(\delta) = \prod_q \mathfrak{a}_q$ avec $N(\mathfrak{a}_q) = q^{v_q(N)}$. Analysons la contribution locale $F_q(\delta) := \prod_{\mathfrak{q} \mid (q)} f_{\mathfrak{q}}(\delta)$ pour chaque premier rationnel $q$ :

- **Si $q \nmid N$** : aucun idéal premier au-dessus de $q$ ne divise $\delta$, donc $F_q(\delta)$ est indépendant de $\delta \in C_K(N)$.
- **Si $q$ est inerte ($\chi_K(q) = -1$)** : $(q)$ est l'unique idéal premier au-dessus de $q$ ; $v_q(N)$ est pair et $\mathfrak{a}_q = (q)^{v_q(N)/2}$. La divisibilité par $(q)$ ne dépend donc que de $N$, pas de $\delta$.
- **Si $q$ est ramifié ($\chi_K(q) = 0$)** : $(q) = \mathfrak{q}^2$ avec un unique idéal premier $\mathfrak{q}$ ; on a $\mathfrak{a}_q = \mathfrak{q}^{v_q(N)}$, donc $\mathfrak{q} \mid \delta$ dès que $v_q(N) \ge 1$, indépendamment du choix de $\delta \in C_K(N)$.
- **Si $q$ est décomposé ($\chi_K(q) = +1$)** : $(q) = \mathfrak{q}\bar{\mathfrak{q}}$ avec $\mathfrak{q} \neq \bar{\mathfrak{q}}$ de norme $q$. Alors $\mathfrak{a}_q = \mathfrak{q}^{a_q} \bar{\mathfrak{q}}^{b_q}$ avec $a_q, b_q \ge 0$ et $a_q + b_q = v_q(N)$ :
  - Si $v_q(N) = 1$, exactement l'un des deux idéaux $\mathfrak{q}, \bar{\mathfrak{q}}$ divise $\delta$ et l'autre pas, donc :
    $$F_q(\delta) = \frac{q}{q - 1} \cdot \frac{q(q - 2)}{(q - 1)^2}$$
    est identique pour tous les $\delta \in C_K(N)$.
  - Si $v_q(N) \ge 2$, deux configurations distinctes existent :
    - **Configuration équilibrée** ($a_q \ge 1$ et $b_q \ge 1$) : les deux idéaux divisent $\delta$, d'où $F_q^{\max} = \left(\frac{q}{q - 1}\right)^2$.
    - **Configuration concentrée** ($a_q = v_q(N),\, b_q = 0$ ou l'inverse) : un seul des deux idéaux divise $\delta$, d'où $F_q^{\min} = \frac{q}{q - 1} \cdot \frac{q(q - 2)}{(q - 1)^2}$.

Comme $O_K$ est principal, **toute combinaison** de choix $(a_q, b_q)$ avec $a_q + b_q = v_q(N)$ définit un idéal $\prod_q \mathfrak{q}^{a_q}\bar{\mathfrak{q}}^{b_q} = (\delta)$ engendré par un élément $\delta \in C_K(N)$ (unique à multiplication par une unité près). Les facteurs locaux sont donc optimisables **indépendamment** pour chaque $q$ décomposé divisant $N$.

- Dans le **cas 1** ($D_K \not\equiv 1 \pmod 8$), tout premier décomposé vérifie $q \ge 3$, donc $F_q^{\min} > 0$, et l'éventuel unique idéal de norme $2$ (si $2$ est ramifié) divise $\delta \iff 2 \mid N$. Ainsi $\mathfrak{S}_K(\delta) > 0$ pour tout $\delta \in C_K(N)$ dès que $N$ est admissible, et :
  $$A_K(N) = \prod_{\substack{\chi_K(p) = +1 \\ p^2 \mid N}} \frac{F_p^{\max}}{F_p^{\min}} = \prod_{\substack{\chi_K(p) = +1 \\ p^2 \mid N}} \frac{p - 1}{p - 2}.$$
  De plus, la conjugaison complexe et les unités préservant le multi-ensemble $\{a_q, b_q\}$, le maximum et le minimum appartiennent nécessairement à des orbites de symétrie distinctes dès que $s_2(N) \ge 1$.
- Dans le **cas 2** ($D_K \equiv 1 \pmod 8$), $(2) = \mathfrak{p}_2 \bar{\mathfrak{p}}_2$ avec $N(\mathfrak{p}_2) = N(\bar{\mathfrak{p}}_2) = 2$. Par le Théorème 1, $\mathfrak{S}_K(\delta) > 0 \iff \mathfrak{p}_2 \mid \delta \text{ et } \bar{\mathfrak{p}}_2 \mid \delta \iff a_2 \ge 1 \text{ et } b_2 \ge 1$, ce qui exige $v_2(N) \ge 2$ (soit $4 \mid N$). Dès que $4 \mid N$, le choix $(a_2, b_2) = (v_2(N), 0)$ produit un $\delta \in C_K(N)$ tel que $F_2(\delta) = 0$, tandis que $(a_2, b_2) = (v_2(N)-1, 1)$ donne $F_2(\delta) = 4 > 0$, d'où $A_K(N) = +\infty$. $\square$

### Validation numérique (extraits)
- **Gauss $\mathbb{Z}[i]$** ($R = 700$, 163 016 premiers) : $A(50) = 4/3 = 1{,}3333$ (mesuré `1.3340`), $A(100) = 4/3$ (mesuré `1.3343`), $A(130) = 1$ (mesuré `1.0014`).
- **Eisenstein $\mathbb{Z}[\omega]$** ($R = 550$, 157 206 premiers) : $A(49) = 6/5 = 1{,}2000$ (mesuré `1.2049`), $A(91) = 1$ (mesuré `0.9960`), $A(147) = 6/5$ (mesuré `1.2080`), $A(169) = 12/11 = 1{,}0909$ (mesuré `1.0933`), $A(196) = 6/5$ (mesuré `1.1984`).
- **Heegner $d = 7$** ($N \le 14\,400$, 3 338 premiers, cercle $N = 4$) : direction $\delta_1 = 2$ = `1 230` paires ; direction $\delta_2 = \pi_2^2 = -2 + \omega$ = `2` paires seulement (issues uniquement des éléments de norme $2$).

---

## 4. Théorème 3 — Comportement asymptotique maximal et densité des cercles isotropes

Plaçons-nous dans le cas non singulier $D_K \not\equiv 1 \pmod 8$ (en particulier $\mathbb{Z}[i]$ et $\mathbb{Z}[\omega]$).

### Théorème 3A — Ordre maximal exact de l'anisotropie
$$\limsup_{\substack{N \to \infty \\ N \text{ admissible}}} \frac{A_K(N)}{\sqrt{\ln\ln N}} = C_K,$$
où la constante analytique explicite $C_K$ vaut :
$$C_K = \left[ e^\gamma\, L(1, \chi_K) \prod_{\chi_K(p) = 0}\!\left(1 - \frac{1}{p}\right) \prod_{\chi_K(p) = -1}\!\left(1 - \frac{1}{p^2}\right) \right]^{1/2} \cdot \prod_{\chi_K(p) = +1}\!\left(1 + \frac{1}{p(p - 2)}\right),$$
avec $\gamma \approx 0{,}577216$ la constante d'Euler-Mascheroni. Numériquement :
- Pour $\mathbb{Z}[i]$ ($L(1, \chi_{-4}) = \frac{\pi}{4}$) : $C_{\mathbb{Z}[i]} \approx \mathbf{0{,}838310}$.
- Pour $\mathbb{Z}[\omega]$ ($L(1, \chi_{-3}) = \frac{\pi}{3\sqrt{3}}$) : $C_{\mathbb{Z}[\omega]} \approx \mathbf{0{,}743470}$.

#### Démonstration
Notons $q_1 < q_2 < \dots$ la suite croissante des nombres premiers décomposés dans $O_K$ ($\chi_K(q_j) = +1$, tous $\ge 3$), et $c_K = 2$ si $2$ est ramifié dans $O_K$, $c_K = 1$ si $2$ est inerte.

1. **Optimalité des carrés de primorielles décomposées** :
   Soit $N$ admissible quelconque, et soient $p_1 < \dots < p_m$ les premiers décomposés tels que $p_j^2 \mid N$. Comme $p_j \ge q_j$ et que la fonction $x \mapsto \frac{x-1}{x-2}$ est strictement décroissante sur $]2, +\infty[$, on a simultanément :
   $$N \ge \prod_{j=1}^m p_j^2 \ge \prod_{j=1}^m q_j^2 = \frac{N_m}{c_K}, \qquad A_K(N) = \prod_{j=1}^m \frac{p_j - 1}{p_j - 2} \le \prod_{j=1}^m \frac{q_j - 1}{q_j - 2} = A_K(N_m),$$
   où $N_m := c_K \prod_{j=1}^m q_j^2$ est admissible. L'ordre maximal de $A_K(N) / \sqrt{\ln\ln N}$ est donc atteint exactement le long de la suite $(N_m)_{m \ge 1}$.

2. **Asymptotique de $\ln N_m$** :
   Posons $y = q_m$. Par le théorème des nombres premiers dans les progressions arithmétiques (ou le théorème de densité de Chebotarev pour l'extension quadratique $K/\mathbb{Q}$), la fonction de Tchebychev restreinte aux premiers décomposés vérifie :
   $$\sum_{\substack{p \le y \\ \chi_K(p) = +1}} \ln p \sim \frac{y}{2}.$$
   D'où :
   $$\ln N_m = \ln c_K + 2 \sum_{\substack{p \le y \\ \chi_K(p) = +1}} \ln p \sim y \quad \Longrightarrow \quad \ln\ln N_m = \ln y + o(1).$$

3. **Évaluation exacte du produit $\prod_{p \le y,\, \chi_K(p)=1} \frac{p-1}{p-2}$** :
   Considérons simultanément le troisième théorème de Mertens et le produit d'Euler convergent de $L(1, \chi_K) > 0$ :
   $$\prod_{p \le y} \left(1 - \frac{1}{p}\right)^{-1} \sim e^\gamma \ln y, \qquad \prod_{p \le y} \left(1 - \frac{\chi_K(p)}{p}\right)^{-1} \longrightarrow L(1, \chi_K).$$
   En multipliant ces deux produits, chaque premier $p \le y$ contribue par $(1 - p^{-1})^{-2}$ si $\chi_K(p) = +1$, par $(1 - p^{-2})^{-1}$ si $\chi_K(p) = -1$, et par $(1 - p^{-1})^{-1}$ si $\chi_K(p) = 0$. On en déduit :
   $$\prod_{\substack{p \le y \\ \chi_K(p) = +1}} \left(1 - \frac{1}{p}\right)^{-2} \sim e^\gamma\, L(1, \chi_K) \prod_{\chi_K(p) = 0}\!\left(1 - \frac{1}{p}\right) \prod_{\chi_K(p) = -1}\!\left(1 - \frac{1}{p^2}\right) \cdot \ln y.$$
   En prenant la racine carrée puis en utilisant l'identité $\frac{p-1}{p-2} = \frac{p}{p-1}\left(1 + \frac{1}{p(p-2)}\right)$, dont le produit correcteur $\prod_{\chi_K(p)=+1}\left(1 + \frac{1}{p(p-2)}\right)$ converge absolument, on obtient :
   $$A_K(N_m) \sim C_K \sqrt{\ln y} \sim C_K \sqrt{\ln\ln N_m}.$$
   Joint à la majoration du point 1, cela établit $\limsup_{N \to \infty} A_K(N)/\sqrt{\ln\ln N} = C_K$. $\square$

---

### Théorème 3B — Proportion asymptotique exacte des cercles isotropes
Soit $\mathcal{A}_K(X)$ le nombre d'entiers admissibles $N \le X$ représentables dans $O_K$, et $\mathcal{I}_K(X)$ le nombre de ceux qui sont strictement isotropes ($A_K(N) = 1$). Alors :
$$\frac{\mathcal{I}_K(X)}{\mathcal{A}_K(X)} = \delta_{\mathrm{iso}}(K) - \frac{\delta_{\mathrm{iso}}(K)}{\ln X}\sum_{\chi_K(p) = +1} \frac{\ln p}{p^2 - 1} + O\!\left(\frac{1}{(\ln X)^2}\right),$$
où la densité asymptotique limite vaut :
$$\delta_{\mathrm{iso}}(K) = \prod_{\chi_K(p) = +1} \left(1 - \frac{1}{p^2}\right).$$
Numériquement :
- **Gauss $\mathbb{Z}[i]$** : $\delta_{\mathrm{iso}}(\mathbb{Z}[i]) \approx \mathbf{94{,}68\,\%}$ de cercles isotropes (et **$5{,}32\,\%$** strictement anisotropes).
- **Eisenstein $\mathbb{Z}[\omega]$** : $\delta_{\mathrm{iso}}(\mathbb{Z}[\omega]) \approx \mathbf{96{,}71\,\%}$ de cercles isotropes (et **$3{,}29\,\%$** strictement anisotropes).

#### Idée de la preuve (méthode de Selberg-Delange)
Notons $a_{\mathrm{adm}}(n)$ et $a_{\mathrm{iso}}(n)$ les fonctions indicatrices (multiplicatives à facteur constant près en $2$ si $2$ est ramifié) des entiers admissibles et des entiers admissibles isotropes. Leurs séries de Dirichlet s'écrivent pour $\operatorname{Re}(s) > 1$ :
$$F_{\mathrm{adm}}(s) = E_0(s) \prod_{\chi_K(q) = -1} (1 - q^{-2s})^{-1} \prod_{\chi_K(p) = +1} (1 - p^{-s})^{-1},$$
$$F_{\mathrm{iso}}(s) = E_0(s) \prod_{\chi_K(q) = -1} (1 - q^{-2s})^{-1} \prod_{\chi_K(p) = +1} (1 + p^{-s}) = G_K(s)\, F_{\mathrm{adm}}(s),$$
où $G_K(s) = \prod_{\chi_K(p) = +1} (1 - p^{-2s})$ est holomorphe et bornée dans tout demi-plan $\operatorname{Re}(s) > \frac{1}{2}$.

Or $F_{\mathrm{adm}}(s)^2 = \zeta(s)\, L(s, \chi_K)\, H(s)$ où $H(s)$ est holomorphe et non nulle en $s = 1$, de sorte que $F_{\mathrm{adm}}(s)$ possède en $s = 1$ une singularité algébrique de type $(s - 1)^{-1/2}$ (théorème de Landau). En appliquant la méthode de Selberg-Delange au développement de Taylor $G_K(s) = G_K(1) + G_K'(1)(s - 1) + O((s - 1)^2)$ au voisinage de $s = 1$, le terme principal donne $\mathcal{I}_K(X) / \mathcal{A}_K(X) \to G_K(1) = \delta_{\mathrm{iso}}(K)$, tandis que le terme linéaire $G_K'(1)(s-1)$ décale l'exposant de $-\frac{1}{2}$ à $+\frac{1}{2}$, produisant le rapport de facteurs Gamma $\frac{\Gamma(1/2)}{\Gamma(-1/2)} = -\frac{1}{2}$ et donc le second terme explicite :
$$-\frac{G_K'(1)}{2 \ln X} = -\frac{G_K(1)}{\ln X} \sum_{\chi_K(p) = +1} \frac{\ln p}{p^2 - 1}.$$
La convergence lente en $O(1/\ln X)$ explique parfaitement pourquoi, à $X = 4 \times 10^6$ dans $\mathbb{Z}[i]$, la proportion empirique (`93.53 %`) s'approche encore progressivement de la limite asymptotique (`94.68 %`). $\square$
