---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear transformation]], and equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their standard [[Chapter 1 - Inner Products and Norms|Euclidean inner products]] and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|induced Euclidean norms]] $\|\cdot\|_2$, so that $d(x_1, x_2) = \|x_1 - x_2\|_2$ on $\mathbb{R}^m$ and $d(y_1, y_2) = \|y_1 - y_2\|_2$ on $\mathbb{R}^n$. Recall that the [[Proof of Norm Axioms and Metric Structure of the Operator Norm|operator norm]] $\|L\|_{\mathrm{op}} := \max\{\|L(u)\|_2 : u \in \mathbb{R}^m,\; \|u\|_2 \le 1\}$ exists and satisfies $\|L\|_{\mathrm{op}} \ge 0$.

---
# Part 1
Fix any [[Chapter 2 - Orthonormal Bases|orthonormal basis]] $\{e_1, \dots, e_m\}$ of $\mathbb{R}^m$ (for instance, the standard basis of $\mathbb{R}^m$), and define
$$
\begin{gather}
M_1 := \sum_{i=1}^m \|L(e_i)\|_2, \qquad M_{\mathrm{HS}} := \left(\sum_{i=1}^m \|L(e_i)\|_2^2\right)^{1/2}. \tag{1}
\end{gather}
$$
Applying the [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m|equivalence inequality between the Euclidean and taxicab norms on $\mathbb{R}^m$]] to the vector $v := \bigl(\|L(e_1)\|_2, \dots, \|L(e_m)\|_2\bigr) \in \mathbb{R}^m$—whose entries are nonnegative, giving $\|v\|_2 = M_{\mathrm{HS}}$ and $\|v\|_1 = M_1$—yields:
$$
\begin{gather}
M_{\mathrm{HS}} \le M_1. \tag{2}
\end{gather}
$$

Now let $h \in \mathbb{R}^m$ be arbitrary. By [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion and Parseval's identity]] applied to the orthonormal basis $\{e_1, \dots, e_m\}$ of $\mathbb{R}^m$, $h$ admits the expansion $h = \sum_{i=1}^m h^i e_i$ with $h^i := \langle h, e_i \rangle \in \mathbb{R}$ and $\|h\|_2^2 = \sum_{i=1}^m (h^i)^2$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity of $L$]], the [[Proof of the Generalized Triangle Inequality for Finite Sums in Normed Spaces|generalized triangle inequality]] in $(\mathbb{R}^n, \|\cdot\|_2)$, and the [[Proof of the Cauchy-Schwarz Inequality|Cauchy–Schwarz inequality]] in $\mathbb{R}^m$ to $(|h^1|, \dots, |h^m|)$ and $(\|L(e_1)\|_2, \dots, \|L(e_m)\|_2)$ together with step 1 produces:
$$
\begin{align}
\|L(h)\|_2 &= \left\| L\!\left( \sum_{i=1}^m h^i e_i \right) \right\|_2 = \left\| \sum_{i=1}^m h^i L(e_i) \right\|_2 \le \sum_{i=1}^m |h^i|\,\|L(e_i)\|_2 \nonumber \\[2mm]
&\le \left(\sum_{i=1}^m (h^i)^2\right)^{1/2} \left(\sum_{i=1}^m \|L(e_i)\|_2^2\right)^{1/2} = M_{\mathrm{HS}}\,\|h\|_2. \tag{3}
\end{align}
$$
(From Parseval's identity, $|h^i| \le \|h\|_2$ for each $i \in \{1, \dots, m\}$, so the intermediate sum in step 3 also furnishes the direct bound $\|L(h)\|_2 \le M_1\,\|h\|_2$.) Because $\dim \mathbb{R}^m = m \ge 1$, the [[Proof of Alternative Characterizations of the Operator Norm|alternative characterizations of the operator norm]] guarantee both that
$$
\begin{gather}
\|L(h)\|_2 \le \|L\|_{\mathrm{op}}\,\|h\|_2 \qquad \text{for every } h \in \mathbb{R}^m, \tag{4}
\end{gather}
$$
and that $\|L\|_{\mathrm{op}}$ is the smallest real constant $c$ satisfying $\|L(h)\|_2 \le c\,\|h\|_2$ for all $h \in \mathbb{R}^m$. Because step 3 holds for every $h \in \mathbb{R}^m$, this minimality forces $\|L\|_{\mathrm{op}} \le M_{\mathrm{HS}}$. Combining $\|L\|_{\mathrm{op}} \le M_{\mathrm{HS}}$, step 2, and step 4 (multiplying by $\|h\|_2 \ge 0$) establishes:
$$
\begin{gather}
\|L(h)\|_2 \le \|L\|_{\mathrm{op}}\,\|h\|_2 \le M_{\mathrm{HS}}\,\|h\|_2 \le M_1\,\|h\|_2 \qquad \text{for every } h \in \mathbb{R}^m. \tag{5}
\end{gather}
$$

---
# Part 2
Because $m \ge 1$, every punctured ball $\mathring{B}(0; \delta) \subset \mathbb{R}^m$ ($\delta > 0$) contains $(\delta / 2)e_1$, so $0$ is a limit point of $\mathbb{R}^m$ and $\mathcal{B}_{\mathbb{R}^m}(0) = \{\mathring{B}(0; \delta) \mid \delta > 0\}$ is a [[Chapter 2 - Limits and Continuity of Functions of Several Variables|filter base]] in $\mathbb{R}^m$. Define the strictly positive constant $C := \max(\|L\|_{\mathrm{op}}, 1) > 0$, and select $B_0 := \mathring{B}(0; 1) \in \mathcal{B}_{\mathbb{R}^m}(0)$. By step 5, for every $h \in B_0$:
$$
\begin{gather}
\|L(h)\|_2 \le \|L\|_{\mathrm{op}}\,\|h\|_2 \le C\,\|h\|_2. \tag{6}
\end{gather}
$$
Step 6 satisfies the definition of big-$O$ over $\mathcal{B}_{\mathbb{R}^m}(0)$, proving that $L(h) = O(h)$ as $h \to 0$ in $\mathbb{R}^m$.

---
# Part 3
Let $x_1, x_2 \in \mathbb{R}^m$ be arbitrary. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity of $L$]], $L(x_1) - L(x_2) = L(x_1 - x_2)$. Applying step 4 to $h := x_1 - x_2$ yields:
$$
\begin{gather}
d\bigl(L(x_1), L(x_2)\bigr) = \|L(x_1) - L(x_2)\|_2 = \|L(x_1 - x_2)\|_2 \le \|L\|_{\mathrm{op}}\,\|x_1 - x_2\|_2 = \|L\|_{\mathrm{op}}\,d(x_1, x_2). \tag{7}
\end{gather}
$$

To establish [[Chapter 2 - Limits and Continuity of Functions of Several Variables|uniform continuity]] of $L$ on $\mathbb{R}^m$, let $\varepsilon > 0$ be arbitrary, and examine two exhaustive cases for $\|L\|_{\mathrm{op}} \ge 0$:

- **Case 1 ($\|L\|_{\mathrm{op}} = 0$):** Step 7 forces $d\bigl(L(x_1), L(x_2)\bigr) = 0 < \varepsilon$ for all $x_1, x_2 \in \mathbb{R}^m$, so choosing $\delta := 1 > 0$ satisfies the uniform continuity implication.
- **Case 2 ($\|L\|_{\mathrm{op}} > 0$):** Define $\delta := \frac{\varepsilon}{\|L\|_{\mathrm{op}}} > 0$. For all $x_1, x_2 \in \mathbb{R}^m$ satisfying $d(x_1, x_2) < \delta$, step 7 gives:
  $$
  \begin{gather}
  d\bigl(L(x_1), L(x_2)\bigr) \le \|L\|_{\mathrm{op}}\,d(x_1, x_2) < \|L\|_{\mathrm{op}} \cdot \frac{\varepsilon}{\|L\|_{\mathrm{op}}} = \varepsilon. \tag{8}
  \end{gather}
  $$
  (Equivalently, $\delta := \frac{\varepsilon}{\|L\|_{\mathrm{op}} + 1} > 0$ covers both cases uniformly without division by zero.)

Thus $L$ is uniformly continuous on $\mathbb{R}^m$. For any point $x_0 \in \mathbb{R}^m$, specializing the uniform continuity condition to $x_2 := x_0$ shows that for every $\varepsilon > 0$ there exists $\delta > 0$ such that $d(x_1, x_0) < \delta \implies d\bigl(L(x_1), L(x_0)\bigr) < \varepsilon$ for all $x_1 \in \mathbb{R}^m$; hence $L$ is [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous]] at every $x_0 \in \mathbb{R}^m$.
$$\textbf{Q.E.D.}$$