---
dg-publish: true
---
Let $(\mathbb{R}, +, \cdot, \le)$ and $(\mathbb{R}', +', \cdot', \le')$ be two complete linearly ordered fields with respective additive identities $0, 0'$ and multiplicative identities $1, 1'$.

---
# Construction of the Canonical Rational Isomorphism
Let $\mathbb{N} \subset \mathbb{R}$ and $\mathbb{N}' \subset \mathbb{R}'$ denote the minimal inductive subsets containing $1$ and $1'$, respectively. Define the mapping $f_{\mathbb{Z}}: \mathbb{Z} \to \mathbb{Z}'$ by setting $f_{\mathbb{Z}}(0) := 0'$, and for any $n \in \mathbb{N}$:
$$
f_{\mathbb{Z}}(n) := \sum_{k=1}^n 1' =: n' \quad \wedge \quad f_{\mathbb{Z}}(-n) := -n' \tag{1}
$$
Because $\mathbb{R}'$ is an ordered field, $1' >' 0'$ implies $n' >' 0'$ for all $n \in \mathbb{N}$ (so $\operatorname{char}(\mathbb{R}') = 0$ and $f_{\mathbb{Z}}$ is injective). By induction, $f_{\mathbb{Z}}$ is a strictly order-preserving ring isomorphism from $\mathbb{Z}$ onto $\mathbb{Z}'$. Extending this mapping to the rational subfield $\mathbb{Q} \subset \mathbb{R}$ by setting:
$$
f_{\mathbb{Q}}\left(\frac{m}{n}\right) := f_{\mathbb{Z}}(m) \cdot' (f_{\mathbb{Z}}(n))^{-1} = \frac{m'}{n'} \quad (m \in \mathbb{Z}, \, n \in \mathbb{N}) \tag{2}
$$
is well-defined: if $m_1 / n_1 = m_2 / n_2$, then $m_1 n_2 = m_2 n_1$, so $m_1' n_2' = m_2' n_1'$ and $m_1' / n_1' = m_2' / n_2'$. This yields a bijective, strictly order-preserving field isomorphism $f_{\mathbb{Q}}: \mathbb{Q} \to \mathbb{Q}'$.

---
# Extension to the Real Continuum
For any real scalar $x \in \mathbb{R}$, define the set of rational lower bounds:
$$
L_x := \{ r \in \mathbb{Q} \mid r \le x \} \tag{3}
$$
By the density of $\mathbb{Q}$ in $\mathbb{R}$, $L_x$ is non-empty, bounded above by any integer $M > x$, and satisfies $x = \sup L_x$. Consider the image of $L_x$ under $f_{\mathbb{Q}}$ within $\mathbb{R}'$:
$$
f_{\mathbb{Q}}(L_x) := \{ f_{\mathbb{Q}}(r) \in \mathbb{Q}' \mid r \in L_x \} \subset \mathbb{R}' \tag{4}
$$
Because $f_{\mathbb{Q}}$ is an order-preserving isomorphism on $\mathbb{Q}$, every element of $f_{\mathbb{Q}}(L_x)$ is bounded above in $\mathbb{R}'$ by $f_{\mathbb{Q}}(M) = M'$. By the Least Upper Bound Axiom in $\mathbb{R}'$, the supremum of this image set exists. Define the mapping $f: \mathbb{R} \to \mathbb{R}'$ by:
$$
f(x) := \sup' f_{\mathbb{Q}}(L_x) \tag{5}
$$
For any $q \in \mathbb{Q}$, the rational set $L_q$ achieves its maximum at $q$, which ensures $f(q) = f_{\mathbb{Q}}(q)$. Thus, $f$ extends $f_{\mathbb{Q}}$.

---
# Monotonicity and Bijectivity
Let $x, y \in \mathbb{R}$ with $x < y$. By the density of $\mathbb{Q}$ in $\mathbb{R}$, there exist rational scalars $r_1, r_2 \in \mathbb{Q}$ such that $x < r_1 < r_2 < y$. For every $r \in L_x$, the relation $r \le x < r_1$ requires $f_{\mathbb{Q}}(r) \le' f_{\mathbb{Q}}(r_1)$. Concurrently, $r_2 \in L_y$, which establishes that: 
$$
f(x) = \sup' f_{\mathbb{Q}}(L_x) \le' f_{\mathbb{Q}}(r_1) <' f_{\mathbb{Q}}(r_2) \le' \sup' f_{\mathbb{Q}}(L_y) = f(y) \tag{6}
$$
Thus, $x < y \implies f(x) <' f(y)$, which proves that $f$ is strictly increasing and injective.

To establish surjectivity, let $y' \in \mathbb{R}'$ be an arbitrary element. Define the set $S := \{ r \in \mathbb{Q} \mid f_{\mathbb{Q}}(r) \le' y' \}$. By completeness of $\mathbb{R}'$, $\mathbb{R}'$ is Archimedean, so there exist integers $M_1, M_2 \in \mathbb{Z}$ with $M_1' \le' y' <' M_2'$, ensuring $S$ is non-empty ($M_1 \in S$) and bounded above in $\mathbb{R}$ by $M_2$. Set $x := \sup S \in \mathbb{R}$. If $f(x) <' y'$, density of $\mathbb{Q}'$ in $\mathbb{R}'$ gives $q' \in \mathbb{Q}'$ with $f(x) <' q' <' y'$; its preimage $q := f_{\mathbb{Q}}^{-1}(q') \in S$ satisfies $q \le x$, whence $q' = f_{\mathbb{Q}}(q) \le' \sup' f_{\mathbb{Q}}(L_x) = f(x)$, a contradiction. If $y' <' f(x) = \sup' f_{\mathbb{Q}}(L_x)$, density of $\mathbb{Q}'$ in $\mathbb{R}'$ yields $q' \in \mathbb{Q}'$ with $y' <' q' <' f(x)$; setting $q := f_{\mathbb{Q}}^{-1}(q') \in \mathbb{Q}$, every $s \in S$ satisfies $f_{\mathbb{Q}}(s) \le' y' <' q' = f_{\mathbb{Q}}(q)$, so $s < q$ and thus $x = \sup S \le q$. However, $x \le q$ implies $L_x \subseteq L_q$, whence $f(x) = \sup' f_{\mathbb{Q}}(L_x) \le' f_{\mathbb{Q}}(q) = q'$, contradicting $q' <' f(x)$. Therefore $f(x) = y'$, confirming that $f$ is surjective.

---
# Preservation of Arithmetic Operations
For any $x, y \in \mathbb{R}$, every $a \in L_x$ and $b \in L_y$ satisfies $a + b \le x + y$, so $L_x + L_y \subseteq L_{x+y}$ and $f_{\mathbb{Q}}(L_x) +' f_{\mathbb{Q}}(L_y) = f_{\mathbb{Q}}(L_x + L_y) \subseteq f_{\mathbb{Q}}(L_{x+y})$, yielding $f(x) +' f(y) = \sup'(f_{\mathbb{Q}}(L_x) +' f_{\mathbb{Q}}(L_y)) \le' f(x+y)$. Conversely, for any $u' <' f(x+y)$, density of $\mathbb{Q}'$ in $\mathbb{R}'$ yields $q' \in \mathbb{Q}'$ with $u' <' q' <' f(x+y)$; its preimage $q := f_{\mathbb{Q}}^{-1}(q')$ must satisfy $q < x + y$ (since $x + y \le q$ would imply $L_{x+y} \subseteq L_q$ and $f(x+y) \le' q'$). Setting $\delta := (x + y - q)/2 > 0$, density of $\mathbb{Q}$ in $\mathbb{R}$ gives $a \in L_x$ and $b \in L_y$ with $x - \delta < a \le x$ and $y - \delta < b \le y$, so $q < a + b \in L_x + L_y$ and $u' <' q' <' f_{\mathbb{Q}}(a + b) \le' \sup'(f_{\mathbb{Q}}(L_x) +' f_{\mathbb{Q}}(L_y))$. Hence:
$$
f(x + y) = \sup' \big( f_{\mathbb{Q}}(L_x) +' f_{\mathbb{Q}}(L_y) \big) = \sup' f_{\mathbb{Q}}(L_x) +' \sup' f_{\mathbb{Q}}(L_y) = f(x) +' f(y) \tag{7}
$$
From (7), $f(0) = f(0 + 0) = f(0) +' f(0)$ gives $f(0) = 0'$, and $f(x) +' f(-x) = f(0) = 0'$ gives $f(-x) = -' f(x)$. For $x, y > 0$, define $L_x^+ := \{ r \in L_x \mid r > 0 \}$ and $L_y^+ := \{ r \in L_y \mid r > 0 \}$; both are non-empty by density of $\mathbb{Q}$, satisfy $\sup' f_{\mathbb{Q}}(L_x^+) = f(x)$ and $\sup' f_{\mathbb{Q}}(L_y^+) = f(y)$, and $L_x^+ \cdot L_y^+ \subseteq L_{xy}^+$ gives $f(x) \cdot' f(y) \le' f(xy)$. Conversely, for any $u' <' f(xy)$, density of $\mathbb{Q}'$ yields $q' \in \mathbb{Q}'$ with $u' <' q' <' f(xy)$ and $q := f_{\mathbb{Q}}^{-1}(q') < xy$. If $q \le 0$, any $a \in L_x^+$ and $b \in L_y^+$ satisfy $q < ab$; if $q > 0$, density of $\mathbb{Q}$ yields $a \in L_x^+$ with $q/y < a \le x$ (so $q/a < y$) and $b \in L_y^+$ with $q/a < b \le y$, giving $q < ab$. In either case, $u' <' q' <' f_{\mathbb{Q}}(ab) \le' f(x) \cdot' f(y)$, so $f(xy) = f(x) \cdot' f(y)$ for $x, y > 0$. The remaining sign cases ($x = 0$ or $y = 0$, and $x < 0$ or $y < 0$) follow immediately from $f(0) = 0'$ and $f(-x) = -' f(x)$.

### Uniqueness
Any order-preserving field isomorphism $g: \mathbb{R} \to \mathbb{R}'$ must map $0 \mapsto 0'$ and $1 \mapsto 1'$, whence $g(n) = n'$ for all $n \in \mathbb{N}$ by induction, $g(-n) = -' n'$, and $g(m/n) = g(m) \cdot' g(n)^{-1} = m'/n'$, forcing $g|_{\mathbb{Q}} = f_{\mathbb{Q}}$. Because $g$ is an order-preserving bijection, it preserves suprema ($c = \sup A \iff \forall a \in A, a \le c$ and $\forall u < c \ \exists a \in A, u < a$, which transports directly under $g$ and $g^{-1}$):
$$
g(x) = g(\sup L_x) = \sup' g(L_x) = \sup' f_{\mathbb{Q}}(L_x) = f(x) \tag{8}
$$
Therefore, the ordered field isomorphism between $\mathbb{R}$ and $\mathbb{R}'$ is unique.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
