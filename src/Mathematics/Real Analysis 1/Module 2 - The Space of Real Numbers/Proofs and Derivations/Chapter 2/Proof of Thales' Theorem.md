---
dg-publish: true
---
Let two distinct lines $\ell_1$ and $\ell_2$ in the Euclidean plane $\mathbb{R}^2$ intersect at a point $A$. Let $B \in \ell_1 \setminus \{A\}$ and $C \in \ell_2 \setminus \{A\}$ be points where a first line $m_1$ (not passing through $A$) intercepts $\ell_1$ and $\ell_2$, and let $D \in \ell_1 \setminus \{A\}$ and $E \in \ell_2 \setminus \{A\}$ be points where a second line $m_2$ parallel to $m_1$ (and not passing through $A$) intercepts $\ell_1$ and $\ell_2$.

---
# Coordinate Vector Parameterization
Define the direction vectors $\mathbf{u} := B - A \in \mathbb{R}^2 \setminus \{\mathbf{0}\}$ and $\mathbf{v} := C - A \in \mathbb{R}^2 \setminus \{\mathbf{0}\}$. Because $\ell_1$ and $\ell_2$ are distinct intersecting lines, the vectors $\mathbf{u}$ and $\mathbf{v}$ are linearly independent in $\mathbb{R}^2$.

Because $D \in \ell_1 \setminus \{A\}$ and $E \in \ell_2 \setminus \{A\}$, there exist unique non-zero scalars $t, s \in \mathbb{R} \setminus \{0\}$ such that:
$$
D = A + t\mathbf{u}, \qquad E = A + s\mathbf{v} \tag{1}
$$
The intercept segments along $m_1$ and $m_2$ are given by:
$$
C - B = \mathbf{v} - \mathbf{u}, \qquad E - D = s\mathbf{v} - t\mathbf{u} \tag{2}
$$

---
# Parallelism and Ratio Equivalence
Because $m_2$ is parallel to $m_1$, the vector $E - D$ is a non-zero scalar multiple of $C - B$; that is, there exists $\lambda \in \mathbb{R} \setminus \{0\}$ such that $E - D = \lambda (C - B)$. Substituting (2) yields:
$$
s\mathbf{v} - t\mathbf{u} = \lambda\mathbf{v} - \lambda\mathbf{u} \implies (s - \lambda)\mathbf{v} + (\lambda - t)\mathbf{u} = \mathbf{0} \tag{3}
$$
Because $\mathbf{u}$ and $\mathbf{v}$ are linearly independent, (3) forces $s - \lambda = 0$ and $\lambda - t = 0$, whence:
$$
t = s = \lambda \tag{4}
$$
Evaluating the segment lengths in terms of the Euclidean norm $|\overline{PQ}| := \|Q - P\|$:
$$
\frac{|\overline{AD}|}{|\overline{AB}|} = \frac{|t|\,\|\mathbf{u}\|}{\|\mathbf{u}\|} = |t| = |s| = \frac{|s|\,\|\mathbf{v}\|}{\|\mathbf{v}\|} = \frac{|\overline{AE}|}{|\overline{AC}|} \tag{5}
$$
Furthermore, for any configuration where $t \ne 1$ (covering both interior intercepts $0 < t < 1$, exterior intercepts $t > 1$, and opposite-side "X" intercepts $t < 0$), $D \ne B$ and $E \ne C$, so dividing by $|1 - t| = |1 - s| \ne 0$ yields:
$$
\frac{|\overline{AD}|}{|\overline{DB}|} = \frac{|t|}{|1 - t|} = \frac{|s|}{|1 - s|} = \frac{|\overline{AE}|}{|\overline{EC}|} \tag{6}
$$
If two non-concurrent transversals are intercepted by three parallel lines, translating one transversal to pass through an intercept on the other reduces the configuration to the intersecting-lines case above. Therefore, parallel lines intercept proportional segments on any pair of transversals.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
