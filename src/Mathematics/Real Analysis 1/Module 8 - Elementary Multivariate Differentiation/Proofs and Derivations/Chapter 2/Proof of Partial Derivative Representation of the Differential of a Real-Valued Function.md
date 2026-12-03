---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$, let $f : E \to \mathbb{R}$ be a real-valued function, and let $x = (x^1, \dots, x^m) \in \operatorname{int}(E)$ be an interior point of $E$. Equip $\mathbb{R}^m$ with its standard Euclidean norm $\|\cdot\|_2$ and standard basis $\{e_1, \dots, e_m\}$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]], [[Chapter 1 - The Linear Structure on R^m]]).

By `Definition: Neighborhood, Interior, Exterior, and Boundary Points` and `Definition: Open and Closed Subsets of R^m` in [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]], $x \in \operatorname{int}(E)$ ensures the existence of a radius $r > 0$ such that $B(x; r) \subseteq E$, and hence $B(0; r) \subseteq E - x := \{h \in \mathbb{R}^m \mid x + h \in E\}$. Because $m \ge 1$, every deleted ball $\mathring{B}(x; \delta)$ ($\delta > 0$) contains $x + t e_1$ for all $0 < t < \min(\delta, r)$, so $x \in E \cap E'$ is a limit point of $E$ and $\mathcal{B}_{E - x}(0) := \{(E - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ is a filter base in $E - x$ ([[Chapter 2 - Limits and Continuity of Functions of Several Variables]]). Likewise, for every coordinate index $i \in \{1, \dots, m\}$, any $t \in (-r, r)$ satisfies $\|t e_i\|_2 = |t| < r$, so $x + t e_i \in B(x; r) \subseteq E$; thus $(-r, r) \subseteq S_i(x) := \{t \in \mathbb{R} \mid x + t e_i \in E\}$, making $0$ a limit point of $S_i(x)$ with filter base $\mathcal{B}_{S_i(x)}(0) := \{S_i(x) \cap \mathring{B}_{\mathbb{R}}(0; \varepsilon) \mid \varepsilon > 0\}$.

Assume that $f$ is differentiable at $x$, and let $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ be any linear functional satisfying the differentiability condition at $x$:
$$
\begin{gather}
f(x + h) - f(x) = L(x)h + \alpha(x; h) \qquad \text{for all } h \in E - x, \tag{1}
\end{gather}
$$
where $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. Under the canonical identification $(x, h) \leftrightarrow h$ between $T_x\mathbb{R}^m$ and $\mathbb{R}^m$, $L(x)$ lies in $(T_x\mathbb{R}^m)' = \mathcal{L}(T_x\mathbb{R}^m, \mathbb{R})$. Applying Part 2 of [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases]] (with $n = 1$, standard basis $\{e_1, \dots, e_m\}$ of $\mathbb{R}^m$, and basis $\{1\}$ of $\mathbb{R}$) and setting $a_i(x) := L(x)e_i \in \mathbb{R}$ ($i \in \{1, \dots, m\}$) yields, for every $h = (h^1, \dots, h^m) = \sum_{i=1}^m h^i e_i = h^i e_i \in T_x\mathbb{R}^m$:
$$
\begin{gather}
L(x)h = \sum_{i=1}^m a_i(x) h^i = a_i(x) h^i. \tag{2}
\end{gather}
$$

---
# Part 1: Existence of All Partial Derivatives
Fix an arbitrary coordinate index $i \in \{1, \dots, m\}$. For every $t \in (-r, r) \setminus \{0\}$, the vector $h := t e_i$ belongs to $B(0; r) \subseteq E - x$ and satisfies $L(x)(t e_i) = a_i(x) t$ by step 2 (since the coordinates of $t e_i$ are $t \delta^k_i$). Specializing step 1 to $h = t e_i$ gives:
$$
\begin{gather}
f(x + t e_i) - f(x) = a_i(x) t + \alpha(x; t e_i) \qquad \text{for all } t \in (-r, r) \setminus \{0\}. \tag{3}
\end{gather}
$$

Because $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$ ([[Chapter 1 - The Linear Structure on R^m]]), there exist a base element $B_0 = (E - x) \cap \mathring{B}(0; \delta_0) \in \mathcal{B}_{E - x}(0)$ ($\delta_0 > 0$) and a real-valued function $\eta : E - x \to \mathbb{R}$ satisfying $\lim_{\mathcal{B}_{E - x}(0)} \eta(h) = 0$ such that:
$$
\begin{gather}
|\alpha(x; h)| = \eta(h)\,\|h\|_2 \qquad \text{for all } h \in (E - x) \cap \mathring{B}(0; \delta_0). \tag{4}
\end{gather}
$$
Consider the slice map $\psi_i : S_i(x) \to E - x$ defined by $\psi_i(t) := t e_i$ (well-defined because $t \in S_i(x) \iff x + t e_i \in E \iff t e_i \in E - x$). For any base element $B_Y = (E - x) \cap \mathring{B}(0; \delta) \in \mathcal{B}_{E - x}(0)$ ($\delta > 0$), choosing $B_X := S_i(x) \cap \mathring{B}_{\mathbb{R}}(0; \delta) \in \mathcal{B}_{S_i(x)}(0)$ ensures that every $t \in B_X$ satisfies $0 < |t| < \delta$, whence $\|\psi_i(t)\|_2 = |t| \in (0, \delta)$ and $\psi_i(B_X) \subseteq B_Y$. Consequently, [[Proof of the Limit of a Composite Mapping over Filter Bases]] yields:
$$
\begin{gather}
\lim_{\mathcal{B}_{S_i(x)}(0)} \eta(t e_i) = \lim_{\mathcal{B}_{E - x}(0)} \eta(h) = 0. \tag{5}
\end{gather}
$$
Setting $\delta_1 := \min(\delta_0, r) > 0$, every $t \in S_i(x) \cap \mathring{B}_{\mathbb{R}}(0; \delta_1)$ satisfies $0 < |t| < r$ and $t e_i \in (E - x) \cap \mathring{B}(0; \delta_0)$, so step 4 gives $\eta(t e_i) = |\alpha(x; t e_i)| / |t| \ge 0$ and:
$$
\begin{gather}
\left|\frac{\alpha(x; t e_i)}{t}\right| = \frac{\eta(t e_i)\,|t|}{|t|} = \eta(t e_i), \qquad \text{so that} \qquad -\eta(t e_i) \le \frac{\alpha(x; t e_i)}{t} \le \eta(t e_i). \tag{6}
\end{gather}
$$
By Theorem 1 of [[Proof of General Limit Properties]], Theorem 2 of [[Proof of Arithmetic Operations on Limits]], and step 5, $\lim_{\mathcal{B}_{S_i(x)}(0)} \bigl(-\eta(t e_i)\bigr) = -1 \cdot 0 = 0 = \lim_{\mathcal{B}_{S_i(x)}(0)} \eta(t e_i)$. Applying Theorem 3 (Squeeze Theorem) of [[Proof of Passage to Limit and Inequalities]] to step 6 establishes:
$$
\begin{gather}
\lim_{\substack{t \to 0 \\ x + t e_i \in E}} \frac{\alpha(x; t e_i)}{t} = 0. \tag{7}
\end{gather}
$$

Dividing step 3 by $t \neq 0$ yields:
$$
\begin{gather}
\frac{f(x + t e_i) - f(x)}{t} = a_i(x) + \frac{\alpha(x; t e_i)}{t} \qquad \text{for all } t \in (-r, r) \setminus \{0\}. \tag{8}
\end{gather}
$$
Because the constant function $a_i(x)$ converges to $a_i(x)$ over $\mathcal{B}_{S_i(x)}(0)$ by Theorem 1 of [[Proof of General Limit Properties]], applying Theorem 1 of [[Proof of Arithmetic Operations on Limits]] to step 8 together with step 7 proves that the partial derivative $\partial_i f(x)$ exists in $\mathbb{R}$ and equals $a_i(x)$:
$$
\begin{gather}
\partial_i f(x) = \frac{\partial f}{\partial x^i}(x) := \lim_{\substack{t \to 0 \\ x + t e_i \in E}} \frac{f(x + t e_i) - f(x)}{t} = a_i(x) + 0 = a_i(x) \in \mathbb{R}. \tag{9}
\end{gather}
$$
Since $i \in \{1, \dots, m\}$ was arbitrary, every partial derivative $\partial_1 f(x), \dots, \partial_m f(x)$ exists as a finite real number.

---
# Part 2: Uniqueness and Representation of the Differential
Substituting $a_i(x) = \partial_i f(x)$ from step 9 into step 2 yields, for every displacement $h = (h^1, \dots, h^m) = h^i e_i \in T_x\mathbb{R}^m$:
$$
\begin{gather}
L(x)h = \frac{\partial f}{\partial x^1}(x) h^1 + \cdots + \frac{\partial f}{\partial x^m}(x) h^m = \partial_i f(x) h^i. \tag{10}
\end{gather}
$$
If $\tilde{L}(x) \in (T_x\mathbb{R}^m)'$ is any other linear functional satisfying the differentiability condition for $f$ at $x$, applying Part 1 to $\tilde{L}(x)$ forces its coefficients $\tilde{a}_i(x) := \tilde{L}(x)e_i$ to satisfy $\tilde{a}_i(x) = \partial_i f(x)$ for every $i \in \{1, \dots, m\}$. Hence $\tilde{L}(x)h = \sum_{i=1}^m \partial_i f(x) h^i = L(x)h$ for all $h \in T_x\mathbb{R}^m$, so $\tilde{L}(x) = L(x)$ by function equality ([[Chapter 4 - Functions and Cardinality]]). Therefore, the differential $df(x) := L(x) \in (T_x\mathbb{R}^m)'$ is uniquely determined and satisfies step 10.

$$\textbf{Q.E.D.}$$
