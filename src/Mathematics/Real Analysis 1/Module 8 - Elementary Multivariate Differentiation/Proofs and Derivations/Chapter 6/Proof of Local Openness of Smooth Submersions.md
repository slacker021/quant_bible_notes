---
dg-publish: true
---
Let $m, n \in \mathbb{N}$ with $m \ge n$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, let $U \subseteq \mathbb{R}^m$ be an open set, and let $f = (f^1, \dots, f^n) \in C^p(U, \mathbb{R}^n)$. Equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]], [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean norms $\|\cdot\|_2$, and Euclidean metrics $d_{\mathbb{R}^m}$ and $d_{\mathbb{R}^n}$]].

Note that because $U$ is open in $\mathbb{R}^m$ and $f \in C^p(U, \mathbb{R}^n) \subseteq C^1(U, \mathbb{R}^n)$, [[Proof of Continuous Partial Derivatives Imply Differentiability|Part 2 of the criterion for differentiability from continuous partial derivatives]] ensures that $f$ is differentiable at every point $x \in U = \operatorname{int}(U)$. At any point $x_0 \in U$ with $y_0 := f(x_0)$, the [[Chapter 6 - Some Corollaries of the Implicit Function Theorem|definition of the rank of a differentiable mapping at a point]] gives $\operatorname{rank} f(x_0) = \dim \operatorname{range} df(x_0)$; because $\operatorname{range} df(x_0)$ is a subspace of the $n$-dimensional vector space $T_{y_0}\mathbb{R}^n \cong \mathbb{R}^n$, [[Proof that a Subspace of Full Dimension Equals the Ambient Space|the fact that a subspace of full dimension equals the ambient space]] guarantees that $\operatorname{rank} f(x_0) = n$ if and only if $\operatorname{range} df(x_0) = T_{y_0}\mathbb{R}^n$, that is, if and only if $df(x_0) : T_{x_0}\mathbb{R}^m \to T_{y_0}\mathbb{R}^n$ is surjective.

---
# Part 1
Assume that $\operatorname{rank} f(x_0) = n$ at a point $x_0 \in U$, and set $y_0 := f(x_0) \in \mathbb{R}^n$. Because $m \ge n$, one has $\min\{m, n\} = n$, so $\operatorname{rank} f(x_0) = \min\{m, n\}$. Because $f \in C^p(U, \mathbb{R}^n) \subseteq C^1(U, \mathbb{R}^n)$ is differentiable on $U$ with all first partial derivatives $\partial_i f^j$ continuous at $x_0$, [[Proof of Lower Semicontinuity of the Rank of a Smooth Mapping|lower semicontinuity of the rank]] (Part 2) yields an open neighborhood $W \subseteq U$ of $x_0$ such that:
$$
\begin{gather}
\operatorname{rank} f(x) = n \qquad \text{for all } x \in W. \tag{1}
\end{gather}
$$

Let $\Omega \subseteq U$ be an arbitrary open neighborhood of $x_0$, and define $\Omega_0 := \Omega \cap W$. By [[Proof of the Closure of Open and Closed Set Families under Unions and Intersections|closure of open sets under finite intersections]] (Part 2), $\Omega_0$ is an open neighborhood of $x_0$ satisfying $\Omega_0 \subseteq W \subseteq U$ and $\Omega_0 \subseteq \Omega$. By step 1, the restriction $f|_{\Omega_0} \in C^p(\Omega_0, \mathbb{R}^n)$ has constant rank $k = n$ throughout $\Omega_0$. Applying the [[Proof of the Constant Rank Theorem|Constant Rank Theorem]] (with $k = n$) to $f|_{\Omega_0}$ at $x_0 \in \Omega_0$ yields an open neighborhood $O(x_0) \subseteq \Omega_0$ of $x_0$, an open neighborhood $O(y_0) \subseteq \mathbb{R}^n$ of $y_0$ satisfying $f\bigl(O(x_0)\bigr) \subseteq O(y_0)$, open neighborhoods $O(u_0) \subseteq \mathbb{R}^m$ of $u_0$ and $O(v_0) \subseteq \mathbb{R}^n$ of $v_0$, and $C^p$-diffeomorphisms $\phi : O(x_0) \to O(u_0)$ ($u_0 := \phi(x_0)$) and $\psi : O(y_0) \to O(v_0)$ ($v_0 := \psi(y_0)$) such that:
$$
\begin{gather}
(\psi \circ f \circ \phi^{-1})(u^1, \dots, u^m) = (u^1, \dots, u^n) \qquad \text{for all } u = (u^1, \dots, u^m) \in O(u_0). \tag{2}
\end{gather}
$$
Evaluating step 2 at $u_0 = \phi(x_0)$ yields:
$$
\begin{gather}
v_0 = \psi(y_0) = (\psi \circ f \circ \phi^{-1})(u_0) = (u_0^1, \dots, u_0^n). \tag{3}
\end{gather}
$$

Because $O(u_0)$ is open in $\mathbb{R}^m$ and $u_0 \in O(u_0)$, there exists a radius $r > 0$ such that the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open ball]] $B_{\mathbb{R}^m}(u_0; r) \subseteq O(u_0)$. Let $v = (v^1, \dots, v^n) \in B_{\mathbb{R}^n}(v_0; r)$ be arbitrary, and define $u \in \mathbb{R}^m$ by setting $u := v$ when $m = n$, and $u := (v^1, \dots, v^n, u_0^{n+1}, \dots, u_0^m)$ when $m > n$. Using step 3, one has $u^i - u_0^i = v^i - v_0^i$ for $1 \le i \le n$ and $u^i - u_0^i = 0$ for $n < i \le m$, so:
$$
\begin{gather}
d_{\mathbb{R}^m}(u, u_0) = \sqrt{\sum_{i=1}^n (v^i - v_0^i)^2} = d_{\mathbb{R}^n}(v, v_0) < r, \tag{4}
\end{gather}
$$
which places $u \in B_{\mathbb{R}^m}(u_0; r) \subseteq O(u_0)$. Setting $x := \phi^{-1}(u) \in O(x_0) \subseteq \Omega_0 \subseteq \Omega$, step 2 gives $\psi\bigl(f(x)\bigr) = (\psi \circ f \circ \phi^{-1})(u) = (v^1, \dots, v^n) = v$. Since $v \in B_{\mathbb{R}^n}(v_0; r)$ was arbitrary, step 4 establishes:
$$
\begin{gather}
B_{\mathbb{R}^n}(v_0; r) \subseteq \psi\bigl(f(O(x_0))\bigr) \subseteq O(v_0). \tag{5}
\end{gather}
$$

Define $\widetilde{V} := \psi^{-1}\bigl(B_{\mathbb{R}^n}(v_0; r)\bigr) \subseteq O(y_0)$. By step 3, $\psi(y_0) = v_0 \in B_{\mathbb{R}^n}(v_0; r)$, so $y_0 \in \widetilde{V}$. For any $y \in \widetilde{V}$, step 5 gives $\psi(y) \in \psi\bigl(f(O(x_0))\bigr)$, and injectivity of $\psi$ on $O(y_0) \supseteq f\bigl(O(x_0)\bigr)$ forces $y \in f\bigl(O(x_0)\bigr) \subseteq f(\Omega)$; thus $\widetilde{V} \subseteq f(\Omega)$. Moreover, $\widetilde{V}$ is open in $\mathbb{R}^n$: given any $y \in \widetilde{V}$, setting $\varepsilon := r - d_{\mathbb{R}^n}(\psi(y), v_0) > 0$ gives $B_{\mathbb{R}^n}(\psi(y); \varepsilon) \subseteq B_{\mathbb{R}^n}(v_0; r)$ by the [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|triangle inequality for Euclidean distance]], and because $\psi \in C^p(O(y_0), \mathbb{R}^n)$ is [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous]] on the open set $O(y_0)$ (since its [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]]), there exists $\delta > 0$ such that $B_{\mathbb{R}^n}(y; \delta) \subseteq O(y_0)$ and $\psi\bigl(B_{\mathbb{R}^n}(y; \delta)\bigr) \subseteq B_{\mathbb{R}^n}(\psi(y); \varepsilon) \subseteq B_{\mathbb{R}^n}(v_0; r)$, placing $B_{\mathbb{R}^n}(y; \delta) \subseteq \widetilde{V}$. Therefore $\widetilde{V}$ is an open neighborhood of $y_0$ contained in $f(\Omega)$, proving that $y_0 \in \operatorname{int}\bigl(f(\Omega)\bigr)$ by the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|definition of interior points]]. Specializing to $\Omega = U$ shows that $f(U)$ contains the open neighborhood $\widetilde{V}$ of $y_0$.

---
# Part 2
Assume now that $\operatorname{rank} f(x) = n$ at every point $x \in U$, and let $G \subseteq U$ be an arbitrary open subset of $\mathbb{R}^m$.

If $G = \emptyset$, then $f(G) = \emptyset$, which is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|vacuously open]] in $\mathbb{R}^n$. If $G \neq \emptyset$, let $y \in f(G)$ be arbitrary, and choose $x \in G$ such that $f(x) = y$. Because $G \subseteq U$ is an open neighborhood of $x$ and $\operatorname{rank} f(x) = n$, Part 1 applied at $x$ with $\Omega = G$ yields $y = f(x) \in \operatorname{int}\bigl(f(G)\bigr)$, so there exists an open neighborhood $V_y \subseteq f(G)$ of $y$ (and hence $\delta_y > 0$ with $B_{\mathbb{R}^n}(y; \delta_y) \subseteq V_y \subseteq f(G)$). Because every point $y \in f(G)$ admits an open ball inside $f(G)$, $f(G)$ is open in $\mathbb{R}^n$.
$$\textbf{Q.E.D.}$$
