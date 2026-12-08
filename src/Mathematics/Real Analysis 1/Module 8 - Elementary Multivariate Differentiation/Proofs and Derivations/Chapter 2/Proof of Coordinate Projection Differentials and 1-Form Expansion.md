---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $\{e_1, \dots, e_m\}$ be the [[Chapter 1 - The Linear Structure on R^m|standard basis]] of $\mathbb{R}^m$, and for each $i \in \{1, \dots, m\}$ let $\pi^i : \mathbb{R}^m \to \mathbb{R}$ (also denoted $x^i : \mathbb{R}^m \to \mathbb{R}$) be the $i$-th coordinate projection defined by $\pi^i(x^1, \dots, x^m) := x^i$.

---
# Part 1
Fix an arbitrary index $i \in \{1, \dots, m\}$ and an arbitrary point $x = (x^1, \dots, x^m) \in \mathbb{R}^m$. Because $\mathbb{R}^m$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open in $\mathbb{R}^m$]], $x \in \operatorname{int}(\mathbb{R}^m)$, $\mathbb{R}^m - x = \mathbb{R}^m$, and $\mathcal{B}_{\mathbb{R}^m}(0) := \{\mathring{B}(0; \delta) \mid \delta > 0\}$ is a [[Chapter 2 - Limits and Continuity of Functions of Several Variables|filter base in $\mathbb{R}^m$]].

Define the mapping $L_i : \mathbb{R}^m \to \mathbb{R}$ by $L_i(h) := h^i$ for $h = (h^1, \dots, h^m) \in \mathbb{R}^m$. For any $h_1, h_2 \in \mathbb{R}^m$ and $\lambda_1, \lambda_2 \in \mathbb{R}$, [[Chapter 1 - Scalar Fields and Coordinate Spaces|coordinatewise vector addition]] and [[Chapter 1 - The Linear Structure on R^m|scalar multiplication on $\mathbb{R}^m$]] yield:
$$
\begin{gather}
L_i(\lambda_1 h_1 + \lambda_2 h_2) = (\lambda_1 h_1 + \lambda_2 h_2)^i = \lambda_1 h_1^i + \lambda_2 h_2^i = \lambda_1 L_i(h_1) + \lambda_2 L_i(h_2). \tag{1}
\end{gather}
$$
Step 1 confirms that [[Chapter 1 - Vector Space of Linear Maps|$L_i \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$]]. For every displacement $h = (h^1, \dots, h^m) \in \mathbb{R}^m$, the increment of $\pi^i$ at $x$ satisfies:
$$
\begin{gather}
\pi^i(x + h) - \pi^i(x) = (x^i + h^i) - x^i = h^i = L_i(h) + 0. \tag{2}
\end{gather}
$$
Setting the remainder $\alpha_i(x; h) := 0$ for all $h \in \mathbb{R}^m$, the identity $|\alpha_i(x; h)| = 0 \cdot \|h\|_2$ holds on $\mathring{B}(0; 1) \in \mathcal{B}_{\mathbb{R}^m}(0)$, and the constant zero function satisfies $\lim_{\mathcal{B}_{\mathbb{R}^m}(0)} 0 = 0$ by [[Proof of General Limit Properties|the limit of a constant function]]. Thus [[Chapter 1 - The Linear Structure on R^m|$\alpha_i(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{\mathbb{R}^m}(0)$]]. By step 2, $\pi^i$ is differentiable at $x$. Because $x \in \operatorname{int}(\mathbb{R}^m)$, [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] guarantees that the differential $d\pi^i(x) = dx^i(x) \in (T_x\mathbb{R}^m)'$ is uniquely determined and must therefore coincide with $L_i$ under the canonical identification $T_x\mathbb{R}^m \cong \mathbb{R}^m$:
$$
\begin{gather}
d\pi^i(x)h = dx^i(x)h = dx^i(h) = h^i \qquad \text{for every } h = (h^1, \dots, h^m) \in T_x\mathbb{R}^m, \tag{3}
\end{gather}
$$
which is independent of the anchor point $x \in \mathbb{R}^m$.

---
# Part 2
Let $i, k \in \{1, \dots, m\}$ be arbitrary. By definition of the [[Chapter 1 - The Linear Structure on R^m|standard basis]] $\{e_1, \dots, e_m\}$ of $\mathbb{R}^m$, the $i$-th coordinate of $e_k$ is $(e_k)^i = \delta^i_k$ ($1$ if $i = k$ and $0$ if $i \neq k$). Evaluating step 3 at $h = e_k \in T_x\mathbb{R}^m$ gives:
$$
\begin{gather}
dx^i(e_k) = (e_k)^i = \delta^i_k \qquad \text{for all } i, k \in \{1, \dots, m\}. \tag{4}
\end{gather}
$$
Under $T_x\mathbb{R}^m \cong \mathbb{R}^m$, $(e_1, \dots, e_m)$ is a [[Chapter 1 - The Linear Structure on R^m|basis of the $m$-dimensional real vector space $T_x\mathbb{R}^m$]]. Step 4 matches the defining condition of [[Chapter 6 - Duality|Dual Basis]], proving that $(dx^1, \dots, dx^m)$ is the dual basis of $(e_1, \dots, e_m)$ in $(T_x\mathbb{R}^m)'$. By [[Proof that the Dual Basis Is a Basis of the Dual Space|the dual-basis theorem]], $(dx^1, \dots, dx^m)$ is therefore a basis of $(T_x\mathbb{R}^m)'$.

---
# Part 3
Let $E \subseteq \mathbb{R}^m$, let $x \in \operatorname{int}(E)$, and let $f : E \to \mathbb{R}$ be differentiable at $x$. By [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]], all partial derivatives $\partial_i f(x) = \frac{\partial f}{\partial x^i}(x)$ ($i \in \{1, \dots, m\}$) exist as finite real numbers, the differential $df(x) \in (T_x\mathbb{R}^m)'$ is uniquely determined, and for every $h = (h^1, \dots, h^m) \in T_x\mathbb{R}^m$:
$$
\begin{gather}
df(x)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x)\,h^i. \tag{5}
\end{gather}
$$
Specializing step 5 to each standard basis vector $h = e_i$ ($i \in \{1, \dots, m\}$), whose coordinates satisfy $(e_i)^k = \delta^k_i$, produces $df(x)e_i = \partial_i f(x)$. Because $(dx^1, \dots, dx^m)$ is the dual basis of $(e_1, \dots, e_m)$ in $(T_x\mathbb{R}^m)'$ by Part 2, applying [[Proof of Coordinate Extraction and Dual-Basis Expansion|the dual-basis expansion]] directly to $\psi := df(x) \in (T_x\mathbb{R}^m)'$ yields:
$$
\begin{gather}
df(x) = \sum_{i=1}^m \bigl(df(x)e_i\bigr)\,dx^i = \frac{\partial f}{\partial x^1}(x)\,dx^1 + \cdots + \frac{\partial f}{\partial x^m}(x)\,dx^m = \partial_i f(x)\,dx^i. \tag{6}
\end{gather}
$$
Moreover, because $(dx^1, \dots, dx^m)$ is a basis of $(T_x\mathbb{R}^m)'$ by Part 2, [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]] guarantees that the scalar coefficients $\partial_1 f(x), \dots, \partial_m f(x)$ in the 1-form expansion of step 6 are uniquely determined.
$$\textbf{Q.E.D.}$$
