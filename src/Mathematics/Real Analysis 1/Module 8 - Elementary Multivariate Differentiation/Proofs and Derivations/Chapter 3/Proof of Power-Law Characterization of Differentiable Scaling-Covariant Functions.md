---
dg-publish: true
---
Let $\mathbb{R}_+ := (0, \infty)$ and $\mathbb{R}_+^k := (0, \infty)^k$ for $k \in \mathbb{N}$. Note that $\mathbb{R}_+^k$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open]] in $\mathbb{R}^k$: for any $z = (z^1, \dots, z^k) \in \mathbb{R}_+^k$, setting $\rho := \min_{1 \le i \le k} z^i > 0$ ensures via [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|coordinate equivalence of the Euclidean distance]] that every $w = (w^1, \dots, w^k) \in B(z; \rho)$ satisfies $|w^i - z^i| \le d(w, z) < \rho \le z^i$, whence $w^i > 0$ for all $i \in \{1, \dots, k\}$ and $B(z; \rho) \subseteq \mathbb{R}_+^k$.

---
# Proposition 1
Let $f : \mathbb{R}_+ \to \mathbb{R}$ be differentiable on $\mathbb{R}_+$ with $f \not\equiv 0$, and let $\phi : \mathbb{R}_+ \to \mathbb{R}$ satisfy:
$$
\begin{gather}
f(\alpha x) = \phi(\alpha)\,f(x) \qquad \text{for all } \alpha, x \in \mathbb{R}_+. \tag{1}
\end{gather}
$$
Because $f \not\equiv 0$ on $\mathbb{R}_+$, there exists a witness point $x_0 \in \mathbb{R}_+$ such that $f(x_0) \neq 0$. Evaluating step 1 at $x = x_0$ and dividing by $f(x_0) \neq 0$ expresses $\phi$ explicitly as:
$$
\begin{gather}
\phi(\alpha) = \frac{f(\alpha x_0)}{f(x_0)} \qquad \text{for all } \alpha \in \mathbb{R}_+. \tag{2}
\end{gather}
$$
For any $\alpha \in \mathbb{R}_+$, the scaling map $\alpha \mapsto \alpha x_0$ takes values in $\mathbb{R}_+$ and is differentiable on $\mathbb{R}_+$ with derivative $x_0$, while $f$ is differentiable at $\alpha x_0 \in \mathbb{R}_+$. By [[Proof of The Chain Rule|the chain rule]] and [[Proof of The Leibniz Product Rule|constant-scalar multiplication]], step 2 implies that $\phi$ is differentiable everywhere on $\mathbb{R}_+$ with $\phi'(\alpha) = \frac{x_0}{f(x_0)} f'(\alpha x_0)$.

Evaluating step 2 at $\alpha = 1$ gives $\phi(1) = \frac{f(x_0)}{f(x_0)} = 1$. Moreover, for any $\alpha, \beta \in \mathbb{R}_+$, associativity of real multiplication and repeated application of step 1 at $x_0$ yield:
$$
\begin{gather}
\phi(\alpha\beta)\,f(x_0) = f\bigl((\alpha\beta)x_0\bigr) = f\bigl(\alpha(\beta x_0)\bigr) = \phi(\alpha)\,f(\beta x_0) = \phi(\alpha)\phi(\beta)\,f(x_0). \tag{3}
\end{gather}
$$
Dividing step 3 by $f(x_0) \neq 0$ establishes the multiplicative functional equation:
$$
\begin{gather}
\phi(\alpha\beta) = \phi(\alpha)\phi(\beta) \qquad \text{for all } \alpha, \beta \in \mathbb{R}_+. \tag{4}
\end{gather}
$$

Fix an arbitrary $\alpha \in \mathbb{R}_+$ and differentiate step 4 with respect to $\beta \in \mathbb{R}_+$ at $\beta = 1$. On the left-hand side, $\beta \mapsto \alpha\beta$ maps $\mathbb{R}_+$ into $\mathbb{R}_+$ with derivative $\alpha$ at $\beta = 1$, so [[Proof of The Chain Rule|the chain rule]] yields $\left.\frac{d}{d\beta}\phi(\alpha\beta)\right|_{\beta=1} = \alpha\,\phi'(\alpha)$. On the right-hand side, $\phi(\alpha)$ is constant with respect to $\beta$, giving $\left.\frac{d}{d\beta}\bigl(\phi(\alpha)\phi(\beta)\bigr)\right|_{\beta=1} = \phi(\alpha)\,\phi'(1)$. Setting $d := \phi'(1) \in \mathbb{R}$ therefore yields the differential equation:
$$
\begin{gather}
\alpha\,\phi'(\alpha) = d\,\phi(\alpha) \qquad \text{for all } \alpha \in \mathbb{R}_+. \tag{5}
\end{gather}
$$

Define the auxiliary function $\psi : \mathbb{R}_+ \to \mathbb{R}$ by $\psi(\alpha) := \alpha^{-d}\phi(\alpha)$ (well-defined because $\alpha > 0$ on $\mathbb{R}_+$). By [[Proof of the Master Catalog of Elementary Derivatives|the power-function derivative formula]] and [[Proof of The Leibniz Product Rule|the Leibniz product rule]], $\psi$ is differentiable on $\mathbb{R}_+$, and step 5 gives for every $\alpha \in \mathbb{R}_+$:
$$
\begin{gather}
\psi'(\alpha) = -d\alpha^{-d - 1}\phi(\alpha) + \alpha^{-d}\phi'(\alpha) = \alpha^{-d - 1}\bigl(\alpha\,\phi'(\alpha) - d\,\phi(\alpha)\bigr) = 0. \tag{6}
\end{gather}
$$
Because $\mathbb{R}_+ = (0, \infty)$ is a connected non-degenerate interval and step 6 holds throughout $\mathbb{R}_+$, the [[Proof of the Characterization of Constant Functions|characterization of constant functions]] guarantees that $\psi$ is identically constant on $\mathbb{R}_+$. Evaluating at $1 \in \mathbb{R}_+$ gives $\psi(\alpha) = \psi(1) = 1^{-d}\phi(1) = 1$, whence:
$$
\begin{gather}
\phi(\alpha) = \alpha^d \qquad \text{for all } \alpha \in \mathbb{R}_+. \tag{7}
\end{gather}
$$

Setting $x = 1$ in step 1, substituting step 7, and relabeling $\alpha$ as $x \in \mathbb{R}_+$ gives:
$$
\begin{gather}
f(x) = f(1)\,\phi(x) = c\,x^d \qquad \text{for all } x \in \mathbb{R}_+, \qquad c := f(1). \tag{8}
\end{gather}
$$
Evaluating step 8 at $x_0$ gives $0 \neq f(x_0) = c\,x_0^d$; since $x_0^d = \exp(d \ln x_0) > 0$, this forces $c = f(1) \neq 0$. Finally, if any real exponent $\tilde{d} \in \mathbb{R}$ and constant $\tilde{c} \in \mathbb{R}$ satisfy $\phi(\alpha) = \alpha^{\tilde{d}}$ and $f(x) = \tilde{c}\,x^{\tilde{d}}$ on $\mathbb{R}_+$, the [[Proof of the Master Catalog of Elementary Derivatives|power-function derivative formula]] forces $\tilde{d} = \phi'(1) = d$ and evaluation at $x = 1$ forces $\tilde{c} = f(1) = c$, confirming uniqueness.

---
# Proposition 2
Let $f : \mathbb{R}_+^k \to \mathbb{R}$ be differentiable on $\mathbb{R}_+^k$ with $f \not\equiv 0$, and let $\phi : \mathbb{R}_+^k \to \mathbb{R}$ satisfy:
$$
\begin{gather}
f(\alpha_1 x^1, \dots, \alpha_k x^k) = \phi(\alpha_1, \dots, \alpha_k)\,f(x^1, \dots, x^k) \qquad \text{for all } \alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k,\; x = (x^1, \dots, x^k) \in \mathbb{R}_+^k. \tag{9}
\end{gather}
$$
Because $f \not\equiv 0$, choose $x_0 = (x_0^1, \dots, x_0^k) \in \mathbb{R}_+^k$ with $f(x_0) \neq 0$. Setting $x = x_0$ in step 9 and dividing by $f(x_0) \neq 0$ produces:
$$
\begin{gather}
\phi(\alpha_1, \dots, \alpha_k) = \frac{f(\alpha_1 x_0^1, \dots, \alpha_k x_0^k)}{f(x_0)} \qquad \text{for all } \alpha \in \mathbb{R}_+^k. \tag{10}
\end{gather}
$$
Let $M_{x_0} : \mathbb{R}_+^k \to \mathbb{R}_+^k$ denote the linear diagonal scaling $M_{x_0}(\alpha_1, \dots, \alpha_k) := (\alpha_1 x_0^1, \dots, \alpha_k x_0^k)$, which is differentiable everywhere on the open set $\mathbb{R}_+^k$ (as a linear map, $M_{x_0}(\alpha + h) - M_{x_0}(\alpha) = M_{x_0}(h) + 0$). Because $\mathbb{R}_+^k$ is open (so every point is interior) and $f$ is differentiable on $\mathbb{R}_+^k$, the [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|multivariate chain rule]] and [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation]] establish that $\phi = \frac{1}{f(x_0)}(f \circ M_{x_0})$ is differentiable everywhere on $\mathbb{R}_+^k$. By the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential]], all partial derivatives $\partial_i \phi(1, \dots, 1)$ ($i \in \{1, \dots, k\}$) exist as finite real numbers.

Evaluating step 10 at $\alpha = (1, \dots, 1) \in \mathbb{R}_+^k$ yields $\phi(1, \dots, 1) = 1$. Furthermore, for any $\alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k$ and $\beta = (\beta_1, \dots, \beta_k) \in \mathbb{R}_+^k$, applying step 9 twice at $x = x_0$ gives:
$$
\begin{align}
\phi(\alpha_1\beta_1, \dots, \alpha_k\beta_k)\,f(x_0) &= f\bigl(\alpha_1(\beta_1 x_0^1), \dots, \alpha_k(\beta_k x_0^k)\bigr) \nonumber \\[2mm]
&= \phi(\alpha_1, \dots, \alpha_k)\,f(\beta_1 x_0^1, \dots, \beta_k x_0^k) = \phi(\alpha_1, \dots, \alpha_k)\,\phi(\beta_1, \dots, \beta_k)\,f(x_0). \tag{11}
\end{align}
$$
Dividing step 11 by $f(x_0) \neq 0$ establishes the multivariate multiplicative identity:
$$
\begin{gather}
\phi(\alpha_1\beta_1, \dots, \alpha_k\beta_k) = \phi(\alpha_1, \dots, \alpha_k)\,\phi(\beta_1, \dots, \beta_k) \qquad \text{for all } \alpha, \beta \in \mathbb{R}_+^k. \tag{12}
\end{gather}
$$

Fix an index $i \in \{1, \dots, k\}$, and define the $i$-th axial slice $\phi_i : \mathbb{R}_+ \to \mathbb{R}$ by $\phi_i(t) := \phi(1, \dots, 1, t, 1, \dots, 1)$ (with $t$ in the $i$-th slot and $1$ in all remaining slots). By Partial Derivative of a Real-Valued Function in [[Chapter 2 - The Differential of a Function of Several Variables|Chapter 2]] and differentiability of $\phi$ on $\mathbb{R}_+^k$ (via the [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|multivariate chain rule]] applied to $t \mapsto (1, \dots, 1) + (t - 1)e_i$), $\phi_i$ is differentiable on $\mathbb{R}_+$ with $\phi_i'(1) = \partial_i\phi(1, \dots, 1)$. Moreover, $\phi_i(1) = \phi(1, \dots, 1) = 1 \neq 0$ (so $\phi_i \not\equiv 0$), and specializing step 12 to $\alpha = (1, \dots, u, \dots, 1)$ and $\beta = (1, \dots, v, \dots, 1)$ yields $\phi_i(u v) = \phi_i(u)\phi_i(v)$ for all $u, v \in \mathbb{R}_+$. Applying Part 1 to $f \leftarrow \phi_i$ and $\phi \leftarrow \phi_i$ therefore gives a unique real exponent $d_i := \phi_i'(1) = \partial_i\phi(1, \dots, 1) \in \mathbb{R}$ such that:
$$
\begin{gather}
\phi_i(t) = \phi_i(1)\,t^{d_i} = t^{d_i} \qquad \text{for all } t \in \mathbb{R}_+. \tag{13}
\end{gather}
$$

Next, establish by induction on $r \in \{1, \dots, k\}$ that for all $(\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k$:
$$
\begin{gather}
\phi(\alpha_1, \dots, \alpha_r, 1, \dots, 1) = \prod_{i=1}^r \alpha_i^{d_i}. \tag{14}
\end{gather}
$$
For the base case $r = 1$, step 13 with $i = 1$ gives $\phi(\alpha_1, 1, \dots, 1) = \phi_1(\alpha_1) = \alpha_1^{d_1}$. Assuming step 14 holds for some $r \in \{1, \dots, k - 1\}$, factoring $(\alpha_1, \dots, \alpha_{r+1}, 1, \dots, 1)$ as the componentwise product of $(\alpha_1, \dots, \alpha_r, 1, \dots, 1)$ and $(1, \dots, 1, \alpha_{r+1}, 1, \dots, 1)$ and applying step 12 and step 13 yields:
$$
\begin{gather}
\phi(\alpha_1, \dots, \alpha_{r+1}, 1, \dots, 1) = \phi(\alpha_1, \dots, \alpha_r, 1, \dots, 1)\,\phi_{r+1}(\alpha_{r+1}) = \left(\prod_{i=1}^r \alpha_i^{d_i}\right)\alpha_{r+1}^{d_{r+1}} = \prod_{i=1}^{r+1} \alpha_i^{d_i}. \tag{15}
\end{gather}
$$
By mathematical induction, step 14 holds for $r = k$, proving $\phi(\alpha_1, \dots, \alpha_k) = \alpha_1^{d_1} \cdots \alpha_k^{d_k}$ for all $\alpha \in \mathbb{R}_+^k$.

Evaluating step 9 at $x = (1, \dots, 1) \in \mathbb{R}_+^k$ and relabeling $\alpha_i$ as $x^i$ gives:
$$
\begin{gather}
f(x^1, \dots, x^k) = f(1, \dots, 1)\,\phi(x^1, \dots, x^k) = c\,(x^1)^{d_1} \cdots (x^k)^{d_k} \qquad \text{for all } x \in \mathbb{R}_+^k, \tag{16}
\end{gather}
$$
where $c := f(1, \dots, 1)$. Evaluating step 16 at $x_0$ yields $0 \neq f(x_0) = c\,(x_0^1)^{d_1} \cdots (x_0^k)^{d_k}$, and because $(x_0^i)^{d_i} > 0$ for every $i$, this forces $c \neq 0$. Finally, if $\tilde{d}_1, \dots, \tilde{d}_k \in \mathbb{R}$ and $\tilde{c} \in \mathbb{R}$ satisfy $\phi(\alpha) = \prod_{i=1}^k \alpha_i^{\tilde{d}_i}$ and $f(x) = \tilde{c}\prod_{i=1}^k (x^i)^{\tilde{d}_i}$ on $\mathbb{R}_+^k$, evaluating the $i$-th partial derivative of $\phi$ at $(1, \dots, 1)$ forces $\tilde{d}_i = \partial_i\phi(1, \dots, 1) = d_i$ for every $i \in \{1, \dots, k\}$ and evaluating $f$ at $(1, \dots, 1)$ forces $\tilde{c} = f(1, \dots, 1) = c$, confirming uniqueness.
$$\textbf{Q.E.D.}$$