---
dg-publish: true
---
Let $k, n \in \mathbb{N}$ satisfy $k \le n$, let $\mathbb{R}_+ := (0, \infty)$, $\mathbb{R}_+^k := (0, \infty)^k$, and $\mathbb{R}_+^n := (0, \infty)^n$, and let $f : \mathbb{R}_+^n \to \mathbb{R}$ be differentiable everywhere on $\mathbb{R}_+^n$ with $f \not\equiv 0$. For each $i \in \{1, \dots, n - k\}$ (vacuously empty when $n = k$), let $p_{i, 1}, \dots, p_{i, k} \in \mathbb{R}$ be fixed real exponents defining $\phi_i : \mathbb{R}_+^k \to \mathbb{R}_+$ via $\phi_i(\alpha) := \prod_{r=1}^k \alpha_r^{p_{i, r}}$, and assume that there exists a scaling function $\phi_0 : \mathbb{R}_+^k \to \mathbb{R}$ satisfying:
$$
\begin{gather}
f\bigl(\alpha_1 x^1, \dots, \alpha_k x^k,\; \phi_1(\alpha)x^{k+1}, \dots, \phi_{n-k}(\alpha)x^n\bigr) = \phi_0(\alpha_1, \dots, \alpha_k)\,f(x^1, \dots, x^n) \tag{1}
\end{gather}
$$
for all $x = (x^1, \dots, x^n) \in \mathbb{R}_+^n$ and $\alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k$ (when $n = k$, the secondary arguments $x^{k+1}, \dots, x^n$ are absent, so step 1 reads $f(\alpha_1 x^1, \dots, \alpha_k x^k) = \phi_0(\alpha_1, \dots, \alpha_k)\,f(x^1, \dots, x^k)$). As shown in [[Proof of Power-Law Characterization of Differentiable Scaling-Covariant Functions|the power-law characterization of differentiable scaling-covariant functions]], both $\mathbb{R}_+^k \subset \mathbb{R}^k$ and $\mathbb{R}_+^n \subset \mathbb{R}^n$ are open sets, so every point of $\mathbb{R}_+^k$ and $\mathbb{R}_+^n$ is an [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|interior point]].

---
# Part 1
Because $f \not\equiv 0$ on $\mathbb{R}_+^n$, choose a witness point $x_* = (x_*^1, \dots, x_*^n) \in \mathbb{R}_+^n$ such that $f(x_*) \neq 0$. Setting $\alpha = (1, \dots, 1) \in \mathbb{R}_+^k$ in step 1 at $x = x_*$ and noting $\phi_i(1, \dots, 1) = \prod_{r=1}^k 1^{p_{i, r}} = 1$ gives $f(x_*) = \phi_0(1, \dots, 1)\,f(x_*)$, and dividing by $f(x_*) \neq 0$ yields $\phi_0(1, \dots, 1) = 1$. In particular, $\phi_0 \not\equiv 0$ on $\mathbb{R}_+^k$.

Define the scaling trajectory mapping $\Gamma_{x_*} : \mathbb{R}_+^k \to \mathbb{R}_+^n$ by:
$$
\begin{gather}
\Gamma_{x_*}(\alpha) := \bigl(\alpha_1 x_*^1, \dots, \alpha_k x_*^k,\; \phi_1(\alpha)x_*^{k+1}, \dots, \phi_{n-k}(\alpha)x_*^n\bigr) \qquad \text{for all } \alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k. \tag{2}
\end{gather}
$$
Verify that $\Gamma_{x_*}$ is differentiable on $\mathbb{R}_+^k$:
- Each primary coordinate $\alpha \mapsto \alpha_r x_*^r$ ($r \in \{1, \dots, k\}$) is a scalar multiple of the $r$-th [[Proof of Coordinate Projection Differentials and 1-Form Expansion|coordinate projection]] $\pi^r$, hence differentiable everywhere on $\mathbb{R}_+^k$ by [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation]].
- For each secondary coordinate $\alpha \mapsto \phi_i(\alpha)x_*^{k+i} = x_*^{k+i} \prod_{r=1}^k \alpha_r^{p_{i, r}}$ ($i \in \{1, \dots, n - k\}$), each factor $\alpha \mapsto \alpha_r^{p_{i, r}}$ is the composition of $\pi^r : \mathbb{R}_+^k \to \mathbb{R}_+$ with the real power map $t \mapsto t^{p_{i, r}}$ on $\mathbb{R}_+$ (differentiable by [[Proof of the Master Catalog of Elementary Derivatives|the elementary derivative of power functions]]), hence differentiable on $\mathbb{R}_+^k$ by [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|the chain rule]]. Applying [[Proof of Finite-Product Differential Rule for Multivariate Scalar Functions|the finite-product differential rule]] and [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation]] confirms that every secondary coordinate is differentiable on $\mathbb{R}_+^k$.

By [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]], $\Gamma_{x_*}$ is differentiable everywhere on $\mathbb{R}_+^k$. Solving step 1 at $x = x_*$ for $\phi_0$ gives:
$$
\begin{gather}
\phi_0(\alpha) = \frac{1}{f(x_*)}(f \circ \Gamma_{x_*})(\alpha) \qquad \text{for all } \alpha \in \mathbb{R}_+^k. \tag{3}
\end{gather}
$$
Because every $\alpha \in \operatorname{int}(\mathbb{R}_+^k)$ maps to $\Gamma_{x_*}(\alpha) \in \operatorname{int}(\mathbb{R}_+^n)$ and $f$ is differentiable on $\mathbb{R}_+^n$, [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|the chain rule]] and [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation]] applied to step 3 show that $\phi_0 : \mathbb{R}_+^k \to \mathbb{R}$ is differentiable everywhere on $\mathbb{R}_+^k$.

Next, for any $\alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k$ and $\beta = (\beta_1, \dots, \beta_k) \in \mathbb{R}_+^k$, the exponential–logarithmic definition $t^p = \exp(p \ln t)$ and [[Proof of the Structural and Analytic Properties of the Natural Logarithm|the logarithmic product rule]] ($\ln(\alpha_r\beta_r) = \ln\alpha_r + \ln\beta_r$) give $(\alpha_r\beta_r)^{p_{i, r}} = \alpha_r^{p_{i, r}}\beta_r^{p_{i, r}}$, whence for every $i \in \{1, \dots, n - k\}$:
$$
\begin{gather}
\phi_i(\alpha_1\beta_1, \dots, \alpha_k\beta_k) = \prod_{r=1}^k (\alpha_r\beta_r)^{p_{i, r}} = \left(\prod_{r=1}^k \alpha_r^{p_{i, r}}\right)\left(\prod_{r=1}^k \beta_r^{p_{i, r}}\right) = \phi_i(\alpha)\,\phi_i(\beta). \tag{4}
\end{gather}
$$
Setting $\alpha\beta := (\alpha_1\beta_1, \dots, \alpha_k\beta_k) \in \mathbb{R}_+^k$ and $y_* := \Gamma_{x_*}(\beta) = \bigl(\beta_1 x_*^1, \dots, \beta_k x_*^k, \phi_1(\beta)x_*^{k+1}, \dots, \phi_{n-k}(\beta)x_*^n\bigr) \in \mathbb{R}_+^n$, step 4 implies $\Gamma_{x_*}(\alpha\beta) = \Gamma_{y_*}(\alpha)$. Applying step 1 first at $x_*$ with $\alpha\beta$, and separately at $y_*$ with $\alpha$ and at $x_*$ with $\beta$, yields:
$$
\begin{gather}
\phi_0(\alpha\beta)\,f(x_*) = f\bigl(\Gamma_{x_*}(\alpha\beta)\bigr) = f\bigl(\Gamma_{y_*}(\alpha)\bigr) = \phi_0(\alpha)\,f(y_*) = \phi_0(\alpha)\phi_0(\beta)\,f(x_*). \tag{5}
\end{gather}
$$
Dividing step 5 by $f(x_*) \neq 0$ yields the multiplicative law:
$$
\begin{gather}
\phi_0(\alpha_1\beta_1, \dots, \alpha_k\beta_k) = \phi_0(\alpha_1, \dots, \alpha_k)\,\phi_0(\beta_1, \dots, \beta_k) \qquad \text{for all } \alpha, \beta \in \mathbb{R}_+^k. \tag{6}
\end{gather}
$$

Because $\phi_0 : \mathbb{R}_+^k \to \mathbb{R}$ is differentiable on $\mathbb{R}_+^k$, satisfies $\phi_0 \not\equiv 0$ (as $\phi_0(1, \dots, 1) = 1$), and obeys step 6, Part 2 of [[Proof of Power-Law Characterization of Differentiable Scaling-Covariant Functions]] (applied with both functions equal to $\phi_0$) establishes the existence of unique real exponents $p_{0, 1}, \dots, p_{0, k} \in \mathbb{R}$ (namely $p_{0, r} = \partial_r \phi_0(1, \dots, 1)$) such that:
$$
\begin{gather}
\phi_0(\alpha_1, \dots, \alpha_k) = \phi_0(1, \dots, 1)\prod_{r=1}^k \alpha_r^{p_{0, r}} = \prod_{r=1}^k \alpha_r^{p_{0, r}} \qquad \text{for all } \alpha \in \mathbb{R}_+^k. \tag{7}
\end{gather}
$$
Substituting step 7 into step 1 gives, for all $x \in \mathbb{R}_+^n$ and $\alpha \in \mathbb{R}_+^k$:
$$
\begin{gather}
\left(\prod_{r=1}^k \alpha_r^{p_{0, r}}\right) f(x^1, \dots, x^n) = f\!\left(\alpha_1 x^1, \dots, \alpha_k x^k,\; \left(\prod_{r=1}^k \alpha_r^{p_{1, r}}\right)x^{k+1}, \dots, \left(\prod_{r=1}^k \alpha_r^{p_{n-k, r}}\right)x^n\right). \tag{8}
\end{gather}
$$

---
# Part 2
Let $x = (x^1, \dots, x^n) \in \mathbb{R}_+^n$ be arbitrary. Because $x^1, \dots, x^k > 0$, their multiplicative inverses $\alpha_r := (x^r)^{-1} \in \mathbb{R}_+$ ($r \in \{1, \dots, k\}$) define a valid positive scaling vector $\alpha := \bigl((x^1)^{-1}, \dots, (x^k)^{-1}\bigr) \in \mathbb{R}_+^k$. For this choice of $\alpha$:
1. Every primary coordinate reduces to $\alpha_r x^r = (x^r)^{-1} x^r = 1$ ($r \in \{1, \dots, k\}$).
2. Every secondary coordinate ($i \in \{1, \dots, n - k\}$) reduces to:
   $$
   \begin{gather}
   \left(\prod_{r=1}^k \alpha_r^{p_{i, r}}\right) x^{k+i} = \left(\prod_{r=1}^k (x^r)^{-p_{i, r}}\right) x^{k+i} = \frac{x^{k+i}}{(x^1)^{p_{i, 1}} \cdots (x^k)^{p_{i, k}}} =: \Pi_i. \tag{9}
   \end{gather}
   $$
3. The left-hand side of step 8 reduces to:
   $$
   \begin{gather}
   \left(\prod_{r=1}^k \alpha_r^{p_{0, r}}\right) f(x^1, \dots, x^n) = \left(\prod_{r=1}^k (x^r)^{-p_{0, r}}\right) f(x^1, \dots, x^n) = \frac{f(x^1, \dots, x^n)}{(x^1)^{p_{0, 1}} \cdots (x^k)^{p_{0, k}}} =: \Pi. \tag{10}
   \end{gather}
   $$

Substituting step 9 and step 10 into step 8 produces the universal dimensionless reduction valid for all $x \in \mathbb{R}_+^n$:
$$
\begin{gather}
\Pi = f(1, \dots, 1,\; \Pi_1, \dots, \Pi_{n-k}) =: \Phi(\Pi_1, \dots, \Pi_{n-k}). \tag{11}
\end{gather}
$$
In particular, when $n = k$, no $\Pi_i$ variables appear, so step 11 simplifies to $\Pi = f(1, \dots, 1)$, and multiplying by $\prod_{r=1}^k (x^r)^{p_{0, r}}$ yields the explicit monomial power law $f(x^1, \dots, x^k) = f(1, \dots, 1)\prod_{r=1}^k (x^r)^{p_{0, r}}$.

Finally, to verify scaling invariance of $\Pi$ and each $\Pi_i$, let $x \in \mathbb{R}_+^n$ and $\alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k$ be arbitrary, and denote the rescaled state by $\tilde{x} := \bigl(\alpha_1 x^1, \dots, \alpha_k x^k, \phi_1(\alpha)x^{k+1}, \dots, \phi_{n-k}(\alpha)x^n\bigr) \in \mathbb{R}_+^n$. Using $(\alpha_r x^r)^p = \alpha_r^p (x^r)^p$ for all $p \in \mathbb{R}$ (verified from $\ln(\alpha_r x^r) = \ln\alpha_r + \ln x^r$ via [[Proof of the Structural and Analytic Properties of the Natural Logarithm|the properties of the natural logarithm]]) together with step 8 yields:
$$
\begin{gather}
\Pi(\tilde{x}) = \frac{f(\tilde{x})}{\prod_{r=1}^k (\alpha_r x^r)^{p_{0, r}}} = \frac{\left(\prod_{r=1}^k \alpha_r^{p_{0, r}}\right) f(x)}{\left(\prod_{r=1}^k \alpha_r^{p_{0, r}}\right)\prod_{r=1}^k (x^r)^{p_{0, r}}} = \Pi(x), \tag{12}
\end{gather}
$$
and for every $i \in \{1, \dots, n - k\}$:
$$
\begin{gather}
\Pi_i(\tilde{x}) = \frac{\phi_i(\alpha)\,x^{k+i}}{\prod_{r=1}^k (\alpha_r x^r)^{p_{i, r}}} = \frac{\left(\prod_{r=1}^k \alpha_r^{p_{i, r}}\right) x^{k+i}}{\left(\prod_{r=1}^k \alpha_r^{p_{i, r}}\right)\prod_{r=1}^k (x^r)^{p_{i, r}}} = \Pi_i(x). \tag{13}
\end{gather}
$$
Steps 12 and 13 confirm that $\Pi$ and every $\Pi_i$ ($i \in \{1, \dots, n - k\}$) are strictly scaling-invariant (dimensionless of degree $0$ under every scaling $\alpha \in \mathbb{R}_+^k$).
$$\textbf{Q.E.D.}$$