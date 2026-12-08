---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a subset, and let $x_0 \in \operatorname{int}(E)$ be an interior point of $E$. Because $x_0 \in \operatorname{int}(E)$ is an [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|interior point]], there exists $\rho > 0$ such that $B(x_0; \rho) \subseteq E$.

---
# Proposition 1
Assume that $f : E \to \mathbb{R}$ is differentiable at $x_0$ and satisfies $f(x_0) \neq 0$. Since [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability implies continuity]], $f$ is [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous]] at $x_0$. Because $f(x_0) \neq 0$, the [[Proof of the Local Properties of Continuous Mappings in R^m|local sign-preservation property of continuous mappings]] guarantees the existence of $\delta > 0$ such that $f$ preserves the strict sign of $f(x_0)$ (and hence satisfies $f(x) \neq 0$) for all $x \in E \cap B(x_0; \delta)$. Setting $r := \min(\rho, \delta) > 0$ ensures that:
$$
\begin{gather}
B(x_0; r) \subseteq E \qquad \text{and} \qquad f\bigl(B(x_0; r)\bigr) \subseteq \mathbb{R} \setminus \{0\}. \tag{1}
\end{gather}
$$

Define $\phi : \mathbb{R} \setminus \{0\} \to \mathbb{R}$ by $\phi(u) := \ln|u|$. Note that $\mathbb{R} \setminus \{0\} = (-\infty, 0) \cup (0, \infty)$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open]] in $\mathbb{R}$:
- **Case 1 ($u > 0$):** On the open interval $(0, \infty)$, $\phi(u) = \ln u$, so the [[Proof of the Structural and Analytic Properties of the Natural Logarithm|derivative of the natural logarithm]] gives differentiability of $\phi$ at $u$ with $\phi'(u) = \frac{1}{u}$.
- **Case 2 ($u < 0$):** On the open interval $(-\infty, 0)$, $\phi(u) = \ln(-u) = (\ln \circ \sigma)(u)$, where $\sigma(u) := -u \in (0, \infty)$ has $\sigma'(u) = -1$. Applying the [[Proof of The Chain Rule|chain rule]] together with the [[Proof of the Structural and Analytic Properties of the Natural Logarithm|derivative of the natural logarithm]] yields differentiability of $\phi$ at $u$ with $\phi'(u) = \frac{1}{-u} \cdot (-1) = \frac{1}{u}$.

By the [[Proof of the Equivalence of Differentiability and Derivative Existence|equivalence of differentiability and derivative existence]], $\phi$ is differentiable at $y_0 := f(x_0) \in \operatorname{int}(\mathbb{R} \setminus \{0\})$ with differential $d\phi\bigl(f(x_0)\bigr)t = \frac{1}{f(x_0)} t$ for all $t \in T_{y_0}\mathbb{R} \cong \mathbb{R}$.

Let $X := B(x_0; r)$, which is [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|open in $\mathbb{R}^m$]], so $x_0 \in \operatorname{int}(X)$. Because $X - x_0 = B(0; r) \subseteq E - x_0$, the restriction $f|_X : X \to \mathbb{R} \setminus \{0\}$ inherits differentiability at $x_0$ with the [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|identical differential]] $d(f|_X)(x_0) = df(x_0)$. Applying the [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|multivariate chain rule]] to $\ln|f| = \phi \circ (f|_X)$ at $x_0 \in \operatorname{int}(X)$ with $f(x_0) \in \operatorname{int}(\mathbb{R} \setminus \{0\})$ shows that $\ln|f| : B(x_0; r) \to \mathbb{R}$ is differentiable at $x_0$ and satisfies:
$$
\begin{gather}
d\bigl(\ln|f|\bigr)(x_0) = d\phi\bigl(f(x_0)\bigr) \circ df(x_0) = \frac{1}{f(x_0)}\,df(x_0). \tag{2}
\end{gather}
$$

---
# Proposition 2
Let $p, q \in \mathbb{N}_0$ satisfy $p + q \ge 1$, and let $f_1, \dots, f_p, g_1, \dots, g_q : E \to \mathbb{R}$ be differentiable at $x_0$ with $f_r(x_0) \neq 0$ ($1 \le r \le p$) and $g_s(x_0) \neq 0$ ($1 \le s \le q$). Applying Part 1 (step 1) to each function $f_r$ and $g_s$ furnishes positive radii $r_{f, r} > 0$ ($1 \le r \le p$) and $r_{g, s} > 0$ ($1 \le s \le q$) such that $B(x_0; r_{f, r}) \subseteq E$, $B(x_0; r_{g, s}) \subseteq E$, and each factor is non-zero on its respective ball. Defining the finite minimum
$$
\begin{gather}
r_0 := \min\bigl(\{r_{f, r} \mid 1 \le r \le p\} \cup \{r_{g, s} \mid 1 \le s \le q\}\bigr) > 0 \tag{3}
\end{gather}
$$
(well-defined since $p + q \ge 1$) guarantees $B(x_0; r_0) \subseteq E$ and $f_r(x) \neq 0$, $g_s(x) \neq 0$ for all $x \in B(x_0; r_0)$ and all indices $r, s$.

Set $P(x) := \prod_{r=1}^p f_r(x)$ and $Q(x) := \prod_{s=1}^q g_s(x)$ on $B(x_0; r_0)$, adopting the convention that an empty product equals $1$ and an empty sum equals $0$ whenever $p = 0$ or $q = 0$. When $p \ge 1$, the [[Proof of Finite-Product Differential Rule for Multivariate Scalar Functions|finite-product differential rule]] establishes differentiability of $P$ at $x_0 \in \operatorname{int}\bigl(B(x_0; r_0)\bigr)$; when $p = 0$, $P \equiv 1$ is constant and hence differentiable at $x_0$ with $dP(x_0) = 0$. By the identical reasoning for $Q$, $Q$ is differentiable at $x_0$ and $Q(x) \neq 0$ for all $x \in B(x_0; r_0)$. Applying the [[Proof of Product and Quotient Rules of Differentiation for Multivariate Scalar Functions|quotient rule for multivariate scalar functions]] to $F := P / Q$ on $B(x_0; r_0)$ establishes that $F : B(x_0; r_0) \to \mathbb{R}$ is differentiable at $x_0$ with $F(x_0) = P(x_0) / Q(x_0) \neq 0$.

Applying step 2 of Part 1 to $F$ on $B(x_0; r_0)$ gives $d(\ln|F|)(x_0) = \frac{1}{F(x_0)}\,dF(x_0)$. On the other hand, using $|ab| = |a|\,|b|$, $|a/b| = |a|/|b|$ for non-zero reals, and the [[Proof of the Structural and Analytic Properties of the Natural Logarithm|logarithmic homomorphism identities]], for every $x \in B(x_0; r_0)$:
$$
\begin{gather}
\ln|F(x)| = \ln\!\left(\frac{\prod_{r=1}^p |f_r(x)|}{\prod_{s=1}^q |g_s(x)|}\right) = \sum_{r=1}^p \ln|f_r(x)| - \sum_{s=1}^q \ln|g_s(x)|. \tag{4}
\end{gather}
$$
Each summand $\ln|f_r|$ and $\ln|g_s|$ is differentiable at $x_0 \in \operatorname{int}\bigl(B(x_0; r_0)\bigr)$ by Part 1. Applying [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation]] iteratively over the $p + q$ terms of step 4 and substituting step 2 for each term gives:
$$
\begin{gather}
\frac{dF(x_0)}{F(x_0)} = d\bigl(\ln|F|\bigr)(x_0) = \sum_{r=1}^p d\bigl(\ln|f_r|\bigr)(x_0) - \sum_{s=1}^q d\bigl(\ln|g_s|\bigr)(x_0) = \sum_{r=1}^p \frac{df_r(x_0)}{f_r(x_0)} - \sum_{s=1}^q \frac{dg_s(x_0)}{g_s(x_0)}. \tag{5}
\end{gather}
$$

---
# Proposition 3
For all $h \in B(0; r_0) \subset T_{x_0}\mathbb{R}^m$, [[Chapter 2 - The Differential of a Function of Several Variables|Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping]] for $F$, $f_r$, and $g_s$ at $x_0$ provides remainder functions $\alpha_F(x_0; h)$, $\alpha_{f_r}(x_0; h)$, and $\alpha_{g_s}(x_0; h)$—all equal to $o(\|h\|_2)$ over $\mathcal{B}_{B(0; r_0)}(0)$—satisfying:
$$
\begin{gather}
F(x_0 + h) - F(x_0) = dF(x_0)h + \alpha_F(x_0; h), \qquad f_r(x_0 + h) - f_r(x_0) = df_r(x_0)h + \alpha_{f_r}(x_0; h), \qquad g_s(x_0 + h) - g_s(x_0) = dg_s(x_0)h + \alpha_{g_s}(x_0; h). \tag{6}
\end{gather}
$$
Dividing the equations in step 6 by $F(x_0) \neq 0$, $f_r(x_0) \neq 0$, and $g_s(x_0) \neq 0$, respectively, defines the relative remainders $\eta_F(h) := \frac{\alpha_F(x_0; h)}{F(x_0)}$, $\eta_{f_r}(h) := \frac{\alpha_{f_r}(x_0; h)}{f_r(x_0)}$, and $\eta_{g_s}(h) := \frac{\alpha_{g_s}(x_0; h)}{g_s(x_0)}$ (each $o(\|h\|_2)$ as $h \to 0$) such that:
$$
\begin{gather}
\delta_F(x_0; h) = \frac{dF(x_0)h}{F(x_0)} + \eta_F(h), \qquad \frac{df_r(x_0)h}{f_r(x_0)} = \delta_{f_r}(x_0; h) - \eta_{f_r}(h), \qquad \frac{dg_s(x_0)h}{g_s(x_0)} = \delta_{g_s}(x_0; h) - \eta_{g_s}(h). \tag{7}
\end{gather}
$$
Evaluating the operator equality of step 5 on $h$ and substituting into step 7 produces both exact relative-increment representations:
$$
\begin{align}
\delta_F(x_0; h) &= \sum_{r=1}^p \frac{df_r(x_0)h}{f_r(x_0)} - \sum_{s=1}^q \frac{dg_s(x_0)h}{g_s(x_0)} + \eta_F(h) \nonumber \\[2mm]
&= \sum_{r=1}^p \delta_{f_r}(x_0; h) - \sum_{s=1}^q \delta_{g_s}(x_0; h) + R(h), \qquad R(h) := \eta_F(h) - \sum_{r=1}^p \eta_{f_r}(h) + \sum_{s=1}^q \eta_{g_s}(h). \tag{8}
\end{align}
$$
Because a finite linear combination of $o(\|h\|_2)$ functions is $o(\|h\|_2)$ as $h \to 0$ (verified via the $\varepsilon$-formulation of [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]] and downward directedness of $\mathcal{B}_{B(0; r_0)}(0)$), both $\eta_F(h) = o(\|h\|_2)$ and $R(h) = o(\|h\|_2)$ as $h \to 0$, establishing the signed expansion of Part 3.

Finally, applying the [[Proof of the Generalized Triangle Inequality for Finite Sums in Normed Spaces|generalized triangle inequality]] in $(\mathbb{R}, |\cdot|)$ to the first and second lines of step 8 yields:
$$
\begin{gather}
\bigl|\delta_F(x_0; h)\bigr| \le \sum_{r=1}^p \left|\frac{df_r(x_0)h}{f_r(x_0)}\right| + \sum_{s=1}^q \left|\frac{dg_s(x_0)h}{g_s(x_0)}\right| + \bigl|\eta_F(h)\bigr| \tag{9}
\end{gather}
$$
and
$$
\begin{gather}
\bigl|\delta_F(x_0; h)\bigr| \le \sum_{r=1}^p \bigl|\delta_{f_r}(x_0; h)\bigr| + \sum_{s=1}^q \bigl|\delta_{g_s}(x_0; h)\bigr| + |R(h)|, \tag{10}
\end{gather}
$$
where $|\eta_F(h)| = o(\|h\|_2)$ and $|R(h)| = o(\|h\|_2)$ as $h \to 0$. Moreover, applying the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|Reverse Triangle Inequality]] to each term in step 7 shows that the difference between the two finite sums in step 9 and step 10 is bounded by $\sum_{r=1}^p |\eta_{f_r}(h)| + \sum_{s=1}^q |\eta_{g_s}(h)| = o(\|h\|_2)$, establishing the asymptotic equivalence of both first-order absolute relative-error upper bounds.
$$\textbf{Q.E.D.}$$