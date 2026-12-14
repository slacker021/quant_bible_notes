---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$, and let $x \in \operatorname{int}(E)$ be an interior point of $E$. Equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]] $\{e_1, \dots, e_m\}$ and $\{\tilde{e}_1, \dots, \tilde{e}_n\}$, respectively. Because $x \in \operatorname{int}(E)$, there exists $r > 0$ with $B(x; r) \subseteq E$ by [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|the definition of an interior point]], so $x \in E \cap E'$ is a limit point of $E$.

---
# Part 1
Let $f_1, f_2 : E \to \mathbb{R}^n$ be differentiable at $x$ and let $\lambda_1, \lambda_2 \in \mathbb{R}$. Because $x \in \operatorname{int}(E)$, the [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation for multivariate mappings]] (Part 2) establishes that $\lambda_1 f_1 + \lambda_2 f_2 : E \to \mathbb{R}^n$ is differentiable at $x$ and satisfies the unique differential equality in $\mathcal{L}(T_x\mathbb{R}^m, \mathbb{R}^n)$:
$$
\begin{gather}
d(\lambda_1 f_1 + \lambda_2 f_2)(x) = \lambda_1\,df_1(x) + \lambda_2\,df_2(x). \tag{1}
\end{gather}
$$
Because $x \in \operatorname{int}(E)$, applying [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation of the multivariate differential]] to $f_1$, $f_2$, and $\lambda_1 f_1 + \lambda_2 f_2$ at $x$ guarantees that all partial derivatives $\partial_i f_1^j(x)$, $\partial_i f_2^j(x)$, and $\partial_i(\lambda_1 f_1^j + \lambda_2 f_2^j)(x)$ ($j \in \{1, \dots, n\}$, $i \in \{1, \dots, m\}$) exist as finite real numbers and that, relative to the standard bases $\{e_1, \dots, e_m\}$ and $\{\tilde{e}_1, \dots, \tilde{e}_n\}$, the matrices of these differentials are the respective $n$-by-$m$ Jacobi matrices:
$$
\begin{gather}
\mathcal{M}\bigl(df_1(x)\bigr) = J_{f_1}(x), \qquad \mathcal{M}\bigl(df_2(x)\bigr) = J_{f_2}(x), \qquad \mathcal{M}\bigl(d(\lambda_1 f_1 + \lambda_2 f_2)(x)\bigr) = J_{\lambda_1 f_1 + \lambda_2 f_2}(x) \in \mathbb{R}^{n, m}. \tag{2}
\end{gather}
$$
Applying [[Proof of Linearity of Matrix Representation|linearity of matrix representation]] (Propositions 1 and 2 from [[Chapter 3 - Matrices|the chapter on matrices]]) to step 1 and substituting step 2 produces the Jacobi matrix equality:
$$
\begin{gather}
J_{\lambda_1 f_1 + \lambda_2 f_2}(x) = \mathcal{M}\bigl(\lambda_1\,df_1(x) + \lambda_2\,df_2(x)\bigr) = \lambda_1 J_{f_1}(x) + \lambda_2 J_{f_2}(x). \tag{3}
\end{gather}
$$
Comparing the $(j, i)$-entry (row $j$, column $i$) of both sides of step 3 via [[Chapter 3 - Matrices|matrix addition and scalar multiplication]] and [[Chapter 2 - The Differential of a Function of Several Variables|The Jacobi Matrix (Jacobian Matrix) of a Mapping]] gives, for every $i \in \{1, \dots, m\}$ and every $j \in \{1, \dots, n\}$:
$$
\begin{gather}
\partial_i\bigl(\lambda_1 f_1^j + \lambda_2 f_2^j\bigr)(x) = \lambda_1\,\partial_i f_1^j(x) + \lambda_2\,\partial_i f_2^j(x). \tag{4}
\end{gather}
$$

---
# Part 2
Let $f, g : E \to \mathbb{R}$ be differentiable at $x$. Because $x \in \operatorname{int}(E)$, the [[Proof of Product and Quotient Rules of Differentiation for Multivariate Scalar Functions|product rule for multivariate scalar functions]] (Part 1) establishes that $f \cdot g : E \to \mathbb{R}$ is differentiable at $x$ with unique differential in $(T_x\mathbb{R}^m)'$:
$$
\begin{gather}
d(f \cdot g)(x) = g(x)\,df(x) + f(x)\,dg(x). \tag{5}
\end{gather}
$$
Applying [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation of the multivariate differential]] (with codomain dimension $1$ and standard basis $\{1\}$ of $\mathbb{R}$) together with [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial-derivative representation of the differential]] at $x \in \operatorname{int}(E)$ ensures that all partial derivatives $\partial_i f(x)$, $\partial_i g(x)$, and $\partial_i(f \cdot g)(x)$ ($i \in \{1, \dots, m\}$) exist in $\mathbb{R}$ and form the $1$-by-$m$ Jacobi row matrices $J_f(x)$, $J_g(x)$, and $J_{f \cdot g}(x)$ representing $df(x)$, $dg(x)$, and $d(f \cdot g)(x)$. Applying [[Proof of Linearity of Matrix Representation|linearity of matrix representation]] to step 5 with scalar coefficients $g(x), f(x) \in \mathbb{R}$ yields:
$$
\begin{gather}
J_{f \cdot g}(x) = g(x)\,J_f(x) + f(x)\,J_g(x) \in \mathbb{R}^{1, m}, \tag{6}
\end{gather}
$$
and comparing the $(1, i)$-entry ($i \in \{1, \dots, m\}$) on both sides of step 6 gives:
$$
\begin{gather}
\partial_i(f \cdot g)(x) = g(x)\,\partial_i f(x) + f(x)\,\partial_i g(x) \qquad \bigl(i \in \{1, \dots, m\}\bigr). \tag{7}
\end{gather}
$$

---
# Part 3
Let $f, g : E \to \mathbb{R}$ be differentiable at $x$ with $g(x) \neq 0$, and define $E_0 := \{y \in E \mid g(y) \neq 0\}$. Because $x \in \operatorname{int}(E)$, the [[Proof of Product and Quotient Rules of Differentiation for Multivariate Scalar Functions|quotient rule for multivariate scalar functions]] (Part 2) guarantees that $x \in \operatorname{int}(E_0)$, that $\frac{f}{g} : E_0 \to \mathbb{R}$ is differentiable at $x$, and that its unique differential satisfies:
$$
\begin{gather}
d\!\left(\frac{f}{g}\right)(x) = \frac{1}{g^2(x)}\bigl(g(x)\,df(x) - f(x)\,dg(x)\bigr) \in (T_x\mathbb{R}^m)'. \tag{8}
\end{gather}
$$
Because $x \in \operatorname{int}(E_0)$ and $E_0 \subseteq E$, there exists an open ball $B(x; r_0) \subseteq E_0 \subseteq E$, so the slice limits defining $\partial_i f(x)$ and $\partial_i g(x)$ coincide on $E$ and $E_0$. Applying [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation of the multivariate differential]] (with codomain dimension $1$) and [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial-derivative representation of the differential]] to $f/g$ at $x \in \operatorname{int}(E_0)$ and to $f, g$ at $x \in \operatorname{int}(E)$ confirms existence of all partial derivatives $\partial_i(f/g)(x)$ ($i \in \{1, \dots, m\}$) and converts step 8, via [[Proof of Linearity of Matrix Representation|linearity of matrix representation]], into the $1$-by-$m$ Jacobi matrix equality:
$$
\begin{gather}
J_{f/g}(x) = \frac{1}{g^2(x)}\bigl(g(x)J_f(x) - f(x)J_g(x)\bigr) \in \mathbb{R}^{1, m}. \tag{9}
\end{gather}
$$
Comparing the $(1, i)$-entry ($i \in \{1, \dots, m\}$) on both sides of step 9 yields:
$$
\begin{gather}
\partial_i\!\left(\frac{f}{g}\right)(x) = \frac{g(x)\,\partial_i f(x) - f(x)\,\partial_i g(x)}{g^2(x)} \qquad \bigl(i \in \{1, \dots, m\}\bigr). \tag{10}
\end{gather}
$$
$$\textbf{Q.E.D.}$$