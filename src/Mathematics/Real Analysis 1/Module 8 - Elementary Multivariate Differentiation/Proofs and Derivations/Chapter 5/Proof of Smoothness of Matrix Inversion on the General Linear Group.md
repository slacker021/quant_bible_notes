---
dg-publish: true
---
Let $n \in \mathbb{N}$, identify the matrix space $\mathbb{R}^{n, n}$ with $\mathbb{R}^{n^2}$ via its $n^2$ entries $(A_{j,k})_{1 \le j, k \le n}$ relative to the [[Chapter 3 - Matrices|standard matrix basis]] $\{E_{r,s} \mid r, s \in \{1, \dots, n\}\}$ (where $(E_{r,s})_{j,k} := \delta_{j,r}\delta_{k,s}$, as in [[Chapter 1 - The Linear Structure on R^m|the linear structure on $\mathbb{R}^m$]]), and define the real general linear group by:
$$
\begin{gather}
\mathrm{GL}_n(\mathbb{R}) := \{A \in \mathbb{R}^{n, n} \mid \det A \neq 0\}. \tag{1}
\end{gather}
$$

---
# Part 1
Consider the determinant function $\det : \mathbb{R}^{n, n} \cong \mathbb{R}^{n^2} \to \mathbb{R}$. By [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|the Leibniz permutation expansion formula for the matrix determinant]] (from [[Chapter 3 - Determinants|the determinants chapter]]), for every $A \in \mathbb{R}^{n, n}$:
$$
\begin{gather}
\det A = \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\,A_{j_1, 1} \cdots A_{j_n, n}. \tag{2}
\end{gather}
$$
Because the identity mapping on $\mathbb{R}^{n^2}$ is continuous, [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity in $\mathbb{R}^n$]] guarantees that every entry coordinate projection $A \mapsto A_{j, k}$ is continuous on $\mathbb{R}^{n^2}$. Consequently, the finite linear combination of finite products in step 2 is continuous everywhere on $\mathbb{R}^{n^2}$ by [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings in $\mathbb{R}^m$]].

Moreover, by [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|the topological classification of Euclidean balls, exteriors, and spheres]] (case $r = 0$ with $m = 1$ and $a = 0$), the punctured line $\mathbb{R} \setminus \{0\}$ is open in $\mathbb{R}$. By step 1, $\mathrm{GL}_n(\mathbb{R})$ is precisely the preimage:
$$
\begin{gather}
\mathrm{GL}_n(\mathbb{R}) = \det^{-1}(\mathbb{R} \setminus \{0\}) \subseteq \mathbb{R}^{n, n}. \tag{3}
\end{gather}
$$
Applying [[Proof of the Topological Open-Preimage Characterization of Continuity|the topological open-preimage characterization of continuity]] to the continuous mapping $\det : \mathbb{R}^{n^2} \to \mathbb{R}$ in step 3 establishes that $\mathrm{GL}_n(\mathbb{R})$ is an open subset of $\mathbb{R}^{n, n} \cong \mathbb{R}^{n^2}$.

---
# Part 2
For every $A \in \mathrm{GL}_n(\mathbb{R})$, $\det A \neq 0$, so [[Proof of Invertibility Criterion and Inverse Determinant Identity|the invertibility criterion and inverse determinant identity]] guarantees that $A$ is invertible with $\det(A^{-1}) = (\det A)^{-1} \neq 0$, whence $\operatorname{Inv}(A) := A^{-1} \in \mathrm{GL}_n(\mathbb{R})$.

Verify the adjugate formula across both dimension regimes:
- **Case $n = 1$:** Here $A = (A_{1, 1}) \in \mathbb{R}^{1, 1}$ has $\det A = A_{1, 1} \neq 0$ and [[Proof of Cofactor Expansion, Classical Adjugate Identity, and Cramers Rule|$\operatorname{adj}(A) = (1)$]]. Since $(A_{1, 1})(1/A_{1, 1}) = (1/A_{1, 1})(A_{1, 1}) = I_1$, [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|uniqueness of the matrix inverse]] gives $\operatorname{Inv}(A) = A^{-1} = (1/A_{1, 1}) = \frac{1}{\det A}\operatorname{adj}(A)$.
- **Case $n \ge 2$:** For each $k, j \in \{1, \dots, n\}$, denote by $A^{(k, j)} := M_{k, j}(A) \in \mathbb{R}^{n-1, n-1}$ the submatrix obtained by deleting row $k$ and column $j$ of $A$, with $(k, j)$-cofactor $C_{k, j}(A) = (-1)^{k+j}\det A^{(k, j)} = (-1)^{j+k}\det A^{(k, j)}$. By [[Proof of Cofactor Expansion, Classical Adjugate Identity, and Cramers Rule|the classical adjugate identity]], the classical adjugate $\operatorname{adj}(A) \in \mathbb{R}^{n, n}$ with $(\operatorname{adj}(A))_{j, k} = C_{k, j}(A)$ satisfies:
  $$
  \begin{gather}
  A\,\operatorname{adj}(A) = \operatorname{adj}(A)\,A = (\det A)I_n. \tag{4}
  \end{gather}
  $$
  Dividing step 4 by $\det A \neq 0$ gives $A\bigl(\frac{1}{\det A}\operatorname{adj}(A)\bigr) = \bigl(\frac{1}{\det A}\operatorname{adj}(A)\bigr)A = I_n$. By [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|uniqueness of the matrix inverse]], $\operatorname{Inv}(A) = A^{-1} = \frac{1}{\det A}\operatorname{adj}(A)$, whose $(j, k)$-entry ($j, k \in \{1, \dots, n\}$) is:
  $$
  \begin{gather}
  (A^{-1})_{j, k} = \frac{(-1)^{j+k}\det A^{(k, j)}}{\det A}. \tag{5}
  \end{gather}
  $$

Next establish by [[Proof that Induction Works|induction on $p \in \mathbb{N}$]] that for any $d \in \mathbb{N}$ and any open set $G \subseteq \mathbb{R}^d$, [[Chapter 4 - The Basic Facts of Multivariate Differentiation|the class $C^p(G, \mathbb{R})$]] is closed under linear combinations, products, and quotients with non-vanishing denominators on $G$:
- **Base Case ($p = 1$):** Let $f, g \in C^1(G, \mathbb{R})$ and $\alpha, \beta \in \mathbb{R}$. Because $G$ is open, every first partial derivative $\partial_i f, \partial_i g$ ($i \in \{1, \dots, d\}$) exists and is continuous on $G$, so [[Proof of Continuous Partial Derivatives Imply Differentiability|continuity of partial derivatives]] implies $f$ and $g$ are differentiable everywhere on $G$. By [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the coordinate partial-derivative rules for linear combinations, products, and quotients]], $\alpha f + \beta g$ and $fg$ (and $f/g$ whenever $g(z) \neq 0$ for all $z \in G$) possess all first partial derivatives on $G$:
  $$
  \begin{gather}
  \partial_i(\alpha f + \beta g) = \alpha\,\partial_i f + \beta\,\partial_i g, \qquad \partial_i(f g) = g\,\partial_i f + f\,\partial_i g, \qquad \partial_i\!\left(\frac{f}{g}\right) = \frac{g\,\partial_i f - f\,\partial_i g}{g^2}. \tag{6}
  \end{gather}
  $$
  By [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings in $\mathbb{R}^m$]], every right-hand expression in step 6 is continuous on $G$, placing $\alpha f + \beta g, fg, f/g \in C^1(G, \mathbb{R})$.
- **Inductive Step ($p \to p + 1$):** Assume the closure statement holds at order $p \ge 1$, and let $f, g \in C^{p+1}(G, \mathbb{R})$. Then $f, g \in C^p(G, \mathbb{R})$ and $\partial_i f, \partial_i g \in C^p(G, \mathbb{R})$ for every $i \in \{1, \dots, d\}$. By the base case, every first partial derivative of $\alpha f + \beta g$, $fg$, and (when $g \neq 0$ on $G$) $f/g$ satisfies step 6, hence is a linear combination, product, or quotient (with $g^2 \neq 0$ on $G$) of functions in $C^p(G, \mathbb{R})$. By the induction hypothesis at order $p$, each such first partial derivative belongs to $C^p(G, \mathbb{R})$. Because every partial derivative of order $r \in \{2, \dots, p + 1\}$ is a partial derivative of order $r - 1 \le p$ of some first partial derivative, it exists and is continuous on $G$, whence $\alpha f + \beta g, fg, f/g \in C^{p+1}(G, \mathbb{R})$.

By [[Proof that Induction Works|mathematical induction]], $C^p(G, \mathbb{R})$—and hence $C^\infty(G, \mathbb{R}) = \bigcap_{p=1}^\infty C^p(G, \mathbb{R})$—is closed under linear combinations, products, and non-vanishing quotients.

Specialize to $G := \mathrm{GL}_n(\mathbb{R}) \subseteq \mathbb{R}^{n^2}$, which is open by Part 1. Every constant function on $\mathrm{GL}_n(\mathbb{R})$ and every coordinate projection $\pi_{r,s}(A) := A_{r,s}$ is [[Proof of Coordinate Projection Differentials and 1-Form Expansion|differentiable on $\mathrm{GL}_n(\mathbb{R})$]] with constant partial derivatives $0$ and $\delta_{(r,s), (j,k)}$, and therefore belongs to $C^\infty(\mathrm{GL}_n(\mathbb{R}), \mathbb{R})$. Consequently, the polynomial $\det A$ in step 2 belongs to $C^\infty(\mathrm{GL}_n(\mathbb{R}), \mathbb{R})$, as do the constant $1$ (when $n = 1$) and the polynomials $(-1)^{j+k}\det A^{(k,j)}$ (when $n \ge 2$). Because $\det A \neq 0$ everywhere on $\mathrm{GL}_n(\mathbb{R})$, the quotient representation in step 5 places every entry function $A \mapsto (A^{-1})_{j,k}$ in $C^\infty(\mathrm{GL}_n(\mathbb{R}), \mathbb{R})$. By [[Chapter 4 - The Basic Facts of Multivariate Differentiation|the characterization of higher-order partial derivatives and smoothness classes $C^k(G, \mathbb{R})$]], $\operatorname{Inv} \in C^\infty\bigl(\mathrm{GL}_n(\mathbb{R}), \mathbb{R}^{n,n}\bigr)$.

---
# Part 3
Because $\mathrm{GL}_n(\mathbb{R})$ is open in $\mathbb{R}^{n, n} \cong \mathbb{R}^{n^2}$ and $\operatorname{Inv} \in C^\infty\bigl(\mathrm{GL}_n(\mathbb{R}), \mathbb{R}^{n, n}\bigr) \subseteq C^1\bigl(\mathrm{GL}_n(\mathbb{R}), \mathbb{R}^{n, n}\bigr)$ by Parts 1 and 2, [[Proof of Continuous Partial Derivatives Imply Differentiability|the differentiability of $C^1$ mappings]] ensures that $\operatorname{Inv}$ is differentiable at every $A \in \mathrm{GL}_n(\mathbb{R})$.

Fix an arbitrary $A \in \mathrm{GL}_n(\mathbb{R})$ and coordinate indices $r, s \in \{1, \dots, n\}$. For all $M \in \mathrm{GL}_n(\mathbb{R})$ and all $i, k \in \{1, \dots, n\}$, the defining inverse relation $M \cdot \operatorname{Inv}(M) = I_n$ [[Chapter 3 - Matrices|reads entrywise]]:
$$
\begin{gather}
\sum_{\ell=1}^n M_{i, \ell}\,(M^{-1})_{\ell, k} = \delta_{i, k}. \tag{7}
\end{gather}
$$
Every coordinate function $M \mapsto M_{i, \ell}$ and every inverse entry $M \mapsto (M^{-1})_{\ell, k}$ is differentiable on $\mathrm{GL}_n(\mathbb{R})$, with $\frac{\partial M_{i,\ell}}{\partial M_{r,s}} = \delta_{i,r}\delta_{\ell,s}$. Differentiating both sides of step 7 with respect to $M_{r,s}$ at $M = A$ via [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the coordinate partial-derivative rules for linear combinations and products]] (with the constant right-hand side $\delta_{i,k}$ having derivative $0$) gives:
$$
\begin{gather}
\sum_{\ell=1}^n \delta_{i,r}\delta_{\ell,s}\,(A^{-1})_{\ell,k} + \sum_{\ell=1}^n A_{i,\ell}\,\frac{\partial (A^{-1})_{\ell,k}}{\partial A_{r,s}} = 0. \tag{8}
\end{gather}
$$
Since $(E_{r,s})_{i,s} = \delta_{i,r}$ and $(E_{r,s})_{i,\ell} = 0$ for $\ell \neq s$, the first sum in step 8 reduces to $\delta_{i,r}(A^{-1})_{s,k} = (E_{r,s} A^{-1})_{i,k}$, while the second sum equals $\bigl(A\,\frac{\partial (A^{-1})}{\partial A_{r,s}}\bigr)_{i,k}$, where $\frac{\partial (A^{-1})}{\partial A_{r,s}} \in \mathbb{R}^{n,n}$ denotes the matrix with $(j,k)$-entry $\frac{\partial (A^{-1})_{j,k}}{\partial A_{r,s}}$. Because step 8 holds for all $i, k \in \{1, \dots, n\}$, it yields the matrix equation:
$$
\begin{gather}
E_{r,s} A^{-1} + A\,\frac{\partial (A^{-1})}{\partial A_{r,s}} = 0. \tag{9}
\end{gather}
$$
Subtracting $E_{r,s} A^{-1}$ and left-multiplying step 9 by $A^{-1}$ (using [[Proof of Algebraic Properties of Matrix Multiplication|the algebraic properties of matrix multiplication]] and [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|the algebraic laws of square-matrix inverses]]) produces:
$$
\begin{gather}
\frac{\partial (A^{-1})}{\partial A_{r,s}} = -A^{-1} E_{r,s} A^{-1}, \tag{10}
\end{gather}
$$
whose $(j, k)$-entry for any $j, k \in \{1, \dots, n\}$ is:
$$
\begin{gather}
\frac{\partial (A^{-1})_{j,k}}{\partial A_{r,s}} = -\sum_{u=1}^n \sum_{v=1}^n (A^{-1})_{j,u}\,(E_{r,s})_{u,v}\,(A^{-1})_{v,k} = -(A^{-1})_{j,r}(A^{-1})_{s,k}. \tag{11}
\end{gather}
$$

Finally, let $H = \sum_{r,s=1}^n H_{r,s} E_{r,s} \in T_A\mathbb{R}^{n,n} \cong \mathbb{R}^{n,n}$ be an arbitrary matrix increment. Because $\operatorname{Inv}$ is differentiable at $A \in \operatorname{int}(\mathrm{GL}_n(\mathbb{R})) = \mathrm{GL}_n(\mathbb{R})$, [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability in $\mathbb{R}^n$]] and [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] apply to every coordinate entry $(A^{-1})_{j,k}$ ($j, k \in \{1, \dots, n\}$), yielding via step 10, step 11, and linearity of matrix multiplication:
$$
\begin{align}
\bigl(d(\operatorname{Inv})(A)H\bigr)_{j,k} &= \sum_{r=1}^n \sum_{s=1}^n \frac{\partial (A^{-1})_{j,k}}{\partial A_{r,s}}\,H_{r,s} \nonumber \\[2mm]
&= \sum_{r=1}^n \sum_{s=1}^n \bigl(-A^{-1} E_{r,s} A^{-1}\bigr)_{j,k}\,H_{r,s} \nonumber \\[2mm]
&= \left(-A^{-1}\!\left(\sum_{r=1}^n \sum_{s=1}^n H_{r,s} E_{r,s}\right)\!A^{-1}\right)_{j,k} = \bigl(-A^{-1} H A^{-1}\bigr)_{j,k}. \tag{12}
\end{align}
$$
Because step 12 holds for all $j, k \in \{1, \dots, n\}$, it establishes $d(\operatorname{Inv})(A)H = -A^{-1} H A^{-1}$.
$$\textbf{Q.E.D.}$$
