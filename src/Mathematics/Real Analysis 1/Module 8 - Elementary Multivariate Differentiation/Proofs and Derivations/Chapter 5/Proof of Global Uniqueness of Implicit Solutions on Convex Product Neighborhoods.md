---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $U \subseteq \mathbb{R}^{m+n} \cong \mathbb{R}^m \times \mathbb{R}^n$ be an open neighborhood of $(x_0, y_0) \in \mathbb{R}^m \times \mathbb{R}^n$, and let $F = (F^1, \dots, F^n) \in C^1(U, \mathbb{R}^n)$ satisfy $\det F'_y(x_0, y_0) \neq 0$. Suppose $I = W_x \times V_y \subseteq U$ is a product neighborhood of $(x_0, y_0)$ such that $V_y \subseteq \mathbb{R}^n$ is open and convex, and the row-perturbed $y$-Jacobi matrix $\widetilde{F}'_y(P_1, \dots, P_n) = \bigl(\frac{\partial F^i}{\partial y^j}(\xi_i, \eta_i)\bigr)_{i,j=1}^n \in \mathbb{R}^{n,n}$ satisfies $\det \widetilde{F}'_y(P_1, \dots, P_n) \neq 0$ for all $P_1, \dots, P_n \in I$ (a condition realized on a sufficiently small open product box around $(x_0, y_0)$ by [[Proof of Row-Perturbed Jacobian Invertibility|row-perturbed Jacobian invertibility]]). Equip $\mathbb{R}^m$, $\mathbb{R}^n$, and $\mathbb{R}^{m+n}$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]] and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean norms]] $\|\cdot\|_2$.

Fix an arbitrary $x \in W_x$, and suppose that two points $y_1, y_2 \in V_y$ satisfy:
$$
\begin{gather}
F(x, y_1) = 0 \qquad \text{and} \qquad F(x, y_2) = 0. \tag{1}
\end{gather}
$$
Assume for contradiction that $y_1 \neq y_2$, so that the displacement vector $h := y_2 - y_1 \in \mathbb{R}^n$ is non-zero ($h \neq 0$).

Because $V_y \subseteq \mathbb{R}^n$ is open and convex, $\operatorname{int}(V_y) = V_y$, and the entire closed line segment connecting $y_1$ and $y_2$,
$$
\begin{gather}
[y_1, y_2] := \{(1 - t)y_1 + t y_2 \mid t \in [0, 1]\} = \{y_1 + t h \mid t \in [0, 1]\}, \tag{2}
\end{gather}
$$
is contained in $V_y = \operatorname{int}(V_y)$ (in particular, the open interior segment $(y_1, y_2) := \{y_1 + t h \mid t \in (0, 1)\}$ satisfies $(y_1, y_2) \subseteq \operatorname{int}(V_y)$). Consequently, $\{x\} \times [y_1, y_2] \subseteq W_x \times V_y = I \subseteq U$.

For each component index $i \in \{1, \dots, n\}$, define the $x$-slice function $g_i : V_y \to \mathbb{R}$ by:
$$
\begin{gather}
g_i(y) := F^i(x, y) \qquad (y \in V_y). \tag{3}
\end{gather}
$$
For every $y \in V_y$, the point $(x, y)$ lies in $I \subseteq U$. Because $F = (F^1, \dots, F^n) \in C^1(U, \mathbb{R}^n)$, every coordinate function $F^i$ [[Chapter 4 - The Basic Facts of Multivariate Differentiation|belongs to]] $C^1(U, \mathbb{R})$, so each partial derivative $\frac{\partial F^i}{\partial y^j}$ ($j \in \{1, \dots, n\}$) exists and is continuous on $U$. Because $V_y$ is open in $\mathbb{R}^n$ and the embedding $\iota_x : V_y \to U$ given by $\iota_x(y) := (x, y)$ is continuous by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity in $\mathbb{R}^n$]], Part 3 of the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]] guarantees that for every $j \in \{1, \dots, n\}$ the partial derivative $\frac{\partial g_i}{\partial y^j}(y) = \frac{\partial F^i}{\partial y^j}(x, y)$ exists everywhere on $V_y$ and is continuous on $V_y$. Applying Part 1 of the [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous-partial-derivatives differentiability criterion]] establishes that $g_i$ is differentiable everywhere on $V_y$ (and hence continuous on $V_y$ since [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability implies continuity]]).

Because $h = y_2 - y_1 \neq 0$, $[y_1, y_2] \subseteq V_y$ by step 2, $(y_1, y_2) \subseteq \operatorname{int}(V_y)$, and $g_i$ in step 3 is continuous on $[y_1, y_2]$ and differentiable on $(y_1, y_2)$, all hypotheses of the [[Proof of the Multivariate Mean-Value Theorem|Multivariate Mean-Value Theorem]] hold for $g_i$ on $[y_1, y_2]$. Hence, for each $i \in \{1, \dots, n\}$, there exists an intermediate scalar $\theta_i \in (0, 1)$ such that, setting $\eta_i := y_1 + \theta_i h \in (y_1, y_2) \subset V_y$ and $P_i := (x, \eta_i) \in I$:
$$
\begin{gather}
0 = F^i(x, y_2) - F^i(x, y_1) = g_i(y_2) - g_i(y_1) = \sum_{j=1}^n \frac{\partial g_i}{\partial y^j}(\eta_i)\,(y_2^j - y_1^j) = \sum_{j=1}^n \frac{\partial F^i}{\partial y^j}(x, \eta_i)\,h^j, \tag{4}
\end{gather}
$$
where the first equality uses step 1.

Viewing $h = (h^1, \dots, h^n)^{\mathrm{t}} \in \mathbb{R}^{n, 1}$ as a column vector, the [[Chapter 3 - Matrices|definition of matrix multiplication]] and the [[Proof of Entry of a Matrix Product as Row-Times-Column|row-times-column formula]] allow the $n$ scalar equations in step 4 ($i = 1, \dots, n$) to be assembled into the single homogeneous matrix equation:
$$
\begin{gather}
\widetilde{F}'_y(P_1, \dots, P_n)\,h = 0 \in \mathbb{R}^{n, 1}. \tag{5}
\end{gather}
$$
Because $P_1, \dots, P_n \in I$, the hypothesis on $I$ yields $\det \widetilde{F}'_y(P_1, \dots, P_n) \neq 0$. By the [[Proof of Invertibility Criterion and Inverse Determinant Identity|determinant invertibility criterion]] ([[Chapter 3 - Determinants|determinants]], [[Chapter 4 - Invertibility and Isomorphisms|isomorphisms]]), the square matrix $\widetilde{F}'_y(P_1, \dots, P_n)$ is invertible with inverse $B := \bigl[\widetilde{F}'_y(P_1, \dots, P_n)\bigr]^{-1} \in \mathbb{R}^{n, n}$. Left-multiplying step 5 by $B$ and using [[Proof of Algebraic Properties of Matrix Multiplication|associativity of matrix multiplication]] alongside Proposition 1 and the [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|identity-matrix property]] gives:
$$
\begin{gather}
h = I_n h = \Bigl(B\,\widetilde{F}'_y(P_1, \dots, P_n)\Bigr)h = B\Bigl(\widetilde{F}'_y(P_1, \dots, P_n)\,h\Bigr) = B\,0 = 0, \tag{6}
\end{gather}
$$
contradicting the assumption $h = y_2 - y_1 \neq 0$. Therefore $y_1 = y_2$, proving that $F(x, y) = 0$ admits at most one solution $y \in V_y$ for every $x \in W_x$.
$$\textbf{Q.E.D.}$$
