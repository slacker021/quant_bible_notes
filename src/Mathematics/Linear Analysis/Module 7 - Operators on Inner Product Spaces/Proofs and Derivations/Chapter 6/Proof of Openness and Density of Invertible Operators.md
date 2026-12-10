---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$, and let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle_V$, and induced norm $\|\cdot\|_V$. Recall that $d(A, B) := \|A - B\|_{\mathrm{op}}$ defines a [[Proof of Norm Axioms and Metric Structure of the Operator Norm|metric on $\mathcal{L}(V)$]]. Taking $V = \mathbb{R}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]], the invertible operator $S(x_1, x_2) := (2x_1, x_2)$ satisfies $\|S^{-1}\|_{\mathrm{op}} = 1$, so every $T \in \mathcal{L}(\mathbb{R}^2)$ with $\|S - T\|_{\mathrm{op}} < 1$ is invertible; for the non-invertible operator $T_0(x_1, x_2) := (x_1, 0)$ and any $\epsilon > 0$, the operator $S_\epsilon(x_1, x_2) := (x_1, \frac{\epsilon}{2} x_2)$ is invertible and satisfies $0 < \|T_0 - S_\epsilon\|_{\mathrm{op}} = \frac{\epsilon}{2} < \epsilon$. This supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all claims simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$, where $I = 0_{\mathcal{L}(V)}$ is invertible. Part 1(a) holds directly because $\|I - T\|_{\mathrm{op}} = 0 < 1$ forces $T = I$. In Part 1(b), $S^{-1} = 0_{\mathcal{L}(V)}$ has norm $\|S^{-1}\|_{\mathrm{op}} = 0$, so $1/\|S^{-1}\|_{\mathrm{op}}$ is undefined; similarly, in Part 2, because $\mathcal{L}(V)$ has only one element, there is no $S \in \mathcal{L}(V)$ with $0 < \|T - S\|_{\mathrm{op}}$. Assume henceforth that $n := \dim V \ge 1$.

---
### Part 1: Openness of the Set of Invertible Operators
#### (a) Invertibility in the Unit Ball Around $I$
Suppose $T \in \mathcal{L}(V)$ satisfies $\|I - T\|_{\mathrm{op}} < 1$. Let $v \in \operatorname{null} T$, so $Tv = 0_V$. Then $(I - T)v = v - Tv = v$. Applying the [[Proof of Alternative Characterizations of the Operator Norm|operator norm inequality]] to $I - T$ gives:
$$
\|v\|_V = \|(I - T)v\|_V \le \|I - T\|_{\mathrm{op}} \|v\|_V.
$$
If $v \neq 0_V$, then $\|v\|_V > 0$ by [[Proof of Elementary Properties of the Induced Norm|positivity of the induced norm]], so dividing both sides by $\|v\|_V$ yields $1 \le \|I - T\|_{\mathrm{op}}$, contradicting $\|I - T\|_{\mathrm{op}} < 1$. Therefore $v = 0_V$, whence $\operatorname{null} T = \{0_V\}$ and $T$ is injective. Because $V$ is finite-dimensional, [[Proof of Injectivity and Surjectivity Equivalence for Operators|injectivity implies surjectivity]], so $T$ is bijective and hence [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertible]].

#### (b) Open Ball Around an Arbitrary Invertible Operator $S$
Suppose $S \in \mathcal{L}(V)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]]. Because $\dim V \ge 1$ and $S^{-1} \in \mathcal{L}(V)$ is invertible, $S^{-1} \neq 0_{\mathcal{L}(V)}$, so $\|S^{-1}\|_{\mathrm{op}} > 0$ by [[Proof of Norm Axioms and Metric Structure of the Operator Norm|positivity of the operator norm]]. Let $T \in \mathcal{L}(V)$ satisfy:
$$
\begin{gather}
\|S - T\|_{\mathrm{op}} < \frac{1}{\|S^{-1}\|_{\mathrm{op}}}. \tag{1}
\end{gather}
$$
Observe that $I - S^{-1} T = S^{-1} S - S^{-1} T = S^{-1}(S - T)$. Applying [[Proof of Adjoint Isometry, Submultiplicativity, and the C-Star Identity|submultiplicativity]] and step 1 gives:
$$
\|I - S^{-1} T\|_{\mathrm{op}} = \|S^{-1}(S - T)\|_{\mathrm{op}} \le \|S^{-1}\|_{\mathrm{op}} \|S - T\|_{\mathrm{op}} < \|S^{-1}\|_{\mathrm{op}} \cdot \frac{1}{\|S^{-1}\|_{\mathrm{op}}} = 1.
$$
By Part 1(a) applied to $S^{-1} T \in \mathcal{L}(V)$, the operator $S^{-1} T$ is invertible. Because $T = S (S^{-1} T)$ is a composition of two invertible operators (with explicit inverse $(S^{-1} T)^{-1} S^{-1}$), $T$ is invertible. Consequently, in the metric $d(A, B) = \|A - B\|_{\mathrm{op}}$, every invertible operator $S \in \mathcal{L}(V)$ admits an open ball $\{T \in \mathcal{L}(V) : d(S, T) < 1/\|S^{-1}\|_{\mathrm{op}}\}$ wholly contained in the set of invertible operators; thus the set of invertible operators in $\mathcal{L}(V)$ is open.

---
### Part 2: Density of Invertible Operators in $\mathcal{L}(V)$
Let $T \in \mathcal{L}(V)$ and let $\epsilon > 0$. Let $s_1 \ge \dots \ge s_n \ge 0$ be the singular values of $T$, and let $m := \dim \operatorname{range} T \in \{0, 1, \dots, n\}$ be the number of positive singular values of $T$. By the [[Proof of Singular Value Decomposition for Linear Maps|singular value decomposition]] (taking empty sums when $m = 0$), there exist orthonormal lists $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ in $V$ such that:
$$
Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \qquad (\forall v \in V),
$$
where $s_k = 0$ for $m < k \le n$. [[Proof of Extension of an Orthonormal List to an Orthonormal Basis|Extend]] $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ to orthonormal bases $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ of $V$.

Set $\delta := \frac{\epsilon}{2} > 0$ and define $S \in \mathcal{L}(V)$ by:
$$
\begin{gather}
Sv := \sum_{k=1}^n (s_k + \delta) \langle v, e_k \rangle_V f_k \qquad (\forall v \in V). \tag{2}
\end{gather}
$$
Because $s_1 + \delta \ge \dots \ge s_n + \delta \ge \delta > 0$ and $(e_1, \dots, e_n)$, $(f_1, \dots, f_n)$ are orthonormal lists in $V$, [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD|uniqueness of singular values from an SVD]] applied to step 2 shows that the singular values of $S$ are $s_1 + \delta, \dots, s_n + \delta$, all $n = \dim V$ of which are strictly positive. Since all singular values of $S$ are positive, [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values|$\operatorname{null} S = \{0_V\}$ and $\operatorname{range} S = V$]], so $S$ is bijective and hence [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertible]].

Furthermore, subtracting $Tv$ from step 2 gives, for every $v \in V$:
$$
(S - T)v = \sum_{k=1}^n \delta \langle v, e_k \rangle_V f_k.
$$
Because $\delta > 0$ and $(e_1, \dots, e_n)$, $(f_1, \dots, f_n)$ are orthonormal bases of $V$, [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD|uniqueness of singular values from an SVD]] shows that all singular values of $S - T$ equal $\delta$, and the [[Proof of Alternative Characterizations of the Operator Norm|singular-value characterization of the operator norm]] gives $\|T - S\|_{\mathrm{op}} = \|S - T\|_{\mathrm{op}} = \delta = \frac{\epsilon}{2}$. Since $\delta > 0$ and $\frac{\epsilon}{2} < \epsilon$, $S$ satisfies $0 < \|T - S\|_{\mathrm{op}} < \epsilon$.
$$\textbf{Q.E.D.}$$