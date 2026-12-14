---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $U$ be a subspace of $V$ invariant under $T$. By the [[Proof of Vector Space Structure of the Quotient Space|vector space structure of the quotient space]], the quotient set $V/U := \{v + U : v \in V\}$ is a vector space over $\mathbb{F}$ with additive identity $0_{V/U} = 0_V + U = U$, and the canonical quotient map $\pi : V \to V/U$ defined by $\pi(v) := v + U$ belongs to $\mathcal{L}(V, V/U)$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with its [[Proof of Algebraic Properties of Fn|standard vector space structure]], $T(x_1, x_2) := (x_1 + x_2, 2x_2)$, and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$—where $U$ is $T$-invariant, $(T/U)((0_{\mathbb{F}}, 1_{\mathbb{F}}) + U) = 2\big((0_{\mathbb{F}}, 1_{\mathbb{F}}) + U\big)$, and $\sigma(T/U) = \{2\} \subseteq \{1_{\mathbb{F}}, 2\} = \sigma(T)$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three parts simultaneously.

---
### Part 1 (Well-Definedness of $T/U$)
Suppose $v_1, v_2 \in V$ represent the same coset in $V/U$, so $v_1 + U = v_2 + U$. By the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], this equality holds if and only if $v_1 - v_2 \in U$. Because $U$ is invariant under $T$, applying $T$ yields $T(v_1 - v_2) \in U$. By Proposition 2 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]], $T v_1 - T v_2 = T(v_1 - v_2) \in U$. Applying the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]] once more gives:
$$
\begin{gather}
Tv_1 + U = Tv_2 + U. \tag{1}
\end{gather}
Step 1 proves that the value $Tv + U$ is independent of the choice of representative $v \in v + U$, so the formula $(T/U)(v + U) := Tv + U$ defines a valid function $T/U : V/U \to V/U$.

---
### Part 2 (Linearity and Intertwining Identity)
Let $v_1 + U, v_2 + U \in V/U$ ($v_1, v_2 \in V$) and $\lambda \in \mathbb{F}$ be arbitrary. Using the [[Proof of Vector Space Structure of the Quotient Space|quotient space operations]], part 1, and [[Chapter 1 - Vector Space of Linear Maps|linearity of $T$]]:
$$
\begin{align}
(T/U)\big((v_1 + U) + (v_2 + U)\big) &= (T/U)\big((v_1 + v_2) + U\big) = T(v_1 + v_2) + U \nonumber \\[2mm]
&= (Tv_1 + Tv_2) + U = (Tv_1 + U) + (Tv_2 + U) \nonumber \\[2mm]
&= (T/U)(v_1 + U) + (T/U)(v_2 + U), \tag{2} \\[3mm]
(T/U)\big(\lambda(v_1 + U)\big) &= (T/U)(\lambda v_1 + U) = T(\lambda v_1) + U \nonumber \\[2mm]
&= (\lambda Tv_1) + U = \lambda(Tv_1 + U) = \lambda (T/U)(v_1 + U). \tag{3}
\end{align}
$$
Step 2 and step 3 verify additivity and homogeneity, establishing $T/U \in \mathcal{L}(V/U)$. Moreover, for every $v \in V$:
$$
\begin{gather}
\big((T/U) \circ \pi\big)(v) = (T/U)(v + U) = Tv + U = \pi(Tv) = (\pi \circ T)(v). \tag{4}
\end{gather}
$$
By [[Chapter 4 - Functions and Cardinality|function equality]], step 4 establishes $(T/U) \circ \pi = \pi \circ T$.

---
### Part 3 (Spectral Inclusion in Finite Dimensions)
Assume in addition that $V$ is finite-dimensional. By the [[Proof of Dimension of a Quotient Space|dimension formula for quotient spaces]], $V/U$ is also finite-dimensional with $\dim(V/U) = \dim V - \dim U$.

If $U = V$, then $\dim(V/U) = 0$, so $V/U = \{0_{V/U}\}$ (by [[Proof of Uniqueness of Basis Classification|basis classification]]) and $\sigma(T/U) = \emptyset \subseteq \sigma(T)$ by set inclusion. Suppose instead that $\dim(V/U) \ge 1$ and let $\lambda \in \sigma(T/U)$ be an arbitrary eigenvalue of $T/U$. Because $V/U$ is finite-dimensional and $T/U \in \mathcal{L}(V/U)$, the [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces|eigenvalue characterization on finite-dimensional spaces]] guarantees that:
$$
\begin{gather}
(T/U) - \lambda I_{V/U} \text{ is not surjective on } V/U. \tag{5}
\end{gather}
$$
Assume for the sake of contradiction that $\lambda \notin \sigma(T)$. Because $V$ is finite-dimensional and $T \in \mathcal{L}(V)$, the [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces|eigenvalue characterization on finite-dimensional spaces]] implies that $T - \lambda I_V$ is surjective on $V$. Let $w + U \in V/U$ ($w \in V$) be an arbitrary coset in $V/U$. By surjectivity of $T - \lambda I_V$, there exists $v \in V$ such that $(T - \lambda I_V)v = w$, i.e., $Tv - \lambda v = w$. Applying $(T/U) - \lambda I_{V/U}$ to $v + U \in V/U$ gives:
$$
\begin{align}
\big((T/U) - \lambda I_{V/U}\big)(v + U) &= (T/U)(v + U) - \lambda(v + U) \nonumber \\[2mm]
&= (Tv + U) - (\lambda v + U) = (Tv - \lambda v) + U = w + U. \tag{6}
\end{align}
$$
Because $w + U \in V/U$ was arbitrary, step 6 shows that $(T/U) - \lambda I_{V/U}$ is surjective on $V/U$, contradicting step 5. Therefore $\lambda \in \sigma(T)$, establishing $\sigma(T/U) \subseteq \sigma(T)$.
$$\textbf{Q.E.D.}$$