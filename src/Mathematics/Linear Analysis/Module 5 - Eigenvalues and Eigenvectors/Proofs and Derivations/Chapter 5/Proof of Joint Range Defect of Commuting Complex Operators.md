---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex vector space]] with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, and let $S, T \in \mathcal{L}(V)$ be commuting [[Chapter 1 - Vector Space of Linear Maps|linear operators]] ($ST = TS$). Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{C}^2$ over $\mathbb{C}$]] with $S(z_1, z_2) := (z_1 + z_2, z_2)$ and $T(z_1, z_2) := (3z_1 + 2z_2, 3z_2)$—where $ST = TS$, and choosing $\alpha := 1$ and $\lambda := 3$ gives $\operatorname{range}(S - I_{\mathbb{C}^2}) = \operatorname{span}(e_1) = \operatorname{range}(T - 3I_{\mathbb{C}^2})$, so $\operatorname{range}(S - I_{\mathbb{C}^2}) + \operatorname{range}(T - 3I_{\mathbb{C}^2}) = \operatorname{span}(e_1) \neq \mathbb{C}^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Dual Commutativity and Common Dual Eigenvector
Because $V$ is a finite-dimensional complex vector space with $\dim V = n \ge 1$, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] guarantees that the [[Chapter 6 - Duality|dual space]] $V' = \mathcal{L}(V, \mathbb{C})$ is a finite-dimensional nonzero complex vector space with $\dim V' = \dim V = n \ge 1$.

By [[Proof of Algebraic Properties of Dual Maps|the algebraic properties of dual maps]], the dual operators satisfy $S', T' \in \mathcal{L}(V')$. Because $S$ and $T$ commute ($ST = TS$), [[Proof of Matrix and Dual Equivalence of Commutativity|the dual equivalence of commutativity]] implies that $S'$ and $T'$ commute ($S' T' = T' S'$). Applying [[Proof of Common Eigenvector for Complex Commuting Families|the existence of a common eigenvector for complex commuting families]] to the commuting pair $S', T' \in \mathcal{L}(V')$ on the finite-dimensional nonzero complex space $V'$ furnishes a nonzero linear functional $\varphi \in V' \setminus \{0_{V'}\}$ and scalars $\alpha, \lambda \in \mathbb{C}$ such that:
$$
\begin{gather}
S' \varphi = \alpha \varphi \qquad \text{and} \qquad T' \varphi = \lambda \varphi. \tag{1}
\end{gather}

---
### Vanishing of $\varphi$ on $\operatorname{range}(S - \alpha I_V) + \operatorname{range}(T - \lambda I_V)$
By [[Proof of Algebraic Properties of Dual Maps|linearity of the dual map]]:
$$
\begin{gather}
(S - \alpha I_V)' = S' - \alpha I_{V'} \qquad \text{and} \qquad (T - \lambda I_V)' = T' - \lambda I_{V'}. \tag{2}
\end{gather}
Combining step 1 with step 2 and applying the [[Chapter 6 - Duality|definition of the dual operator]] $A'(\varphi) = \varphi \circ A$ yields:
$$
\begin{align}
\varphi \circ (S - \alpha I_V) &= (S - \alpha I_V)'(\varphi) = S' \varphi - \alpha \varphi = 0_{V'}, \tag{3} \\[2mm]
\varphi \circ (T - \lambda I_V) &= (T - \lambda I_V)'(\varphi) = T' \varphi - \lambda \varphi = 0_{V'}. \tag{4}
\end{align}
$$
Let $w \in \operatorname{range}(S - \alpha I_V) + \operatorname{range}(T - \lambda I_V)$ be arbitrary. By the definitions of [[Chapter 3 - Subspaces, Sums, and Direct Sums|sums of subspaces]] and [[Chapter 2 - Null Spaces and Ranges|ranges]], there exist $u, v \in V$ such that $w = (S - \alpha I_V)u + (T - \lambda I_V)v$. By additivity of $\varphi$ together with step 3 and step 4:
$$
\begin{align}
\varphi(w) &= \varphi\big((S - \alpha I_V)u + (T - \lambda I_V)v\big) \nonumber \\[2mm]
&= \big(\varphi \circ (S - \alpha I_V)\big)(u) + \big(\varphi \circ (T - \lambda I_V)\big)(v) = 0_{\mathbb{C}} + 0_{\mathbb{C}} = 0_{\mathbb{C}}. \tag{5}
\end{align}
$$

---
### Strict Proper Inclusion in $V$
Because $\varphi \neq 0_{V'}$, [[Chapter 4 - Functions and Cardinality|function equality]] implies that there exists $v_0 \in V$ such that $\varphi(v_0) \neq 0_{\mathbb{C}}$. By step 5, $v_0$ cannot belong to $\operatorname{range}(S - \alpha I_V) + \operatorname{range}(T - \lambda I_V)$ (equivalently, in annihilator language via [[Proof of Null Space and Nullity of the Dual Map|the null space of the dual map]] and [[Proof of Lattice Duality and Double-Annihilator Recovery|lattice duality]], $\varphi \in \big(\operatorname{range}(S - \alpha I_V) + \operatorname{range}(T - \lambda I_V)\big)^0 \setminus \{0_{V'}\}$ forbids the sum from equaling $V$ by [[Proof of Boundary Characterizations of the Annihilator|the boundary characterizations of the annihilator]]). Therefore:
$$
\begin{gather}
\operatorname{range}(S - \alpha I_V) + \operatorname{range}(T - \lambda I_V) \neq V. \tag{6}
\end{gather}
$$
Step 6 completes the proof.
$$\textbf{Q.E.D.}$$
