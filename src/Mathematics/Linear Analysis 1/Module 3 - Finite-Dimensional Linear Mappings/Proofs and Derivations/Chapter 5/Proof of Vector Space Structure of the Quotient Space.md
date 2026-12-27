---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $U$ be a subspace of $V$. Let $V/U := \{v + U : v \in V\}$ denote the quotient space equipped with the [[Chapter 5 - Products and Quotients of Vector Spaces|proposed addition and scalar multiplication]]. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ with the subspace $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ and $v_1 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $v_1 + U \neq 0_V + U$ and $(v_1 + U) + (v_1 + U) = (0_{\mathbb{F}}, 1_{\mathbb{F}} + 1_{\mathbb{F}}) + U$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($U = \{0_V\}$ and $U = V$)
1. **Zero Subspace ($U = \{0_V\}$):** Here $v + \{0_V\} = \{v\}$ for every $v \in V$, so each element of $V/\{0_V\}$ has a unique representative $v \in V$. Addition and scalar multiplication reduce to $\{u\} + \{v\} = \{u + v\}$ and $\lambda\{v\} = \{\lambda v\}$, which are immediately single-valued and inherit all six axioms from $V$.
2. **Full Ambient Space ($U = V$):** Here $v + V = V$ for every $v \in V$ (because $v - 0_V = v \in V$ by the [[Proof of Equality and Disjointness Criterion for Translates|equality and disjointness criterion for translates]]), so $V/V = \{V\}$ is a singleton set with $V + V = V$ and $\lambda V = V$, satisfying all six axioms at the sole element $V = 0_V + V$.

---
### Well-Definedness of Addition and Scalar Multiplication on $V/U$
Because a translate in $V/U$ can admit multiple representatives ($v_1 + U = v_2 + U$ with $v_1 \neq v_2$ whenever $U \neq \{0_V\}$), it must be verified that the operations $(v + U) + (w + U) := (v + w) + U$ and $\lambda(v + U) := (\lambda v) + U$ [[Chapter 4 - Functions and Cardinality|depend only on the translates]] and not on the chosen representatives.

Assume that $v_1, v_2, w_1, w_2 \in V$ satisfy:
$$
\begin{gather}
v_1 + U = v_2 + U \qquad \text{and} \qquad w_1 + U = w_2 + U \tag{1}
\end{gather}
$$
Applying the [[Proof of Equality and Disjointness Criterion for Translates|equality and disjointness criterion for translates]] to both equalities in step 1 yields:
$$
\begin{gather}
v_1 - v_2 \in U \qquad \text{and} \qquad w_1 - w_2 \in U \tag{2}
\end{gather}
$$

1. **Well-Definedness of Addition:** Because $U$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] ensures closure of $U$ under addition. Applying step 2 gives $(v_1 - v_2) + (w_1 - w_2) \in U$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] (Proposition 3), vector distributivity, commutativity, and associativity in $V$, $-(v_2 + w_2) = (-1_{\mathbb{F}})(v_2 + w_2) = (-v_2) + (-w_2)$, whence:
$$
\begin{gather}
(v_1 + w_1) - (v_2 + w_2) = (v_1 - v_2) + (w_1 - w_2) \in U \tag{3}
\end{gather}
$$
   Applying the [[Proof of Equality and Disjointness Criterion for Translates|equality and disjointness criterion for translates]] to step 3 yields $(v_1 + w_1) + U = (v_2 + w_2) + U$. Thus addition $+ : (V/U) \times (V/U) \to V/U$ is well-defined.
2. **Well-Definedness of Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ be arbitrary. Because $U$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] ensures closure of $U$ under scalar multiplication. Applying step 2, vector distributivity, and [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] (Proposition 3, with scalar associativity in $V$ and commutativity in $\mathbb{F}$: $\lambda(-v_2) = \lambda((-1_{\mathbb{F}})v_2) = (-1_{\mathbb{F}})(\lambda v_2) = -(\lambda v_2)$) gives:
$$
\begin{gather}
\lambda v_1 - \lambda v_2 = \lambda(v_1 - v_2) \in U \tag{4}
\end{gather}
$$
   Applying the [[Proof of Equality and Disjointness Criterion for Translates|equality and disjointness criterion for translates]] to step 4 yields $(\lambda v_1) + U = (\lambda v_2) + U$. Thus scalar multiplication $\cdot : \mathbb{F} \times (V/U) \to V/U$ is well-defined.

---
### Verification of the Six Vector Space Axioms
Let $u + U, v + U, w + U \in V/U$ (with $u, v, w \in V$) and $a, b \in \mathbb{F}$ be arbitrary. Verify all [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|six vector space axioms]]:

1. **Commutativity:** Applying commutativity of addition in $V$ yields:
$$
\begin{gather}
(u + U) + (v + U) = (u + v) + U = (v + u) + U = (v + U) + (u + U) \tag{5}
\end{gather}
$$
2. **Associativity:** Applying associativity of addition and associativity of scalar multiplication in $V$ yields:
$$
\begin{align}
\big((u + U) + (v + U)\big) + (w + U) &= ((u + v) + U) + (w + U) = ((u + v) + w) + U \\[2mm]
&= (u + (v + w)) + U = (u + U) + ((v + w) + U) \\[2mm]
&= (u + U) + \big((v + U) + (w + U)\big) \tag{6} \\[3mm]
(ab)(v + U) &= ((ab)v) + U = (a(bv)) + U = a\big((bv) + U\big) = a\big(b(v + U)\big) \tag{7}
\end{align}
$$
3. **Additive Identity:** Define $0_{V/U} := 0_V + U = U \in V/U$. By the additive identity axiom in $V$:
$$
\begin{gather}
(v + U) + (0_V + U) = (v + 0_V) + U = v + U \tag{8}
\end{gather}
$$
   Step 8 verifies that $0_V + U = U$ is an additive identity of $V/U$.
4. **Additive Inverse:** For $v + U \in V/U$, let $-v \in V$ be the unique additive inverse of $v$ in $V$, and consider $(-v) + U \in V/U$. By the additive inverse property in $V$:
$$
\begin{gather}
(v + U) + ((-v) + U) = (v + (-v)) + U = 0_V + U = 0_{V/U} \tag{9}
\end{gather}
$$
   Step 9 verifies that $(-v) + U$ is an additive inverse of $v + U$ in $V/U$.
5. **Multiplicative Identity:** Applying the multiplicative identity axiom $1_{\mathbb{F}} v = v$ in $V$ yields:
$$
\begin{gather}
1_{\mathbb{F}}(v + U) = (1_{\mathbb{F}} v) + U = v + U \tag{10}
\end{gather}
$$
6. **Distributive Properties:** Applying vector distributivity and scalar distributivity in $V$ yields:
$$
\begin{align}
a\big((u + U) + (v + U)\big) &= a\big((u + v) + U\big) = (a(u + v)) + U \\[2mm]
&= (au + av) + U = ((au) + U) + ((av) + U) = a(u + U) + a(v + U) \tag{11} \\[3mm]
(a + b)(v + U) &= ((a + b)v) + U = (av + bv) + U \\[2mm]
&= ((av) + U) + ((bv) + U) = a(v + U) + b(v + U) \tag{12}
\end{align}
$$

Steps 5 through 12 verify all [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|six vector space axioms]]. Therefore $V/U$ is a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_{V/U} = 0_V + U = U$ and unique additive inverse $-(v + U) = (-v) + U$ for every $v + U \in V/U$.
$$\textbf{Q.E.D.}$$
