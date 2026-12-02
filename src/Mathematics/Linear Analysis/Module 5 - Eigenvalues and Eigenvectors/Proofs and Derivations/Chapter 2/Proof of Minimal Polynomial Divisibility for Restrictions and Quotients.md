---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $U$ be a $T$-invariant subspace of $V$ ([[Chapter 1 - Invariant Subspaces]]). By [[Proof of Monotonicity of Subspace Dimension]] and [[Proof of Dimension of a Quotient Space]], both $U$ and $V/U$ are finite-dimensional vector spaces over $\mathbb{F}$. By item 1 of [[Proof of Canonical Invariant Subspaces of a Linear Operator]] and item 2 of [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators]], $T|_U \in \mathcal{L}(U)$ and $T/U \in \mathcal{L}(V/U)$, so [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]] guarantees well-defined minimal polynomials $p_T, p_{T|_U}, p_{T/U} \in \mathcal{P}(\mathbb{F})$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_1, 2x_2 + x_3, 2x_3)$ and $U := \operatorname{span}(e_1, e_2)$—where $p_{T|_U}(z) = (z - 1_{\mathbb{F}})(z - 2)$, $p_{T/U}(z) = z - 2$, and $p_T(z) = (z - 1_{\mathbb{F}})(z - 2)^2$ divides $p_{T|_U} p_{T/U} = (z - 1_{\mathbb{F}})(z - 2)^2$ while $\sigma(T) = \{1_{\mathbb{F}}, 2\} = \sigma(T|_U) \cup \sigma(T/U)$—supplies an explicit non-degenerate witness satisfying all four parts simultaneously.

---
### Preliminary Polynomial Identities for $T|_U$ and $T/U$
First verify by induction on $k \ge 0$ that for all $u \in U$ and $v \in V$:
$$
\begin{gather}
(T|_U)^k u = T^k u \qquad \text{and} \qquad (T/U)^k(v + U) = T^k v + U. \tag{1}
\end{gather}
- *Base Case ($k = 0$):* $(T|_U)^0 u = I_U u = u = I_V u = T^0 u$, and $(T/U)^0(v + U) = I_{V/U}(v + U) = v + U = T^0 v + U$.
- *Inductive Step:* Assuming step 1 for $k \ge 0$, note that $T^k u \in U$ by item 2 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]], so $(T|_U)^{k+1}u = (T|_U)\big((T|_U)^k u\big) = (T|_U)(T^k u) = T(T^k u) = T^{k+1}u$. Similarly, using the definition of $T/U$:
$$
\begin{gather}
(T/U)^{k+1}(v + U) = (T/U)\big((T/U)^k(v + U)\big) = (T/U)(T^k v + U) = T(T^k v) + U = T^{k+1}v + U. \tag{2}
\end{gather}
Step 2 closes the induction for step 1. Consequently, for every polynomial $q(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{F})$ ($a_k \in \mathbb{F}$), applying step 1 and the quotient vector space operations in $V/U$ ([[Proof of Vector Space Structure of the Quotient Space]]) gives:
$$
\begin{gather}
q(T|_U)u = \sum_{k=0}^m a_k (T|_U)^k u = \sum_{k=0}^m a_k T^k u = q(T)u \qquad (\forall u \in U), \tag{3} \\[2mm]
q(T/U)(v + U) = \sum_{k=0}^m a_k (T/U)^k(v + U) = \sum_{k=0}^m a_k (T^k v + U) = \left(\sum_{k=0}^m a_k T^k v\right) + U = q(T)v + U \qquad (\forall v \in V). \tag{4}
\end{gather}
$$

---
### Part 1 ($p_{T|_U}$ Divides $p_T$)
Taking $q = p_T$ in step 3 and using $p_T(T) = 0_{\mathcal{L}(V)}$ gives $p_T(T|_U)u = p_T(T)u = 0_V$ for every $u \in U$. Thus $p_T(T|_U) = 0_{\mathcal{L}(U)}$. Applying [[Proof of Divisibility Characterization of Annihilating Polynomials]] to $T|_U \in \mathcal{L}(U)$ shows that $p_{T|_U}$ divides $p_T$ in $\mathcal{P}(\mathbb{F})$.

---
### Part 2 ($p_{T/U}$ Divides $p_T$)
Taking $q = p_T$ in step 4 and using $p_T(T) = 0_{\mathcal{L}(V)}$ gives, for every coset $v + U \in V/U$:
$$
\begin{gather}
p_T(T/U)(v + U) = p_T(T)v + U = 0_V + U = 0_{V/U}. \tag{5}
\end{gather}
By step 5, $p_T(T/U) = 0_{\mathcal{L}(V/U)}$. Applying [[Proof of Divisibility Characterization of Annihilating Polynomials]] to $T/U \in \mathcal{L}(V/U)$ shows that $p_{T/U}$ divides $p_T$ in $\mathcal{P}(\mathbb{F})$.

---
### Part 3 ($p_T$ Divides $p_{T|_U} \, p_{T/U}$)
Let $v \in V$ be arbitrary. Applying step 4 with $q = p_{T/U}$ and using $p_{T/U}(T/U) = 0_{\mathcal{L}(V/U)}$ gives:
$$
\begin{gather}
p_{T/U}(T)v + U = p_{T/U}(T/U)(v + U) = 0_{V/U} = 0_V + U. \tag{6}
\end{gather}
By [[Proof of Equality and Disjointness Criterion for Translates]], step 6 implies $u := p_{T/U}(T)v \in U$. Applying step 3 with $q = p_{T|_U}$ to $u \in U$ and using part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] gives:
$$
\begin{gather}
(p_{T|_U} p_{T/U})(T)v = p_{T|_U}(T)\big(p_{T/U}(T)v\big) = p_{T|_U}(T)u = p_{T|_U}(T|_U)u = 0_{\mathcal{L}(U)}u = 0_V. \tag{7}
\end{gather}
Because step 7 holds for every $v \in V$, $(p_{T|_U} p_{T/U})(T) = 0_{\mathcal{L}(V)}$. By [[Proof of Divisibility Characterization of Annihilating Polynomials]] applied to $T$, $p_T$ divides $p_{T|_U} \, p_{T/U}$ in $\mathcal{P}(\mathbb{F})$.

---
### Part 4 ($\sigma(T) = \sigma(T|_U) \cup \sigma(T/U)$)
1. **Reverse Inclusion ($\sigma(T|_U) \cup \sigma(T/U) \subseteq \sigma(T)$):**
   If $\lambda \in \sigma(T|_U)$, there exists $u \in U \setminus \{0_V\}$ with $(T|_U)u = \lambda u$; then $u \in V \setminus \{0_V\}$ and $Tu = (T|_U)u = \lambda u$, so $\lambda \in \sigma(T)$. Moreover, because $V$ is finite-dimensional, item 3 of [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators]] gives $\sigma(T/U) \subseteq \sigma(T)$. Hence $\sigma(T|_U) \cup \sigma(T/U) \subseteq \sigma(T)$.
2. **Forward Inclusion ($\sigma(T) \subseteq \sigma(T|_U) \cup \sigma(T/U)$):**
   Let $\lambda \in \sigma(T)$ be arbitrary. By part (a) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]], $p_T(\lambda) = 0_{\mathbb{F}}$. By Part 3, there exists $s \in \mathcal{P}(\mathbb{F})$ such that $p_{T|_U} p_{T/U} = s p_T$. Evaluating at $\lambda$ yields:
$$
\begin{gather}
p_{T|_U}(\lambda)\, p_{T/U}(\lambda) = s(\lambda)\, p_T(\lambda) = s(\lambda) \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{8}
\end{gather}
   By the zero-product property of the scalar field $\mathbb{F}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), step 8 implies either $p_{T|_U}(\lambda) = 0_{\mathbb{F}}$ or $p_{T/U}(\lambda) = 0_{\mathbb{F}}$. Applying part (a) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]] to $T|_U \in \mathcal{L}(U)$ and $T/U \in \mathcal{L}(V/U)$ places $\lambda \in \sigma(T|_U)$ or $\lambda \in \sigma(T/U)$. Thus $\sigma(T) \subseteq \sigma(T|_U) \cup \sigma(T/U)$, establishing equality.
$$\textbf{Q.E.D.}$$
