---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), and let $P \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ with the Euclidean inner product ([[Proof of Algebraic Properties of Fn]], [[Chapter 1 - Inner Products and Norms]]), $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and $P(x_1, x_2) := (x_1, 0_{\mathbb{F}})$—where $P = P_U$, $P^2 = P$, $\operatorname{null} P = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$ is orthogonal to $\operatorname{range} P = U$, and $\|P(x_1, x_2)\| = |x_1| \le \sqrt{|x_1|^2 + |x_2|^2} = \|(x_1, x_2)\|$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all three equivalent conditions simultaneously.

---
### Boundary Case ($\dim V = 0$)
Suppose $\dim V = 0$. Then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]), so $P = 0_{\mathcal{L}(V)} = P_{\{0_V\}}$ satisfies $P^2 = P$, $\operatorname{null} P = \operatorname{range} P = \{0_V\}$, $\langle 0_V, 0_V \rangle = 0_{\mathbb{F}}$ by definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]), and $\|P(0_V)\| = 0 = \|0_V\|$ ([[Proof of Elementary Properties of the Induced Norm]]). Hence all three characterizations hold simultaneously when $\dim V = 0$. Assume henceforth that $\dim V \ge 1$.

---
### Orthogonal Projection Implies Idempotence, Orthogonal Range-Null Pair, and Norm Contraction
Suppose there exists a subspace $U \subseteq V$ such that $P = P_U$. Because $V$ is finite-dimensional, $U$ is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), so the orthogonal projection $P_U \in \mathcal{L}(V)$ is well-defined ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]). By [[Proof of Algebraic and Metric Properties of Orthogonal Projections]], $P_U$ satisfies $P_U^2 = P_U$, $\operatorname{range} P_U = U$, $\operatorname{null} P_U = U^\perp$, and $\|P_U v\| \le \|v\|$ for every $v \in V$. Since $P = P_U$, it follows immediately that $P^2 = P$ and $\|Pv\| \le \|v\|$ for all $v \in V$. Furthermore, for any $u \in \operatorname{range} P = U$ and $w \in \operatorname{null} P = U^\perp$, the definition of $U^\perp$ ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]) yields $\langle u, w \rangle = 0_{\mathbb{F}}$, and conjugate symmetry of the inner product ([[Chapter 1 - Inner Products and Norms]]) yields $\langle w, u \rangle = \overline{\langle u, w \rangle} = 0_{\mathbb{F}}$. Thus every vector in $\operatorname{null} P$ is orthogonal to every vector in $\operatorname{range} P$.

---
### Idempotence and Orthogonal Range-Null Pair Imply Orthogonal Projection
Suppose $P^2 = P$ and every vector in $\operatorname{null} P$ is orthogonal to every vector in $\operatorname{range} P$. Set $U := \operatorname{range} P$, which is a subspace of $V$ ([[Proof that the Range Is a Subspace]]) and hence finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), ensuring that $P_U \in \mathcal{L}(V)$ is well-defined. Because $P^2 = P$, [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators]] yields the direct sum decomposition
$$
V = \operatorname{range} P \oplus \operatorname{null} P = U \oplus \operatorname{null} P. \tag{1}
$$
For every $w \in \operatorname{null} P$ and every $u \in U = \operatorname{range} P$, the orthogonality hypothesis gives $\langle u, w \rangle = 0_{\mathbb{F}}$, so $\operatorname{null} P \subseteq U^\perp$ by definition of the orthogonal complement ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]).

Applying [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]] to the direct sum in equation 1 gives $\dim V = \dim U + \dim(\operatorname{null} P)$, whence
$$
\dim(\operatorname{null} P) = \dim V - \dim U. \tag{2}
$$
By [[Proof of Dimension of the Orthogonal Complement]], $\dim U^\perp = \dim V - \dim U$ as well, so $\dim(\operatorname{null} P) = \dim U^\perp$. Since $\operatorname{null} P$ is a subspace of $U^\perp$ ([[Proof that the Null Space Is a Subspace]], [[Proof of Elementary Properties of Orthogonal Complements]]) and $U^\perp$ is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] forces $\operatorname{null} P = U^\perp$.

Now let $v \in V$ be arbitrary. By equation 1 and $\operatorname{null} P = U^\perp$, write $v = u + w$ with $u \in U = \operatorname{range} P$ and $w \in \operatorname{null} P = U^\perp$. Since $u \in \operatorname{range} P$, there exists $x \in V$ such that $u = Px$, and idempotence $P^2 = P$ gives $Pu = P(Px) = P^2 x = Px = u$. Because $w \in \operatorname{null} P$, $Pw = 0_V$. Using linearity of $P$ ([[Chapter 1 - Vector Space of Linear Maps]]) and the definition of $P_U$ ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]) produces
$$
Pv = P(u + w) = Pu + Pw = u + 0_V = u = P_U v. \tag{3}
$$
Since $v \in V$ is arbitrary, $P = P_U$.

---
### Idempotence and Norm Contraction Imply Orthogonal Range-Null Pair
Suppose $P^2 = P$ and $\|Pv\| \le \|v\|$ for all $v \in V$. Let $u \in \operatorname{range} P$ and $w \in \operatorname{null} P$ be arbitrary. Because $u \in \operatorname{range} P$, there exists $x \in V$ with $u = Px$, so idempotence gives $Pu = P^2 x = Px = u$, while $w \in \operatorname{null} P$ gives $Pw = 0_V$. For any scalar $\lambda \in \mathbb{F}$, linearity of $P$ and Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yield
$$
P(u + \lambda w) = Pu + \lambda Pw = u + \lambda 0_V = u. \tag{4}
$$
Applying the norm-contraction inequality $\|Pv\| \le \|v\|$ to $v := u + \lambda w$ and substituting equation 4 yields
$$
\|u\| = \|P(u + \lambda w)\| \le \|u + \lambda w\| \quad \text{for all } \lambda \in \mathbb{F}. \tag{5}
$$
By [[Proof of Norm-Minimization Characterization of Orthogonality]], inequality 5 holding for every $\lambda \in \mathbb{F}$ implies $\langle u, w \rangle = 0_{\mathbb{F}}$, and conjugate symmetry ([[Chapter 1 - Inner Products and Norms]]) gives $\langle w, u \rangle = \overline{\langle u, w \rangle} = 0_{\mathbb{F}}$. Thus every vector in $\operatorname{null} P$ is orthogonal to every vector in $\operatorname{range} P$. Combining all three implications establishes the full equivalence of the three characterizations.
$$\textbf{Q.E.D.}$$