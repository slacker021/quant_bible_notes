---
dg-publish: true
---
Let $V$ be a finite-dimensional [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex vector space]] with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $S, T \in \mathcal{L}(V)$ be [[Chapter 1 - Vector Space of Linear Maps|commuting operators]] ($ST = TS$), and let $\mathcal{E} \subseteq \mathcal{L}(V)$ be an arbitrary (possibly empty or infinite) pairwise commuting subset of $\mathcal{L}(V)$. Taking $V =$ [[Proof of Algebraic Properties of Fn|$\mathbb{C}^2$ over $\mathbb{C}$]] with $S(z_1, z_2) := (z_1 + z_2, z_2)$, $T(z_1, z_2) := (3z_1 + 2z_2, 3z_2)$, and $\mathcal{E} := \{c_1 S + c_2 T : c_1, c_2 \in \mathbb{C}\}$—where in the standard basis $(e_1, e_2)$ every operator $c_1 S + c_2 T \in \mathcal{E}$ has the upper-triangular matrix $\begin{pmatrix} c_1 + 3c_2 & c_1 + 2c_2 \\ 0_{\mathbb{C}} & c_1 + 3c_2 \end{pmatrix}$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Boundary Cases ($\dim V = 0$ or $\mathcal{E} = \emptyset$)
1. **Zero-Dimensional Space ($\dim V = 0$):** Here $V = \{0_V\}$ [[Proof of Uniqueness of Basis Classification|has the empty basis]] $()$, with respect to which every operator on $V$ is represented by the empty $0$-by-$0$ matrix, which is vacuously [[Chapter 3 - Upper-Triangular Matrices|upper triangular]]. Hence both Part 1 and Part 2 hold.
2. **Empty Family ($\dim V \ge 1$ and $\mathcal{E} = \emptyset$):** By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]], $V$ has a basis, with respect to which every operator in $\emptyset$ vacuously has an upper-triangular matrix.

---
### Proof of Part 2 by Induction on $n = \dim V$
Prove by mathematical induction on the dimension $n := \dim V \ge 1$ that for every finite-dimensional nonzero complex vector space $V$ and every nonempty pairwise commuting subset $\mathcal{E} \subseteq \mathcal{L}(V)$, there exists a basis of $V$ with respect to which every $T \in \mathcal{E}$ has an upper-triangular matrix.

1. **Base Case ($n = 1$):** By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]], $V$ has a length-$1$ basis $(v_1)$. For every $T \in \mathcal{E}$, $\mathcal{M}\big(T, (v_1)\big)$ is a $1$-by-$1$ matrix, which has no entries strictly below the main diagonal and is therefore [[Chapter 3 - Upper-Triangular Matrices|upper triangular]].
2. **Inductive Step ($n > 1$):** Assume the result holds for all complex vector spaces of dimension $n - 1$. Let $V$ be a complex vector space with $\dim V = n > 1$, and let $\mathcal{E} \subseteq \mathcal{L}(V)$ be a nonempty pairwise commuting family.
   - *Common Eigenvector and Complementary Splitting:* By Part 2 of the [[Proof of Common Eigenvector for Complex Commuting Families|common eigenvector result for complex commuting families]], there exists $v_1 \in V \setminus \{0_V\}$ such that $v_1$ is an eigenvector of every $T \in \mathcal{E}$; thus for each $T \in \mathcal{E}$, there exists $\lambda_T \in \mathbb{C}$ with $T v_1 = \lambda_T v_1 \in \operatorname{span}(v_1)$. Set $U := \operatorname{span}(v_1)$. Because $v_1 \neq 0_V$, $(v_1)$ is a [[Chapter 2 - Bases|basis]] of $U$ by [[Proof of Elementary Characterizations of Linear Independence|linear independence]], so $\dim U = 1$. By the [[Proof of Existence of Complementary Subspaces|existence of complementary subspaces]], there exists a subspace $W$ of $V$ such that:
$$
\begin{gather}
V = \operatorname{span}(v_1) \oplus W. \tag{1}
\end{gather}
     By step 1 and the [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|direct-sum dimension criterion]], $W$ is finite-dimensional with $\dim W = \dim V - \dim U = n - 1 \ge 1$.
   - *Projection onto $W$ and Projected Operators:* By step 1 and the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]], every $v \in V$ decomposes uniquely as $v = a v_1 + w$ with $a \in \mathbb{C}$ and $w \in W$. Define $P : V \to W$ by:
$$
\begin{gather}
P(a v_1 + w) := w \qquad \text{for every } a \in \mathbb{C} \text{ and } w \in W. \tag{2}
\end{gather}
     For any $v = a v_1 + w, \tilde{v} = \tilde{a} v_1 + \tilde{w} \in V$ and $c \in \mathbb{C}$, $v + \tilde{v} = (a + \tilde{a})v_1 + (w + \tilde{w})$ and $c v = (ca) v_1 + (cw)$ with $w + \tilde{w}, cw \in W$, so $P(v + \tilde{v}) = w + \tilde{w} = P(v) + P(\tilde{v})$ and $P(cv) = cw = c P(v)$; thus $P \in \mathcal{L}(V, W)$ as a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Moreover, $P(a v_1) = P(a v_1 + 0_V) = 0_V$ for every $a \in \mathbb{C}$.

     For each $T \in \mathcal{E}$, define $\widehat{T} : W \to W$ by:
$$
\begin{gather}
\widehat{T} w := P(T w) \qquad \text{for every } w \in W, \tag{3}
\end{gather}
     and set $\widehat{\mathcal{E}} := \{\widehat{T} : T \in \mathcal{E}\}$. Because $\widehat{T}$ is the [[Proof of Algebraic Properties of Products of Linear Maps|composition]] $P \circ (T|_W)$ of [[Chapter 1 - Vector Space of Linear Maps|linear maps]], $\widehat{T} \in \mathcal{L}(W)$ for every $T \in \mathcal{E}$.
   - *Verification that $\widehat{\mathcal{E}}$ Pairwise Commutes:* Fix arbitrary $S, T \in \mathcal{E}$ and $w \in W$. Because $T w \in V$, step 1 provides a scalar $a \in \mathbb{C}$ and vector $w' \in W$ such that $T w = a v_1 + w'$. By step 2 and step 3, $\widehat{T} w = P(T w) = w' = T w - a v_1$. Applying $P \circ S$, linearity of $P$ and $S$, $S(a v_1) = a(S v_1) = a \lambda_S v_1$, and $P(a \lambda_S v_1) = 0_V$ gives:
$$
\begin{align}
(\widehat{S} \widehat{T}) w &= P\big(S(\widehat{T} w)\big) = P\big(S(T w - a v_1)\big) \nonumber \\[2mm]
&= P(S T w) - P(a \lambda_S v_1) = P\big((ST)w\big). \tag{4}
\end{align}
     Interchanging the roles of $S$ and $T$ in step 4 yields $(\widehat{T} \widehat{S}) w = P\big((TS)w\big)$. Because $S$ and $T$ commute ($ST = TS$), it follows that $(\widehat{S} \widehat{T})w = (\widehat{T} \widehat{S})w$ for all $w \in W$, so $\widehat{S} \widehat{T} = \widehat{T} \widehat{S}$ by [[Chapter 4 - Functions and Cardinality|function equality]]. Thus $\widehat{\mathcal{E}} \subseteq \mathcal{L}(W)$ is a nonempty pairwise commuting family on the $(n - 1)$-dimensional complex space $W$.
   - *Basis Extension and Flag Alignment:* By the inductive hypothesis applied to $W$ and $\widehat{\mathcal{E}}$, there exists a basis $v_2, \dots, v_n$ of $W$ with respect to which every operator $\widehat{T} \in \widehat{\mathcal{E}}$ has an upper-triangular matrix. Because $(v_1)$ is a basis of $\operatorname{span}(v_1)$ and $(v_2, \dots, v_n)$ is a basis of $W$, step 1 and [[Proof of Concatenation of Bases for Direct Sums|concatenation of bases for direct sums]] guarantee that $(v_1, v_2, \dots, v_n)$ is a basis of $V$.

     Let $T \in \mathcal{E}$ be arbitrary. For $k = 1$, $T v_1 = \lambda_T v_1 \in \operatorname{span}(v_1)$. For any $k \in \{2, \dots, n\}$, $T v_k \in V$ writes via step 1 and step 2–step 3 as $T v_k = a_k v_1 + P(T v_k) = a_k v_1 + \widehat{T} v_k$ for some $a_k \in \mathbb{C}$. Because $\mathcal{M}\big(\widehat{T}, (v_2, \dots, v_n)\big)$ is upper triangular, the [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|flag conditions for upper-triangular matrices]] applied to $\widehat{T} \in \mathcal{L}(W)$ yield $\widehat{T} v_k \in \operatorname{span}(v_2, \dots, v_k)$. Consequently:
$$
\begin{gather}
T v_k = a_k v_1 + \widehat{T} v_k \in \operatorname{span}(v_1, v_2, \dots, v_k) \qquad \text{for every } k \in \{1, \dots, n\}. \tag{5}
\end{gather}
     Applying the [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|flag conditions for upper-triangular matrices]] to $T \in \mathcal{L}(V)$ and step 5 establishes that $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular for every $T \in \mathcal{E}$, closing the induction and proving Part 2.

---
### Deduction of Part 1
If $S, T \in \mathcal{L}(V)$ commute, then $\mathcal{E} := \{S, T\} \subseteq \mathcal{L}(V)$ is a pairwise commuting subset (since $SS = SS$, $TT = TT$, and $ST = TS$). Applying Part 2 to $\mathcal{E} = \{S, T\}$ produces a basis of $V$ with respect to which both $S$ and $T$ have upper-triangular matrices.
$$\textbf{Q.E.D.}$$
