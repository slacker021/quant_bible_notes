---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^3$ over $\mathbb{F}$ with the standard basis $(e_1, e_2, e_3)$ and $T(x_1, x_2, x_3) := (2x_1, 2x_2, 5x_3)$—where $\lambda_1 = 2$ and $\lambda_2 = 5$ are distinct nonzero eigenvalues with $E(2, T) = \operatorname{span}(e_1, e_2)$ of dimension $2$, $E(5, T) = \operatorname{span}(e_3)$ of dimension $1$, $E(2, T) \oplus E(5, T) = \mathbb{F}^3 = \operatorname{range} T$, and $2$ appears twice while $5$ appears once on the main diagonal—supplies an explicit non-degenerate witness satisfying all parts simultaneously.

---
### Part 1 (Direct Sum of Eigenspaces)
Let $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ ($m \ge 1$) be distinct eigenvalues of $T$. By the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]], to prove that $E(\lambda_1, T) + \cdots + E(\lambda_m, T)$ is a direct sum, suppose $v_1 \in E(\lambda_1, T), \dots, v_m \in E(\lambda_m, T)$ satisfy:
$$
\begin{gather}
v_1 + v_2 + \cdots + v_m = 0_V. \tag{1}
\end{gather}
$$
Define $J := \{k \in \{1, \dots, m\} : v_k \neq 0_V\}$. Assume for contradiction that $J \neq \emptyset$, and enumerate $J = \{k_1, \dots, k_r\}$ with $1 \le k_1 < \cdots < k_r \le m$ ($r \ge 1$). By definition of eigenspaces, each $v_{k_j}$ ($1 \le j \le r$) is an eigenvector of $T$ corresponding to $\lambda_{k_j}$, and $\lambda_{k_1}, \dots, \lambda_{k_r}$ are distinct. Removing zero terms from step 1 via the additive identity axiom gives:
$$
\begin{gather}
1_{\mathbb{F}} v_{k_1} + \cdots + 1_{\mathbb{F}} v_{k_r} = 0_V. \tag{2}
\end{gather}
$$
By the [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues|linear independence of eigenvectors for distinct eigenvalues]], the list $v_{k_1}, \dots, v_{k_r}$ is linearly independent in $V$, forcing $1_{\mathbb{F}} = 0_{\mathbb{F}}$ in step 2, contradicting the [[Chapter 1 - Scalar Fields and Coordinate Spaces|field axioms]]. Hence $J = \emptyset$, so $v_k = 0_V$ for every $k \in \{1, \dots, m\}$. By the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]], $E(\lambda_1, T) + \cdots + E(\lambda_m, T)$ is a direct sum.

---
### Part 2 (Ambient Dimension and Range-Dimension Bounds)
Assume now that $V$ is finite-dimensional. For each $k \in \{1, \dots, m\}$, $E(\lambda_k, T) = \operatorname{null}(T - \lambda_k I_V)$ is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$ and therefore [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. Combining Part 1 with the [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|direct-sum dimension equality criterion]] yields:
$$
\begin{gather}
\sum_{k=1}^m \dim E(\lambda_k, T) = \dim\big(E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)\big) \le \dim V, \tag{3}
\end{gather}
$$
where the inequality in step 3 follows from [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]].

Suppose further that $\lambda_1, \dots, \lambda_m$ are nonzero ($\lambda_k \neq 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$). For each $k \in \{1, \dots, m\}$ and every $v \in E(\lambda_k, T)$, the relation $Tv = \lambda_k v$ implies:
$$
\begin{gather}
v = \lambda_k^{-1} Tv = T(\lambda_k^{-1} v) \in \operatorname{range} T, \tag{4}
\end{gather}
$$
establishing $E(\lambda_k, T) \subseteq \operatorname{range} T$ for every $k \in \{1, \dots, m\}$. Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $V$, minimality of the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sum of subspaces]] yields $E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T) \subseteq \operatorname{range} T$. Applying the [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|direct-sum dimension equality criterion]] and [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives:
$$
\begin{gather}
\sum_{k=1}^m \dim E(\lambda_k, T) = \dim\big(E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)\big) \le \dim \operatorname{range} T. \tag{5}
\end{gather}
$$

---
### Part 3 (Diagonal-Entry Multiplicity Count)
Suppose $V$ is finite-dimensional with $n := \dim V \ge 1$, and suppose $v_1, \dots, v_n$ is a basis of $V$ with respect to which $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ is a diagonal matrix with main diagonal entries $A_{1, 1}, \dots, A_{n, n} \in \mathbb{F}$. By the definition of a [[Chapter 4 - Diagonalizable Operators|diagonal matrix]] and the [[Chapter 3 - Upper-Triangular Matrices|Matrix of a Linear Operator]], $A_{j, k} = 0_{\mathbb{F}}$ for $j \neq k$, so:
$$
\begin{gather}
T v_k = A_{k, k} v_k \qquad \text{for every } k \in \{1, \dots, n\}. \tag{6}
\end{gather}
$$
Fix $\lambda \in \mathbb{F}$ and define the index subset $J_\lambda := \{k \in \{1, \dots, n\} : A_{k, k} = \lambda\}$. Let $v \in V$ be arbitrary, and write $v = \sum_{k=1}^n c_k v_k$ with [[Proof of the Unique Representation Criterion for a Basis|unique coordinates]] $c_1, \dots, c_n \in \mathbb{F}$. By linearity of $T - \lambda I_V$ and step 6:
$$
\begin{gather}
(T - \lambda I_V)v = \sum_{k=1}^n c_k (T v_k - \lambda v_k) = \sum_{k=1}^n c_k (A_{k, k} - \lambda) v_k. \tag{7}
\end{gather}
$$
Because $v_1, \dots, v_n$ is linearly independent, step 7 vanishes if and only if $c_k(A_{k, k} - \lambda) = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, n\}$, which holds if and only if $c_k = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, n\} \setminus J_\lambda$ (since $A_{k, k} - \lambda \neq 0_{\mathbb{F}}$ for $k \notin J_\lambda$). Consequently:
$$
\begin{gather}
E(\lambda, T) = \operatorname{span}(\{v_k : k \in J_\lambda\}), \tag{8}
\end{gather}
$$
where the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]] is $\{0_V\}$ when $J_\lambda = \emptyset$. If $J_\lambda = \emptyset$, then step 8 gives $E(\lambda, T) = \{0_V\}$ and $\dim E(\lambda, T) = 0 = |J_\lambda|$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]]. If $J_\lambda \neq \emptyset$, then the sublist $(v_k)_{k \in J_\lambda}$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]] and spans $E(\lambda, T)$ by step 8, hence is a basis of $E(\lambda, T)$ of [[Proof of Invariance of Basis Length|length]] $|J_\lambda|$. In both cases, $\dim E(\lambda, T) = |J_\lambda|$, which is the exact number of times $\lambda$ appears on the main diagonal of $A$.
$$\textbf{Q.E.D.}$$