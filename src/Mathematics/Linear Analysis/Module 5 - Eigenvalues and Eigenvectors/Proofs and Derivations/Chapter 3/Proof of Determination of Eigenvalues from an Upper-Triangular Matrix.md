---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ and additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $v_1, \dots, v_n$ be a basis of $V$ ([[Chapter 2 - Bases]]) such that $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ is upper triangular with main diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{F}$ ([[Chapter 3 - Upper-Triangular Matrices]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the standard basis $(e_1, e_2)$ and $T(x_1, x_2) := (2x_1 + x_2, 5x_2)$—where $A = \begin{pmatrix} 2 & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 5 \end{pmatrix}$ and $\sigma(T) = \{2, 5\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Inclusion $\{\lambda_1, \dots, \lambda_n\} \subseteq \sigma(T)$
Verify that every diagonal entry $\lambda_k$ ($1 \le k \le n$) is an eigenvalue of $T$:

- *Case $k = 1$:* Because $A$ is upper triangular with $A_{1, 1} = \lambda_1$, the definition of $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ gives $T v_1 = \lambda_1 v_1$. Because $v_1, \dots, v_n$ is a basis of $V$, the vector $v_1$ is linearly independent and hence $v_1 \neq 0_V$ ([[Chapter 1 - Span and Linear Independence]]). Therefore $\lambda_1 \in \sigma(T)$ ([[Chapter 1 - Invariant Subspaces]]).
- *Case $k \in \{2, \dots, n\}$:* Define the subspaces $U_k := \operatorname{span}(v_1, \dots, v_k)$ and $U_{k-1} := \operatorname{span}(v_1, \dots, v_{k-1})$ of $V$. By [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]], $U_{k-1}$ is $T$-invariant, so for every $j \in \{1, \dots, k-1\}$, $T v_j \in U_{k-1}$ and hence $(T - \lambda_k I_V) v_j = T v_j - \lambda_k v_j \in U_{k-1}$. For $j = k$, upper-triangularity of $A$ with $A_{k, k} = \lambda_k$ gives:
$$
\begin{gather}
(T - \lambda_k I_V) v_k = T v_k - \lambda_k v_k = \sum_{r=1}^{k-1} A_{r, k} v_r \in U_{k-1}. \tag{1}
\end{gather}
Because $(T - \lambda_k I_V) v_j \in U_{k-1}$ for every $j \in \{1, \dots, k\}$, linearity of $T - \lambda_k I_V$ ([[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]) implies $(T - \lambda_k I_V)(U_k) \subseteq U_{k-1}$. Restricting the domain to $U_k$ and the codomain to $U_{k-1}$ therefore defines a linear map $S_k \in \mathcal{L}(U_k, U_{k-1})$ via $S_k(u) := (T - \lambda_k I_V)u$ for $u \in U_k$.

Because $v_1, \dots, v_n$ is a basis of $V$, the sublists $v_1, \dots, v_k$ and $v_1, \dots, v_{k-1}$ are linearly independent spanning lists—and hence bases—of $U_k$ and $U_{k-1}$, respectively ([[Chapter 2 - Bases]], [[Chapter 3 - Dimension]]). Consequently:
$$
\begin{gather}
\dim U_k = k > k - 1 = \dim U_{k-1}. \tag{2}
\end{gather}
By step 2 and [[Proof of Non-Injectivity of Linear Maps to Lower-Dimensional Spaces]], $S_k \in \mathcal{L}(U_k, U_{k-1})$ is not injective. By [[Proof of Null-Space Criterion for Injectivity]], there exists $v \in U_k \setminus \{0_V\} \subseteq V \setminus \{0_V\}$ such that $(T - \lambda_k I_V)v = S_k(v) = 0_V$, i.e., $Tv = \lambda_k v$. Thus $\lambda_k \in \sigma(T)$.

---
### Reverse Inclusion $\sigma(T) \subseteq \{\lambda_1, \dots, \lambda_n\}$
Define the polynomial $q \in \mathcal{P}(\mathbb{F})$ by:
$$
\begin{gather}
q(z) := (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_n) \qquad (z \in \mathbb{F}). \tag{3}
\end{gather}
By part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and [[Proof of Annihilating Polynomial of an Upper-Triangular Operator]], $q(T) = (T - \lambda_1 I_V)\cdots(T - \lambda_n I_V) = 0_{\mathcal{L}(V)}$. By [[Proof of Divisibility Characterization of Annihilating Polynomials]], the minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ divides $q$ in $\mathcal{P}(\mathbb{F})$, so there exists $s \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
q(z) = s(z)\, p_T(z) \qquad \text{for all } z \in \mathbb{F}. \tag{4}
\end{gather}
Now let $\lambda \in \sigma(T)$ be arbitrary. By part (a) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]], $p_T(\lambda) = 0_{\mathbb{F}}$. Evaluating step 3 and step 4 at $\lambda$ gives:
$$
\begin{gather}
(\lambda - \lambda_1)(\lambda - \lambda_2)\cdots(\lambda - \lambda_n) = q(\lambda) = s(\lambda)\, p_T(\lambda) = s(\lambda) \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{5}
\end{gather}
By the zero-product property of the scalar field $\mathbb{F}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), step 5 implies $\lambda - \lambda_k = 0_{\mathbb{F}}$, and hence $\lambda = \lambda_k$, for some $k \in \{1, \dots, n\}$. Thus $\sigma(T) \subseteq \{\lambda_1, \dots, \lambda_n\}$.

Combining both inclusions establishes $\sigma(T) = \{\lambda_1, \dots, \lambda_n\}$.
$$\textbf{Q.E.D.}$$