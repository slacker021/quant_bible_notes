---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $v_1, \dots, v_n$ be a [[Chapter 2 - Bases|basis]] of $V$ such that $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ is [[Chapter 3 - Upper-Triangular Matrices|upper triangular]] with main diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{F}$. Taking [[Proof of Algebraic Properties of Fn|the coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with the standard basis $(e_1, e_2)$ and $T(x_1, x_2) := (2x_1 + x_2, 5x_2)$—where $A = \begin{pmatrix} 2 & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 5 \end{pmatrix}$ is upper triangular with diagonal entries $2, 5$ and $(T - 2I_V)(T - 5I_V) = 0_{\mathcal{L}(V)}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Inductive Annihilation of Initial Flag Subspaces
For each $k \in \{1, \dots, n\}$, define the operator $P_k \in \mathcal{L}(V)$ by:
$$
\begin{gather}
P_k := (T - \lambda_1 I_V)(T - \lambda_2 I_V) \cdots (T - \lambda_k I_V). \tag{1}
\end{gather}
Verify by finite induction on $k \in \{1, \dots, n\}$ that $P_k v_j = 0_V$ for every $j \in \{1, \dots, k\}$:

- *Base Case ($k = 1$):* Because $A$ is upper triangular with $A_{1, 1} = \lambda_1$ and $A_{r, 1} = 0_{\mathbb{F}}$ for all $r > 1$, the definition of $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ gives $T v_1 = \lambda_1 v_1$. Thus:
$$
\begin{gather}
P_1 v_1 = (T - \lambda_1 I_V) v_1 = T v_1 - \lambda_1 v_1 = 0_V. \tag{2}
\end{gather}
- *Inductive Step:* Fix $k \in \{1, \dots, n-1\}$ and assume $P_k v_j = 0_V$ for every $j \in \{1, \dots, k\}$. Because $P_k \in \mathcal{L}(V)$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] implies $P_k u = 0_V$ for every $u \in \operatorname{span}(v_1, \dots, v_k)$. Notice that $P_{k+1} = P_k (T - \lambda_{k+1} I_V)$, and by [[Proof of Algebraic Properties of Operator Polynomial Evaluation|commutativity of operator polynomial evaluation]] (applied to the polynomials $(z - \lambda_1)\cdots(z - \lambda_k)$ and $z - \lambda_{k+1}$), $P_k$ and $T - \lambda_{k+1} I_V$ commute:
$$
\begin{gather}
P_{k+1} = P_k (T - \lambda_{k+1} I_V) = (T - \lambda_{k+1} I_V) P_k. \tag{3}
\end{gather}
  1. For each $j \in \{1, \dots, k\}$, applying step 3, the inductive hypothesis $P_k v_j = 0_V$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields:
$$
\begin{gather}
P_{k+1} v_j = (T - \lambda_{k+1} I_V)(P_k v_j) = (T - \lambda_{k+1} I_V)(0_V) = 0_V. \tag{4}
\end{gather}
  2. For $j = k + 1$, upper-triangularity of $A$ with $A_{k+1, k+1} = \lambda_{k+1}$ gives:
$$
\begin{gather}
T v_{k+1} = \sum_{r=1}^k A_{r, k+1} v_r + \lambda_{k+1} v_{k+1}. \tag{5}
\end{gather}
     Subtracting $\lambda_{k+1} v_{k+1}$ from step 5 shows $(T - \lambda_{k+1} I_V) v_{k+1} = \sum_{r=1}^k A_{r, k+1} v_r \in \operatorname{span}(v_1, \dots, v_k)$. Because $P_k$ vanishes on $\operatorname{span}(v_1, \dots, v_k)$:
$$
\begin{gather}
P_{k+1} v_{k+1} = P_k\big((T - \lambda_{k+1} I_V) v_{k+1}\big) = 0_V. \tag{6}
\end{gather}
  Combining step 4 and step 6 closes the induction for step 1.

---
### Vanishing on All of $V$
Setting $k = n$ in the inductive statement shows $P_n v_j = 0_V$ for every basis vector $v_1, \dots, v_n$ of $V$. For an arbitrary vector $v \in V$, write $v = \sum_{j=1}^n c_j v_j$ ($c_j \in \mathbb{F}$). By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]]:
$$
\begin{gather}
P_n v = \sum_{j=1}^n c_j (P_n v_j) = \sum_{j=1}^n c_j 0_V = 0_V. \tag{7}
\end{gather}
Because step 7 holds for every $v \in V$, $(T - \lambda_1 I_V)(T - \lambda_2 I_V)\cdots(T - \lambda_n I_V) = P_n = 0_{\mathcal{L}(V)}$.
$$\textbf{Q.E.D.}$$