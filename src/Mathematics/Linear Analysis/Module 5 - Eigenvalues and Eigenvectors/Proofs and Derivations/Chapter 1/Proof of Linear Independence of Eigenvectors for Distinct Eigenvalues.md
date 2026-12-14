---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, let $m \ge 1$ be a positive integer, let $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ be pairwise distinct eigenvalues of $T$ ($\lambda_j \neq \lambda_k$ whenever $j \neq k$), and let $v_1, \dots, v_m \in V$ be corresponding eigenvectors, meaning $v_k \neq 0_V$ and $Tv_k = \lambda_k v_k$ for every $k \in \{1, \dots, m\}$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with $T(x_1, x_2) := (x_1, 2x_2)$, $\lambda_1 := 1_{\mathbb{F}}$, $\lambda_2 := 2$, $v_1 := (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v_2 := (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $v_1, v_2$ is linearly independent—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Base Case ($m = 1$)
If $m = 1$, then $v_1 \neq 0_V$ because every eigenvector is nonzero by definition, so the singleton list $(v_1)$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]] in $V$.

---
### Minimal Counterexample Reduction ($m \ge 2$)
Assume for the sake of contradiction that there exists a positive integer $m$ and a list of eigenvectors $v_1, \dots, v_m$ corresponding to distinct eigenvalues $\lambda_1, \dots, \lambda_m$ of $T$ that is linearly dependent. By the well-ordering property of the positive integers, let $m$ be the smallest positive integer for which such a linearly dependent list exists. By the base case above, $m \ge 2$.

Because $v_1, \dots, v_m$ is [[Chapter 1 - Span and Linear Independence|linearly dependent]], there exist scalars $a_1, \dots, a_m \in \mathbb{F}$, not all $0_{\mathbb{F}}$, such that:
$$
\begin{gather}
a_1 v_1 + a_2 v_2 + \cdots + a_m v_m = 0_V. \tag{1}
\end{gather}
$$
Every coefficient $a_k$ ($1 \le k \le m$) must be nonzero: if $a_j = 0_{\mathbb{F}}$ for some index $j \in \{1, \dots, m\}$, then removing $a_j v_j = 0_V$ from step 1 would leave a nontrivial linear relation among the remaining $m - 1$ eigenvectors corresponding to the distinct eigenvalues $\{\lambda_k : k \neq j\}$, contradicting the minimality of $m$. In particular, $a_1 \neq 0_{\mathbb{F}}$.

Apply the [[Proof of Vector Space Structure of the Space of Linear Maps|linear operator]] $T - \lambda_m I_V \in \mathcal{L}(V)$ to both sides of step 1. Using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations]] together with $(T - \lambda_m I_V)v_k = T v_k - \lambda_m v_k = (\lambda_k - \lambda_m)v_k$ for each $k \in \{1, \dots, m\}$ gives:
$$
\begin{align}
0_V &= (T - \lambda_m I_V)(0_V) = (T - \lambda_m I_V)\!\left(\sum_{k=1}^m a_k v_k\right) = \sum_{k=1}^m a_k (T - \lambda_m I_V)v_k \nonumber \\[2mm]
&= \sum_{k=1}^{m-1} a_k (\lambda_k - \lambda_m)v_k + a_m (\lambda_m - \lambda_m)v_m \nonumber \\[2mm]
&= a_1(\lambda_1 - \lambda_m)v_1 + \cdots + a_{m-1}(\lambda_{m-1} - \lambda_m)v_{m-1}. \tag{2}
\end{align}
$$
Because $\lambda_1, \dots, \lambda_m$ are pairwise distinct, $\lambda_k - \lambda_m \neq 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m - 1\}$. Because $a_1 \neq 0_{\mathbb{F}}$ and $\mathbb{F}$ [[Chapter 1 - Scalar Fields and Coordinate Spaces|has no zero divisors]], the first coefficient satisfies $a_1(\lambda_1 - \lambda_m) \neq 0_{\mathbb{F}}$ (and indeed every coefficient in step 2 is nonzero). Step 2 therefore exhibits a nontrivial linear relation among $v_1, \dots, v_{m-1}$, showing that $v_1, \dots, v_{m-1}$ is a linearly dependent list of $m - 1$ eigenvectors corresponding to the distinct eigenvalues $\lambda_1, \dots, \lambda_{m-1}$. This contradicts the minimality of $m$. Hence no linearly dependent list of eigenvectors corresponding to distinct eigenvalues can exist.
$$\textbf{Q.E.D.}$$