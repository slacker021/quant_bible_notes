---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\mathcal{B} = (v_1, \dots, v_n)$ be a basis of $V$ ([[Chapter 2 - Bases]]) with respect to which the matrix $\mathcal{M}(T, \mathcal{B})$ is upper-triangular with diagonal entries $a_{1,1}, \dots, a_{n,n} \in \mathbb{C}$. For each $\lambda \in \mathbb{C}$, let $c(\lambda) := \lvert \{k \in \{1, \dots, n\} : a_{k,k} = \lambda\} \rvert$ denote the number of times $\lambda$ appears on the diagonal of $\mathcal{M}(T, \mathcal{B})$. Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, x_2)$ and the standard basis $\mathcal{B} = ((1, 0), (0, 1))$—where $\mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $c(1) = 2 = \dim G(1, T)$, and $c(\lambda) = 0 = \dim G(\lambda, T)$ for all $\lambda \neq 1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

The proof proceeds by induction on $n := \dim V \ge 0$.

---
### Base Case ($n = 0$)
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{B} = ()$ is the empty basis, so $c(\lambda) = 0$ for every $\lambda \in \mathbb{C}$. On the other hand, $G(\lambda, T) \subseteq V = \{0_V\}$ forces $\dim G(\lambda, T) = 0$, whence $c(\lambda) = \dim G(\lambda, T)$ for all $\lambda \in \mathbb{C}$.

---
### Inductive Step ($n \ge 1$)
Assume that $n \ge 1$ and that the claim holds for every finite-dimensional complex vector space of dimension $n - 1$. Define $U := \operatorname{span}(v_1, \dots, v_{n-1})$ (interpreting the empty span for $n = 1$ as $U = \{0_V\}$). Because $\mathcal{M}(T, \mathcal{B})$ is upper-triangular, [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]] guarantees that $U$ is $T$-invariant, that $\mathcal{B}_U := (v_1, \dots, v_{n-1})$ is a basis of $U$ (so $\dim U = n - 1$), and that the matrix $\mathcal{M}(T|_U, \mathcal{B}_U)$ of the restricted operator $T|_U \in \mathcal{L}(U)$ is upper-triangular with diagonal entries $a_{1,1}, \dots, a_{n-1, n-1}$. By the induction hypothesis applied to $T|_U \in \mathcal{L}(U)$, for every $\mu \in \mathbb{C}$,
$$
\begin{gather}
\dim G(\mu, T|_U) = \lvert \{k \in \{1, \dots, n - 1\} : a_{k,k} = \mu\} \rvert. \tag{1}
\end{gather}
$$

First consider an arbitrary scalar $\mu \in \mathbb{C}$ satisfying $\mu \neq a_{n,n}$; it is established that $G(\mu, T) = G(\mu, T|_U)$. Because $U \subseteq V$ and $(T|_U - \mu I_U)^k u = (T - \mu I_V)^k u$ for all $u \in U$ and $k \ge 1$, the inclusion $G(\mu, T|_U) \subseteq G(\mu, T)$ holds directly. Conversely, let $v \in G(\mu, T)$, so there exists an integer $k \ge 1$ such that $(T - \mu I_V)^k v = 0_V$. Because $\mathcal{B} = (v_1, \dots, v_n)$ is a basis of $V$, write $v = u + \alpha v_n$ with $u \in U$ and $\alpha \in \mathbb{C}$ ([[Proof of the Unique Representation Criterion for a Basis]]).

From the $n$-th column of $\mathcal{M}(T, \mathcal{B})$, $T v_n = w + a_{n,n} v_n$ for some $w \in U$, whence $(T - \mu I_V)v_n = w + (a_{n,n} - \mu)v_n$. Because $U$ is $T$-invariant (hence $(T - \mu I_V)$-invariant), induction on $k \ge 1$ shows that there exists $u_k \in U$ such that
$$
\begin{gather}
(T - \mu I_V)^k v_n = u_k + (a_{n,n} - \mu)^k v_n. \tag{2}
\end{gather}
$$
Applying $(T - \mu I_V)^k$ to $v = u + \alpha v_n$ and substituting step 2 yields
$$
\begin{gather}
0_V = (T - \mu I_V)^k v = \big((T - \mu I_V)^k u + \alpha u_k\big) + \alpha (a_{n,n} - \mu)^k v_n. \tag{3}
\end{gather}
$$
Because $(T - \mu I_V)^k u + \alpha u_k \in U$ and $v_n \notin U$ (by linear independence of $\mathcal{B}$), [[Proof of the Unique Representation Criterion for a Basis]] applied to step 3 forces $\alpha (a_{n,n} - \mu)^k = 0$. Since $\mu \neq a_{n,n}$ and $\mathbb{C}$ has no zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), $(a_{n,n} - \mu)^k \neq 0$, which forces $\alpha = 0$. Thus $v = u \in U$ and $(T|_U - \mu I_U)^k u = (T - \mu I_V)^k v = 0_V$, so $v \in G(\mu, T|_U)$. Consequently, $G(\mu, T) = G(\mu, T|_U)$, and combining this with step 1 and $\mu \neq a_{n,n}$ gives
$$
\begin{gather}
\dim G(\mu, T) = \dim G(\mu, T|_U) = \lvert \{k \in \{1, \dots, n - 1\} : a_{k,k} = \mu\} \rvert = c(\mu) \qquad (\forall \mu \neq a_{n,n}). \tag{4}
\end{gather}
$$

It remains to verify the equality at $\mu = a_{n,n}$. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], the spectrum of $T$ is $\sigma(T) = \{a_{1,1}, \dots, a_{n,n}\}$. Let $\lambda_1, \dots, \lambda_m$ be the distinct eigenvalues of $T$, ordered without loss of generality so that $\lambda_m = a_{n,n}$. By step 4, $\dim G(\lambda_j, T) = c(\lambda_j)$ for every $j \in \{1, \dots, m - 1\}$. Applying [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]] gives
$$
\begin{gather}
\sum_{j=1}^m \dim G(\lambda_j, T) = n. \tag{5}
\end{gather}
$$
On the other hand, the $n$ diagonal entries $a_{1,1}, \dots, a_{n,n}$ partition among the distinct values $\lambda_1, \dots, \lambda_m$, so
$$
\begin{gather}
\sum_{j=1}^m c(\lambda_j) = n. \tag{6}
\end{gather}
$$
Subtracting $\sum_{j=1}^{m-1} \dim G(\lambda_j, T) = \sum_{j=1}^{m-1} c(\lambda_j)$ from step 5 and step 6 yields
$$
\begin{gather}
\dim G(a_{n,n}, T) = \dim G(\lambda_m, T) = n - \sum_{j=1}^{m-1} \dim G(\lambda_j, T) = n - \sum_{j=1}^{m-1} c(\lambda_j) = c(\lambda_m) = c(a_{n,n}). \tag{7}
\end{gather}
$$
Combining step 4 and step 7 establishes $\dim G(\lambda, T) = c(\lambda)$ for every $\lambda \in \mathbb{C}$, completing the induction.
$$\textbf{Q.E.D.}$$
