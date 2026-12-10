---
dg-publish: true
---
Let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{C}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{C}$ and induced norm $\|v\| := \sqrt{\langle v, v \rangle}$, let $T \in \mathcal{L}(V)$ be an operator with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(V)$, and let $S \in \mathcal{L}(V)$. Taking $V = \mathbb{C}^2$ with the Euclidean inner product, $T(z_1, z_2) := (i z_1, -i z_2)$ (normal with $T^* = -T = p(T)$ for $p(z) := -z \in \mathcal{P}(\mathbb{C})$), and $S(z_1, z_2) := (2z_1, 3z_2)$ (satisfying $ST = TS$ and $ST^* = T^*S$) provides an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Polynomial Characterization of Normal Operators ($T$ normal $\iff T^* = p(T)$)

#### Reverse Direction ($T^* = p(T)$ for some $p \in \mathcal{P}(\mathbb{C}) \implies T$ is normal)
Suppose there exists a polynomial $p(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{C})$ such that $T^* = p(T)$. By linearity and associativity of operator composition, $T$ commutes with every power $T^k$ ($k \ge 0$), whence:
$$
T T^* = T \left(\sum_{k=0}^m a_k T^k\right) = \sum_{k=0}^m a_k T^{k+1} = \left(\sum_{k=0}^m a_k T^k\right) T = T^* T.
$$
Thus $T$ commutes with $T^*$ and is therefore [[Chapter 1 - Self-Adjoint and Normal Operators|normal]].

#### Forward Direction ($T$ is normal $\implies T^* = p(T)$ for some $p \in \mathcal{P}(\mathbb{C})$)
Suppose $T$ is normal. Because $V$ is a nonzero finite-dimensional complex inner product space, the [[Chapter 2 - The Spectral Theorem|Complex Spectral Theorem]] applies and guarantees the existence of an orthonormal basis $(e_1, \dots, e_n)$ of $V$ ($n := \dim V \ge 1$) consisting of eigenvectors of $T$, with corresponding eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{C}$ satisfying $T e_j = \lambda_j e_j$ for every $j \in \{1, \dots, n\}$. Because $T$ is normal on $V$, the [[Proof of Null Space, Range, Shift, and Eigenvector Properties of Normal Operators|eigenvector adjoint property of normal operators]] yields:
$$
\begin{gather}
T^* e_j = \bar{\lambda}_j e_j \qquad \forall j \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
Let $\mu_1, \dots, \mu_r \in \mathbb{C}$ ($1 \le r \le n$) denote the distinct elements of $\{\lambda_1, \dots, \lambda_n\}$. Define the Lagrange interpolating polynomial $p \in \mathcal{P}(\mathbb{C})$ by:
$$
p(z) := \sum_{k=1}^r \bar{\mu}_k \prod_{\substack{1 \le \ell \le r \\ \ell \ne k}} \frac{z - \mu_\ell}{\mu_k - \mu_\ell},
$$
where an empty product (when $r = 1$) is taken to be $1$. Because $\mu_1, \dots, \mu_r$ are pairwise distinct, $\mu_k - \mu_\ell \ne 0$ whenever $k \ne \ell$, so $p \in \mathcal{P}(\mathbb{C})$ is well-defined. For each $m \in \{1, \dots, r\}$, evaluating $p$ at $\mu_m$ causes every summand with $k \ne m$ to vanish (since its product contains the factor $\frac{\mu_m - \mu_m}{\mu_k - \mu_m} = 0$), while the summand $k = m$ has every factor equal to $\frac{\mu_m - \mu_\ell}{\mu_m - \mu_\ell} = 1$. Hence $p(\mu_m) = \bar{\mu}_m$ for all $m \in \{1, \dots, r\}$, and therefore $p(\lambda_j) = \bar{\lambda}_j$ for all $j \in \{1, \dots, n\}$.

Write $p(z) = \sum_{s=0}^d b_s z^s$ with $b_0, \dots, b_d \in \mathbb{C}$. For every $j \in \{1, \dots, n\}$ and every integer $s \ge 0$, induction on $s$ gives $T^s e_j = \lambda_j^s e_j$ (base case $T^0 e_j = I_V e_j = \lambda_j^0 e_j$; inductive step $T^{s+1} e_j = T(\lambda_j^s e_j) = \lambda_j^{s+1} e_j$). Using step 1:
$$
\begin{gather}
p(T) e_j = \sum_{s=0}^d b_s T^s e_j = \left(\sum_{s=0}^d b_s \lambda_j^s\right) e_j = p(\lambda_j) e_j = \bar{\lambda}_j e_j = T^* e_j \qquad \forall j \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
Because $(e_1, \dots, e_n)$ is a basis of $V$, any $v \in V$ admits an expansion $v = \sum_{j=1}^n c_j e_j$ with $c_1, \dots, c_n \in \mathbb{C}$. By linearity of $p(T)$ and $T^*$ together with step 2:
$$
p(T) v = \sum_{j=1}^n c_j p(T) e_j = \sum_{j=1}^n c_j T^* e_j = T^* v \qquad \forall v \in V.
$$
Therefore $T^* = p(T)$.

---
### Fuglede's Theorem ($ST = TS \implies ST^* = T^* S$)
Suppose $T \in \mathcal{L}(V)$ is normal and $S \in \mathcal{L}(V)$ satisfies $ST = TS$. By the preceding part, there exists a polynomial $p(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{C})$ such that $T^* = p(T)$.

First, $S T^k = T^k S$ holds for every integer $k \ge 0$ by mathematical induction:
1. **Base Case ($k = 0$):** $S T^0 = S I_V = S = I_V S = T^0 S$.
2. **Inductive Step:** Assume $S T^k = T^k S$ for some integer $k \ge 0$. By associativity of operator composition and $ST = TS$:
$$
S T^{k+1} = (S T^k) T = (T^k S) T = T^k (ST) = T^k (TS) = T^{k+1} S.
$$
Using linearity of operator composition, $T^* = p(T)$, and $S T^k = T^k S$ for all $k \ge 0$:
$$
S T^* = S \left(\sum_{k=0}^m a_k T^k\right) = \sum_{k=0}^m a_k S T^k = \sum_{k=0}^m a_k T^k S = \left(\sum_{k=0}^m a_k T^k\right) S = T^* S.
$$
Thus $S$ commutes with $T^*$.
$$\textbf{Q.E.D.}$$