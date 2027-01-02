---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $n \ge 1$ be a positive integer.

Taking $n = 3$ and $A = \begin{pmatrix} 2 & 1 & 0 \\ 0 & 3 & 4 \\ 0 & 0 & 5 \end{pmatrix}$ (upper-triangular, and also block upper-triangular with $1$-by-$1$ block $A_1 = (2)$ and $2$-by-$2$ block $A_2 = \begin{pmatrix} 3 & 4 \\ 0 & 5 \end{pmatrix}$) supplies an explicit **Non-Vacuity Witness**: $\det A = 2 \cdot 3 \cdot 5 = 30 = (\det A_1)(\det A_2)$.

---
### Determinant of an Upper-Triangular Matrix
Let $A \in \mathbb{F}^{n,n}$ be an upper-triangular matrix (so $A_{j,k} = 0$ whenever $j > k$) with diagonal entries $\lambda_k := A_{k,k} \in \mathbb{F}$ for $k \in \{1, \dots, n\}$.

Let $(j_1, \dots, j_n) \in \operatorname{perm}_n$ be any permutation other than $(1, \dots, n)$. It is claimed that there exists $k \in \{1, \dots, n\}$ such that $j_k > k$. Indeed, if $j_k \le k$ held for every $k \in \{1, \dots, n\}$, then $j_1 \in \{1, \dots, n\}$ and $j_1 \le 1$ would force $j_1 = 1$; inductively, if $j_r = r$ for all $1 \le r < k$, then $j_k \notin \{j_1, \dots, j_{k-1}\} = \{1, \dots, k-1\}$ would force $j_k \ge k$, which together with $j_k \le k$ would give $j_k = k$. By induction, $j_k = k$ for every $k \in \{1, \dots, n\}$, contradicting $(j_1, \dots, j_n) \neq (1, \dots, n)$.

For this index $k$ with $j_k > k$, the upper-triangularity of $A$ gives $A_{j_k, k} = 0$, so the product $A_{j_1, 1} \cdots A_{j_n, n}$ vanishes. In the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz expansion]] of $\det A$, every term with $(j_1, \dots, j_n) \neq (1, \dots, n)$ is therefore $0$, leaving only the identity permutation $(1, \dots, n)$:
$$
\det A = \operatorname{sign}(1, \dots, n)\, A_{1,1} \cdots A_{n,n} = 1 \cdot \lambda_1 \cdots \lambda_n = \lambda_1 \cdots \lambda_n, \tag{1}
$$
where $\operatorname{sign}(1, \dots, n) = 1$ because $(1, \dots, n)$ has $0$ [[Chapter 2 - Alternating Multilinear Forms|inversions]].

---
### Two-Block Upper-Triangular Lemma
Let $p, q \ge 1$ be positive integers with $N := p + q$, and let $M \in \mathbb{F}^{N,N}$ be a $2$-by-$2$ block upper-triangular matrix
$$
M = \begin{pmatrix} P & Q \\ 0 & R \end{pmatrix},
$$
where $P \in \mathbb{F}^{p,p}$, $R \in \mathbb{F}^{q,q}$, and $Q \in \mathbb{F}^{p,q}$. By the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz permutation expansion formula]],
$$
\det M = \sum_{(j_1, \dots, j_N) \in \operatorname{perm}_N} \operatorname{sign}(j_1, \dots, j_N)\, M_{j_1, 1} \cdots M_{j_p, p}\, M_{j_{p+1}, p+1} \cdots M_{j_N, N}. \tag{2}
$$
Suppose $(j_1, \dots, j_N) \in \operatorname{perm}_N$ produces a nonzero summand in step 2. For every $k \in \{1, \dots, p\}$, $M_{j_k, k} \neq 0$ implies $j_k \le p$ (because $M_{j,k} = 0$ for all $j > p$ and $k \le p$). Since $j_1, \dots, j_p$ are $p$ pairwise distinct elements of $\{1, \dots, p\}$, the tuple $\sigma := (j_1, \dots, j_p)$ belongs to $\operatorname{perm}_p$. Consequently, the remaining $q$ distinct entries $j_{p+1}, \dots, j_N$ must be a permutation of $\{p+1, \dots, p+q\}$; setting $\tau_r := j_{p+r} - p$ for $r \in \{1, \dots, q\}$ gives $\tau := (\tau_1, \dots, \tau_q) \in \operatorname{perm}_q$.

Conversely, every pair $(\sigma, \tau) \in \operatorname{perm}_p \times \operatorname{perm}_q$ defines a permutation $\pi(\sigma, \tau) := (\sigma_1, \dots, \sigma_p, p + \tau_1, \dots, p + \tau_q) \in \operatorname{perm}_N$ (since its first $p$ entries list $\{1, \dots, p\}$ once each and its last $q$ entries list $\{p+1, \dots, N\}$ once each), and the map $\pi : \operatorname{perm}_p \times \operatorname{perm}_q \to \operatorname{perm}_N$ is injective because $\sigma$ and $\tau$ are uniquely recovered via $\sigma_k = \pi(\sigma, \tau)_k$ ($1 \le k \le p$) and $\tau_r = \pi(\sigma, \tau)_{p+r} - p$ ($1 \le r \le q$). Because each integer in $\{1, \dots, N\}$ appears once in $\pi(\sigma, \tau)$, its [[Chapter 2 - Alternating Multilinear Forms|inversions]]—pairs $(u, v)$ with $1 \le u < v \le N$ where $u$ appears after $v$—correspond bijectively via $(a, b) \mapsto (\pi(\sigma, \tau)_b, \pi(\sigma, \tau)_a)$ to pairs of positions $1 \le a < b \le N$ with $\pi(\sigma, \tau)_a > \pi(\sigma, \tau)_b$ (and analogously for $\sigma$ and $\tau$). For any pair of positions $1 \le a < b \le N$:
- if $b \le p$, then $\pi(\sigma, \tau)_a > \pi(\sigma, \tau)_b$ if and only if $\sigma_a > \sigma_b$;
- if $a > p$, then $\pi(\sigma, \tau)_a > \pi(\sigma, \tau)_b$ if and only if $\tau_{a-p} > \tau_{b-p}$;
- if $a \le p < b$, then $\pi(\sigma, \tau)_a = \sigma_a \le p < p + \tau_{b-p} = \pi(\sigma, \tau)_b$, so no cross-block pair is an inversion.

Hence the number of inversions of $\pi(\sigma, \tau)$ equals the sum of the numbers of inversions of $\sigma$ and $\tau$, giving
$$
\operatorname{sign}(\pi(\sigma, \tau)) = \operatorname{sign}(\sigma)\operatorname{sign}(\tau). \tag{3}
$$
Moreover, $M_{\sigma_k, k} = P_{\sigma_k, k}$ for $1 \le k \le p$ and $M_{p+\tau_r, p+r} = R_{\tau_r, r}$ for $1 \le r \le q$. Restricting step 2 to permutations of the form $\pi(\sigma, \tau)$ and applying step 3 factors the sum as
$$
\begin{aligned}
\det M &= \sum_{\sigma \in \operatorname{perm}_p} \sum_{\tau \in \operatorname{perm}_q} \operatorname{sign}(\sigma)\operatorname{sign}(\tau)\, P_{\sigma_1, 1} \cdots P_{\sigma_p, p}\, R_{\tau_1, 1} \cdots R_{\tau_q, q} \\
&= \left(\sum_{\sigma \in \operatorname{perm}_p} \operatorname{sign}(\sigma)\, P_{\sigma_1, 1} \cdots P_{\sigma_p, p}\right) \left(\sum_{\tau \in \operatorname{perm}_q} \operatorname{sign}(\tau)\, R_{\tau_1, 1} \cdots R_{\tau_q, q}\right) \\
&= (\det P)(\det R),
\end{aligned} \tag{4}
$$
where the final equality uses the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz permutation expansion formula]] for $P$ and $R$.

---
### Induction for $m$-Block Upper-Triangular Matrices
Let $m \ge 1$ be a positive integer, let $n_1, \dots, n_m \ge 1$ be positive integers with $n = \sum_{k=1}^m n_k$, and let $A \in \mathbb{F}^{n,n}$ be a block upper-triangular matrix with square diagonal blocks $A_k \in \mathbb{F}^{n_k, n_k}$ ($1 \le k \le m$) and upper-right blocks $B_{r,s} \in \mathbb{F}^{n_r, n_s}$ ($1 \le r < s \le m$):
$$
A = \begin{pmatrix} A_1 & B_{1,2} & \cdots & B_{1,m} \\ 0 & A_2 & \cdots & B_{2,m} \\ \vdots & \vdots & \ddots & \vdots \\ 0 & 0 & \cdots & A_m \end{pmatrix}.
$$
Proceed by induction on $m \ge 1$:
- *Base case ($m = 1$)*: $A = A_1$, so $\det A = \det A_1 = \prod_{k=1}^1 \det A_k$.
- *Inductive step*: Fix $m \ge 2$ and assume the identity holds for all block upper-triangular matrices with $m - 1$ square diagonal blocks. Partition $A$ as
  $$
  A = \begin{pmatrix} A_1 & Q \\ 0 & C \end{pmatrix},
  $$
  where $Q := (B_{1,2} \ \cdots \ B_{1,m}) \in \mathbb{F}^{n_1, n - n_1}$ and $C \in \mathbb{F}^{(n-n_1), (n-n_1)}$ is block upper-triangular with $m - 1$ square diagonal blocks $A_2, \dots, A_m$. Since $p := n_1 \ge 1$ and $q := n - n_1 = \sum_{k=2}^m n_k \ge 1$, applying step 4 with $P = A_1$ and $R = C$, and then applying the inductive hypothesis to $C$, gives
  $$
  \det A = (\det A_1)(\det C) = (\det A_1)\prod_{k=2}^m \det A_k = \prod_{k=1}^m \det A_k.
  $$

By induction, $\det A = \prod_{k=1}^m \det A_k$ for all $m \ge 1$.

$$
\textbf{Q.E.D.}
$$
