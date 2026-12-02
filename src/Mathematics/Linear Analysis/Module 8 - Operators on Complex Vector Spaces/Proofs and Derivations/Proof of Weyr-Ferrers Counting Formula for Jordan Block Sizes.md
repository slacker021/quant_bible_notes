---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\mathcal{B}$ be a Jordan basis of $V$ for $T$ ([[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]]). For any scalar $\lambda \in \mathbb{C}$ and any integer $k \ge 1$, let $b_{\ge k}(\lambda, T)$ denote the number of Jordan blocks $J_s(\lambda)$ in $\mathcal{M}(T, \mathcal{B})$ of size $s \ge k$, and let $b_k(\lambda, T)$ denote the number of Jordan blocks $J_k(\lambda)$ in $\mathcal{M}(T, \mathcal{B})$ of exact size $k$, with $(T - \lambda I_V)^0 := I_V$. Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (z_1 + z_2, z_2, z_3)$—whose Jordan canonical form is $\operatorname{diag}\!\big(J_2(1), J_1(1)\big)$, giving $b_{\ge 1}(1, T) = 2 = \dim\operatorname{null}(T - I_V) - 0$, $b_{\ge 2}(1, T) = 1 = 3 - 2$, $b_1(1, T) = 1$, and $b_2(1, T) = 1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), $\mathcal{B} = ()$, $b_{\ge k}(\lambda, T) = b_k(\lambda, T) = 0$ for all $\lambda \in \mathbb{C}$ and $k \ge 1$, and $\dim\operatorname{null}(T - \lambda I_V)^k = 0$ for all $k \ge 0$, so both formulas hold directly as $0 = 0$. Assume henceforth that $n \ge 1$.

Because $\mathcal{B}$ is a Jordan basis of $V$ for $T$, $\mathcal{B}$ decomposes into Jordan chains $\mathcal{C}_1, \dots, \mathcal{C}_p$ ($p \ge 1$) with associated scalars $\alpha_1, \dots, \alpha_p \in \mathbb{C}$ and lengths $s_1, \dots, s_p \ge 1$ such that $\sum_{i=1}^p s_i = n$, each subspace $U_i := \operatorname{span}(\mathcal{C}_i)$ is $T$-invariant with $\mathcal{M}(T|_{U_i}, \mathcal{C}_i) = J_{s_i}(\alpha_i)$, and
$$
\begin{gather}
V = U_1 \oplus U_2 \oplus \cdots \oplus U_p. \tag{1}
\end{gather}
$$

Fix an arbitrary scalar $\lambda \in \mathbb{C}$ and an integer $k \ge 0$. Because each $U_i$ is $T$-invariant, each $U_i$ is invariant under $(T - \lambda I_V)^k$. For any $v \in V$, step 1 gives a unique decomposition $v = u_1 + \cdots + u_p$ with $u_i \in U_i$, and
$$
\begin{gather}
(T - \lambda I_V)^k v = \sum_{i=1}^p (T - \lambda I_V)^k u_i, \tag{2}
\end{gather}
$$
where $(T - \lambda I_V)^k u_i \in U_i$ for each $i \in \{1, \dots, p\}$. By directness of the sum in step 1, $(T - \lambda I_V)^k v = 0_V$ if and only if $(T - \lambda I_V)^k u_i = 0_V$ for all $i \in \{1, \dots, p\}$. Hence
$$
\begin{gather}
\operatorname{null}(T - \lambda I_V)^k = \bigoplus_{i=1}^p \operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k. \tag{3}
\end{gather}
$$
By [[Proof of Concatenation of Bases for Direct Sums]] (or [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]]),
$$
\begin{gather}
\dim\operatorname{null}(T - \lambda I_V)^k = \sum_{i=1}^p \dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k. \tag{4}
\end{gather}
$$

Now evaluate $\dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k$ for each $i \in \{1, \dots, p\}$ in two mutually exclusive cases:

1. **Case $\alpha_i \neq \lambda$:** Write $A_i := (T - \lambda I_V)|_{U_i} \in \mathcal{L}(U_i)$. With respect to $\mathcal{C}_i = (v_1, \dots, v_{s_i})$, $A_i v_1 = (\alpha_i - \lambda) v_1$ and $A_i v_r = v_{r-1} + (\alpha_i - \lambda) v_r$ for $2 \le r \le s_i$. If $u = \sum_{r=1}^{s_i} c_r v_r \in \operatorname{null} A_i$, then
$$
\begin{gather}
0_V = A_i u = \sum_{r=1}^{s_i-1} \big((\alpha_i - \lambda) c_r + c_{r+1}\big) v_r + (\alpha_i - \lambda) c_{s_i} v_{s_i}. \tag{5}
\end{gather}
$$
Because $\mathcal{C}_i$ is linearly independent and $\alpha_i - \lambda \neq 0_{\mathbb{C}}$, step 5 forces $c_{s_i} = 0_{\mathbb{C}}$, and then inductively $c_{s_i-1} = \cdots = c_1 = 0_{\mathbb{C}}$, so $\operatorname{null} A_i = \{0_V\}$. By [[Chapter 4 - Invertibility and Isomorphisms]], $A_i$ is invertible on the finite-dimensional space $U_i$, and therefore its power $A_i^k$ is also invertible for every $k \ge 0$, yielding
$$
\begin{gather}
\dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k = 0. \tag{6}
\end{gather}
$$

2. **Case $\alpha_i = \lambda$:** Write $N_i := (T - \lambda I_V)|_{U_i} \in \mathcal{L}(U_i)$ and $\mathcal{C}_i = (v_1, \dots, v_{s_i})$, so $N_i v_1 = 0_V$ and $N_i v_r = v_{r-1}$ for $2 \le r \le s_i$.
   - If $k \ge s_i$, then for every $r \in \{1, \dots, s_i\}$, $N_i^k v_r = N_i^{k-r+1} v_1 = 0_V$ because $k - r + 1 \ge 1$. Hence $N_i^k = 0_{\mathcal{L}(U_i)}$, so $\operatorname{null} N_i^k = U_i$ and $\dim\operatorname{null} N_i^k = s_i$.
   - If $0 \le k < s_i$, then $N_i^k v_r = 0_V$ for $1 \le r \le k$ (vacuously for $k = 0$), whereas $N_i^k v_r = v_{r-k}$ for $k + 1 \le r \le s_i$. For any $u = \sum_{r=1}^{s_i} c_r v_r \in U_i$,
     $$
     \begin{gather}
     N_i^k u = \sum_{r=k+1}^{s_i} c_r v_{r-k}. \tag{7}
     \end{gather}
     $$
     By linear independence of $(v_1, \dots, v_{s_i-k})$, step 7 vanishes if and only if $c_{k+1} = \cdots = c_{s_i} = 0_{\mathbb{C}}$, which holds if and only if $u \in \operatorname{span}(v_1, \dots, v_k)$ (with $\operatorname{span}() = \{0_V\}$ when $k = 0$). Since $(v_1, \dots, v_k)$ is a basis of this span, $\dim\operatorname{null} N_i^k = k$.

   Combining both subcases gives, for every $k \ge 0$,
   $$
   \begin{gather}
   \dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k = \min(k, s_i). \tag{8}
   \end{gather}
   $$

Substituting steps 6 and 8 into step 4 yields, for every $k \ge 0$,
$$
\begin{gather}
\dim\operatorname{null}(T - \lambda I_V)^k = \sum_{\substack{1 \le i \le p \\ \alpha_i = \lambda}} \min(k, s_i). \tag{9}
\end{gather}
$$
For any integer $k \ge 1$ and any integer $s \ge 1$, the first difference $\min(k, s) - \min(k - 1, s)$ equals $1$ if $s \ge k$ and $0$ if $s < k$. Subtracting step 9 at $k - 1$ from step 9 at $k$ therefore produces the Weyr-Ferrers counting formula for blocks of size at least $k$:
$$
\begin{gather}
b_{\ge k}(\lambda, T) = \sum_{\substack{1 \le i \le p \\ \alpha_i = \lambda}} \big(\min(k, s_i) - \min(k - 1, s_i)\big) = \dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1}. \tag{10}
\end{gather}
$$
(Equivalently, by the Fundamental Theorem of Linear Maps in [[Chapter 2 - Null Spaces and Ranges]], $\dim\operatorname{null}(T - \lambda I_V)^r = n - \operatorname{rank}(T - \lambda I_V)^r$ for all $r \ge 0$, so $b_{\ge k}(\lambda, T) = \operatorname{rank}(T - \lambda I_V)^{k-1} - \operatorname{rank}(T - \lambda I_V)^k$.)

Finally, every Jordan block for $\lambda$ of size at least $k$ has either exact size $k$ or size at least $k + 1$, so $b_{\ge k}(\lambda, T) = b_k(\lambda, T) + b_{\ge k+1}(\lambda, T)$. Rearranging and applying step 10 at indices $k$ and $k + 1$ establishes
$$
\begin{gather}
b_k(\lambda, T) = b_{\ge k}(\lambda, T) - b_{\ge k+1}(\lambda, T) = 2\dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1} - \dim\operatorname{null}(T - \lambda I_V)^{k+1}, \tag{11}
\end{gather}
$$
and equivalently $b_k(\lambda, T) = \operatorname{rank}(T - \lambda I_V)^{k-1} - 2\operatorname{rank}(T - \lambda I_V)^k + \operatorname{rank}(T - \lambda I_V)^{k+1}$.
$$\textbf{Q.E.D.}$$