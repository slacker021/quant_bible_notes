---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, where $\mathbb{R}$ is identified with the real subfield $\{x + 0i : x \in \mathbb{R}\} \subseteq \mathbb{C}$ when $\mathbb{F} = \mathbb{C}$ . By [[Proof of Vector Space Structure of Function Spaces|the properties of vector space structure of a function space]], $\mathbb{F}^{\mathbb{F}}$ is a vector space over $\mathbb{F}$ under pointwise addition and scalar multiplication, with additive identity the zero function $0_{\mathbb{F}^{\mathbb{F}}}(z) := 0_{\mathbb{F}}$ for all $z \in \mathbb{F}$. Define the monomial functions $e_k : \mathbb{F} \to \mathbb{F}$ for integers $k \ge 0$ by $e_0(z) := 1_{\mathbb{F}}$ and $e_k(z) := z^k$ for $k \in \mathbb{N}$, written concisely as $1, z, z^2, \dots, z^m$. Let $\mathcal{P}(\mathbb{F}) \subseteq \mathbb{F}^{\mathbb{F}}$ denote the set of all functions $p : \mathbb{F} \to \mathbb{F}$ admitting a representation $p(z) = \sum_{k=0}^m a_k z^k$ for some integer $m \ge 0$ and coefficients $a_0, \dots, a_m \in \mathbb{F}$, and for each integer $m \ge 0$, let $\mathcal{P}_m(\mathbb{F}) := \{p \in \mathcal{P}(\mathbb{F}) : \deg p \le m\}$ denote the set of polynomials of degree at most $m$ (with $\deg 0_{\mathcal{P}(\mathbb{F})} := -\infty$, and using the convention $z^0 := 1_{\mathbb{F}}$ for all $z \in \mathbb{F}$). Taking $m = 2$ and $p(z) := 1_{\mathbb{F}} + z^2 \in \mathcal{P}_2(\mathbb{F}) \subseteq \mathcal{P}(\mathbb{F})$, which satisfies $p(0_{\mathbb{F}}) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, confirms non-vacuity and non-degeneracy across all three propositions.

---
# Proposition 1
The three conditions of the [[Proof of the Subspace Criterion|subspace criterion]] are verified for $\mathcal{P}(\mathbb{F}) \subseteq \mathbb{F}^{\mathbb{F}}$:
1. **Additive Identity:** Taking $m = 0$ and $a_0 = 0_{\mathbb{F}}$ expresses the zero function as $0_{\mathbb{F}^{\mathbb{F}}}(z) = 0_{\mathbb{F}} = 0_{\mathbb{F}} e_0(z)$ for all $z \in \mathbb{F}$, so $0_{\mathbb{F}^{\mathbb{F}}} \in \mathcal{P}(\mathbb{F})$.
2. **Closure under Addition:** Let $p, q \in \mathcal{P}(\mathbb{F})$ be arbitrary, represented as $p(z) = \sum_{k=0}^m a_k z^k$ and $q(z) = \sum_{k=0}^n b_k z^k$ for integers $m, n \ge 0$ and scalars $a_k, b_k \in \mathbb{F}$. Setting $N := \max(m, n) \ge 0$ and extending each coefficient list with $a_k := 0_{\mathbb{F}}$ for $m < k \le N$ and $b_k := 0_{\mathbb{F}}$ for $n < k \le N$ leaves $p(z)$ and $q(z)$ unchanged for all $z \in \mathbb{F}$. Pointwise addition in $\mathbb{F}^{\mathbb{F}}$ and distributivity in $\mathbb{F}$ yield:
$$
\begin{gather}
(p + q)(z) = p(z) + q(z) = \sum_{k=0}^N (a_k + b_k) z^k \quad \forall z \in \mathbb{F} \tag{1}
\end{gather}
$$
Because $a_k + b_k \in \mathbb{F}$ for $0 \le k \le N$, step 1 places $p + q \in \mathcal{P}(\mathbb{F})$.
3. **Closure under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $p(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{F})$ be arbitrary. Pointwise scalar multiplication in $\mathbb{F}^{\mathbb{F}}$ and distributivity in $\mathbb{F}$ yield:
$$
\begin{gather}
(\lambda p)(z) = \lambda p(z) = \sum_{k=0}^m (\lambda a_k) z^k \quad \forall z \in \mathbb{F} \tag{2}
\end{gather}
$$
Because $\lambda a_k \in \mathbb{F}$ for $0 \le k \le m$, step 2 places $\lambda p \in \mathcal{P}(\mathbb{F})$.

[[Proof of the Subspace Criterion|Thus]], $\mathcal{P}(\mathbb{F})$ is a subspace of $\mathbb{F}^{\mathbb{F}}$ (and therefore a vector space over $\mathbb{F}$, hereafter writing $0_{\mathcal{P}(\mathbb{F})} := 0_{\mathbb{F}^{\mathbb{F}}}$).

Now fix any integer $m \ge 0$. For each index $k \in \{0, \dots, m\}$, setting $a_k := 1_{\mathbb{F}}$ and $a_j := 0_{\mathbb{F}}$ for $j \in \{0, \dots, m\} \setminus \{k\}$ shows $e_k \in \mathcal{P}(\mathbb{F})$. To verify $\mathcal{P}_m(\mathbb{F}) = \operatorname{span}(1, z, \dots, z^m)$, note first that if $p \in \mathcal{P}_m(\mathbb{F})$, then either $p = 0_{\mathcal{P}(\mathbb{F})} = \sum_{k=0}^m 0_{\mathbb{F}} e_k \in \operatorname{span}(1, z, \dots, z^m)$, or $p$ has degree $d \le m$ and admits a representation $p(z) = \sum_{k=0}^d a_k z^k$; padding with $a_k := 0_{\mathbb{F}}$ for $d < k \le m$ yields $p \in \operatorname{span}(1, z, \dots, z^m)$. Conversely, if $p = \sum_{k=0}^m a_k e_k \in \operatorname{span}(1, z, \dots, z^m)$, then either all $a_k = 0_{\mathbb{F}}$ (so $p = 0_{\mathcal{P}(\mathbb{F})}$ and $\deg p = -\infty \le m$), or there is a largest index $d \in \{0, \dots, m\}$ with $a_d \neq 0_{\mathbb{F}}$; by Proposition 2 (whose proof below does not depend on $\mathcal{P}_m(\mathbb{F})$), the coefficients of a polynomial are uniquely determined, so $\deg p = d \le m$ and hence $p \in \mathcal{P}_m(\mathbb{F})$. Because $\mathcal{P}_m(\mathbb{F}) = \operatorname{span}(1, z, \dots, z^m)$ is the span of a finite list of vectors in $\mathcal{P}(\mathbb{F})$, the [[Proof that Span is the Smallest Containing Subspace|span being the smallest containing subspace]] guarantees that $\mathcal{P}_m(\mathbb{F})$ is a subspace of $\mathcal{P}(\mathbb{F})$.

---
# Proposition 2
First consider real coefficients $c_0, c_1, \dots, c_m \in \mathbb{R}$ ($m \ge 0$) satisfying:
$$
\begin{gather}
\sum_{k=0}^m c_k x^k = 0 \quad \forall x \in \mathbb{R} \tag{3}
\end{gather}
$$
Suppose for contradiction that the set $S := \{k \in \{0, \dots, m\} : c_k \neq 0\}$ is non-empty, and let $d := \max S \in \{0, \dots, m\}$, so $c_d \neq 0$ and $c_k = 0$ for all $k > d$: 
- **Case $d = 0$:** Because $0^0 = 1$ and $0^k = 0$ for all $k \ge 1$, evaluating step 3 at $x = 0 \in \mathbb{R}$ gives $c_0 = \sum_{k=0}^m c_k 0^k = 0$, contradicting $c_d \neq 0$.
- **Case $d \ge 1$:** For every natural number $n \in \mathbb{N} \subseteq \mathbb{R}$, evaluating step 3 at $x = n$ and discarding zero terms with $k > d$ yields $\sum_{k=0}^d c_k n^k = 0$. Because $n \ge 1 > 0$, Proposition 5 of [[Proof of Consequences of Order with Addition and Multiplication|ordered fields]] together with [[Proof that Induction Works|induction]] ensures $n^d > 0$. Dividing across by $n^d > 0$ gives:
$$
\begin{gather}
c_d + \sum_{k=0}^{d-1} c_k \left(\frac{1}{n}\right)^{d-k} = 0 \quad \forall n \in \mathbb{N} \tag{4}
\end{gather}
$$
To evaluate the limit of step 4 as $n \to \infty$, first verify $\lim_{n \to \infty} \frac{1}{n} = 0$. Let $\varepsilon > 0$ be arbitrary. Applying the [[Proof of the Principle of Archimedes|principle of Archimedes]] with step size $h = \varepsilon > 0$ and target $x = 1$ produces an integer $N \in \mathbb{Z}$ satisfying $(N - 1)\varepsilon \le 1 < N\varepsilon$. Because $1 > 0$ and $\varepsilon > 0$, necessarily $N > 0$, so $N \in \mathbb{N}$ and $\frac{1}{N} < \varepsilon$. For every $n \in \mathbb{N}$ with $n > N$, $0 < N < n$, whence Proposition 13 of the [[Proof of Consequences of Order with Addition and Multiplication|order axiom consequences]] yields:
$$
\begin{gather}
\left|\frac{1}{n} - 0\right| = \frac{1}{n} < \frac{1}{N} < \varepsilon \quad \forall n > N \tag{5}
\end{gather}
$$
Step 5 establishes $\lim_{n \to \infty} \frac{1}{n} = 0$. Note that limits of real sequences correspond to limits over the sequence filter base $\mathcal{B}(\mathbb{N}) := \{\{n \in \mathbb{N} : n > N\} : N \in \mathbb{N}\}$, which is a valid filter base because every tail $\{n \in \mathbb{N} : n > N\}$ contains $N + 1$ (non-empty) and the intersection of tails indexed by $N_1, N_2 \in \mathbb{N}$ contains the tail indexed by $\max(N_1, N_2) \in \mathbb{N}$. For every exponent $j \in \mathbb{N}$ with $1 \le j \le d$, Theorem 5 of [[Proof of Arithmetic Operations Involving Limits|arithmetic operations involving limits]] yields $\lim_{n \to \infty} \left(\frac{1}{n}\right)^j = 0^j = 0$. Combining Theorem 4 and Theorem 1 of [[Proof of Arithmetic Operations Involving Limits|arithmetic operations involving limits]]  with Theorem 1 of [[Proof of General Limit Properties|general limit properties]] for the constant $c_d$ over $\mathcal{B}(\mathbb{N})$ gives:
$$
\begin{gather}
\lim_{n \to \infty} \left(c_d + \sum_{k=0}^{d-1} c_k \left(\frac{1}{n}\right)^{d-k}\right) = c_d + \sum_{k=0}^{d-1} c_k \cdot 0 = c_d \tag{6}
\end{gather}
$$
Concurrently, Theorem 1 of [[Proof of General Limit Properties|general limit properties]] over $\mathcal{B}(\mathbb{N})$ guarantees that the constant zero sequence on the right-hand side of step 4 converges to $0$. By uniqueness of limits over a filter base step 4 and step 6 force $c_d = 0$, contradicting $c_d \neq 0$.

Consequently, $S = \emptyset$, so $c_0 = \cdots = c_m = 0$ whenever step 3 holds over $\mathbb{R}$.

Now let $a_0, \dots, a_m \in \mathbb{F}$ satisfy $\sum_{k=0}^m a_k z^k = 0_{\mathbb{F}}$ for all $z \in \mathbb{F}$. Restricting $z$ to the real subfield $x \in \mathbb{R} \subseteq \mathbb{F}$ gives $\sum_{k=0}^m a_k x^k = 0_{\mathbb{F}}$ for all $x \in \mathbb{R}$.
- When $\mathbb{F} = \mathbb{R}$, the coefficients $a_k$ already lie in $\mathbb{R}$, so the real-coefficient result directly forces $a_0 = \cdots = a_m = 0_{\mathbb{R}}$.
- When $\mathbb{F} = \mathbb{C}$, write each coefficient in Cartesian form $a_k = u_k + i v_k$ with $u_k, v_k \in \mathbb{R}$. Since $x^k \in \mathbb{R}$ for every $x \in \mathbb{R}$, distributivity in $\mathbb{C}$ gives:
$$
\begin{gather}
\left(\sum_{k=0}^m u_k x^k\right) + i\left(\sum_{k=0}^m v_k x^k\right) = \sum_{k=0}^m (u_k + i v_k) x^k = 0_{\mathbb{C}} \quad \forall x \in \mathbb{R} \tag{7}
\end{gather}
$$
Because both bracketed sums in step 7 belong to $\mathbb{R}$ and a complex number vanishes if and only if both its real and imaginary parts vanish, step 7 yields $\sum_{k=0}^m u_k x^k = 0$ and $\sum_{k=0}^m v_k x^k = 0$ for all $x \in \mathbb{R}$. Applying the real-coefficient result to both identities yields $u_k = 0$ and $v_k = 0$, whence $a_k = 0 + i0 = 0_{\mathbb{C}}$ for every $k \in \{0, \dots, m\}$.

To conclude coefficient uniqueness, suppose any polynomial $p \in \mathcal{P}(\mathbb{F})$ admits two representations $p(z) = \sum_{k=0}^m a_k z^k$ and $p(z) = \sum_{k=0}^n b_k z^k$ for all $z \in \mathbb{F}$. Without loss of generality (exchanging the two representations if $m > n$), assume $m \le n$ and define $a_k := 0_{\mathbb{F}}$ for $m < k \le n$. Subtracting the two representations yields $\sum_{k=0}^n (a_k - b_k) z^k = 0_{\mathbb{F}}$ for all $z \in \mathbb{F}$, so the zero-polynomial property established above forces $a_k - b_k = 0_{\mathbb{F}}$, meaning $a_k = b_k$ for all $0 \le k \le m$ and $b_k = 0_{\mathbb{F}}$ for all $m < k \le n$.

Finally, if $p \in \mathcal{P}(\mathbb{F}) \setminus \{0_{\mathcal{P}(\mathbb{F})}\}$, every representation $p(z) = \sum_{k=0}^m a_k z^k$ contains at least one nonzero coefficient (otherwise $p = 0_{\mathcal{P}(\mathbb{F})}$). Let $d := \max\{k \in \{0, \dots, m\} : a_k \neq 0_{\mathbb{F}}\}$. Because any alternative representation $p(z) = \sum_{k=0}^n b_k z^k$ has identical coefficients up to $\min(m, n)$ and zero coefficients above $\min(m, n)$, necessarily $d \le \min(m, n)$ (otherwise $a_d = 0_{\mathbb{F}}$, a contradiction), so $b_d$ is defined with $b_d = a_d \neq 0_{\mathbb{F}}$ and $b_k = 0_{\mathbb{F}}$ for all $k$ with $d < k \le n$, giving $\max\{k \in \{0, \dots, n\} : b_k \neq 0_{\mathbb{F}}\} = d$ as well. Hence $\deg p := d \in \{0, 1, 2, \dots\}$ is uniquely determined by $p$ independently of representation (with $\deg 0_{\mathcal{P}(\mathbb{F})} := -\infty$).

---
# Proposition 3
For every integer $m \ge 0$, Proposition 1 establishes that $\mathcal{P}_m(\mathbb{F}) = \operatorname{span}(1, z, \dots, z^m)$ is a vector space over $\mathbb{F}$ spanned by the finite list $(1, z, \dots, z^m)$ of length $m + 1$. Therefore $\mathcal{P}_m(\mathbb{F})$ is finite-dimensional.

To prove that $\mathcal{P}(\mathbb{F})$ is infinite-dimensional, proceed by contradiction and assume that $\mathcal{P}(\mathbb{F})$ is spanned by some finite list $p_1, \dots, p_r$ of length $r \ge 0$ in $\mathcal{P}(\mathbb{F})$: 
- **Boundary Case $r = 0$ (Empty List):** When $r = 0$, [[Proof that Span is the Smallest Containing Subspace|the smallest containing subspace]] gives $\operatorname{span}(()) = \{0_{\mathcal{P}(\mathbb{F})}\}$. Yet the constant polynomial $e_0(z) = 1_{\mathbb{F}}$ belongs to $\mathcal{P}(\mathbb{F})$ and satisfies $e_0(0_{\mathbb{F}}) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}} = 0_{\mathcal{P}(\mathbb{F})}(0_{\mathbb{F}})$, contradicting $\mathcal{P}(\mathbb{F}) = \operatorname{span}(())$.
- **Boundary Case $r \ge 1$ with All-Zero Polynomials:** If $p_1 = \cdots = p_r = 0_{\mathcal{P}(\mathbb{F})}$, then for any scalars $c_1, \dots, c_r \in \mathbb{F}$, Proposition 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|arithmetic properties of vector spaces]] yields $\sum_{k=1}^r c_k p_k = 0_{\mathcal{P}(\mathbb{F})}$, giving $\operatorname{span}(p_1, \dots, p_r) = \{0_{\mathcal{P}(\mathbb{F})}\}$ and again excluding $e_0 \in \mathcal{P}(\mathbb{F})$.
- **General Case ($r \ge 1$ with At Least One Nonzero Polynomial):** The index set $I := \{k \in \{1, \dots, r\} : p_k \neq 0_{\mathcal{P}(\mathbb{F})}\}$ is non-empty. By Proposition 2, each $p_k$ ($k \in I$) has a well-defined nonnegative integer degree $\deg p_k \ge 0$, allowing the definition:
$$
\begin{gather}
M := \max_{k \in I} \deg p_k \ge 0 \tag{8}
\end{gather}
$$
Consider the monomial $q(z) := z^{M+1} = e_{M+1}(z) \in \mathcal{P}(\mathbb{F})$. Because $M + 1 \ge 1$ and $q(z) = 1_{\mathbb{F}} z^{M+1}$ has leading coefficient $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, Proposition 2 establishes $q \neq 0_{\mathcal{P}(\mathbb{F})}$ and $\deg q = M + 1 > M$.

On the other hand, let $p \in \operatorname{span}(p_1, \dots, p_r)$ be arbitrary, and write $p = \sum_{k=1}^r c_k p_k = \sum_{k \in I} c_k p_k$ for scalars $c_1, \dots, c_r \in \mathbb{F}$. By step 8, each $p_k$ ($k \in I$) satisfies $\deg p_k \le M$, so each $p_k$ admits a representation $p_k(z) = \sum_{j=0}^M a_{k,j} z^j$ (with zero padding for $j > \deg p_k$). Substituting into $p$ gives:
$$
\begin{gather}
p(z) = \sum_{k \in I} c_k \sum_{j=0}^M a_{k,j} z^j = \sum_{j=0}^M \left(\sum_{k \in I} c_k a_{k,j}\right) z^j \quad \forall z \in \mathbb{F} \tag{9}
\end{gather}
$$
Step 9 places every element $p \in \operatorname{span}(p_1, \dots, p_r)$ inside $\mathcal{P}_M(\mathbb{F})$. If $q$ belonged to $\operatorname{span}(p_1, \dots, p_r)$, step 9 would express $q(z)$ as $\sum_{j=0}^M b_j z^j$ with $b_j \in \mathbb{F}$ and zero coefficient for $z^{M+1}$, contradicting Proposition 2 because $\deg q = M + 1 > M$ (equivalently, $\sum_{j=0}^M b_j z^j + (-1_{\mathbb{F}})z^{M+1} = 0_{\mathbb{F}}$ forces $-1_{\mathbb{F}} = 0_{\mathbb{F}}$). Therefore $q \in \mathcal{P}(\mathbb{F}) \setminus \operatorname{span}(p_1, \dots, p_r)$, contradicting $\mathcal{P}(\mathbb{F}) = \operatorname{span}(p_1, \dots, p_r)$.

Hence no finite list in $\mathcal{P}(\mathbb{F})$ spans $\mathcal{P}(\mathbb{F})$, proving that $\mathcal{P}(\mathbb{F})$ is infinite-dimensional.
$$\textbf{Q.E.D.}$$