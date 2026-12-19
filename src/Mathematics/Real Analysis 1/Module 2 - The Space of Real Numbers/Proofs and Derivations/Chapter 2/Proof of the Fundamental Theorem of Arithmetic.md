---
dg-publish: true
---
Let $\mathbb{N}$ denote the set of natural numbers $\{1, 2, \dots\}$. An integer $p \in \mathbb{N} \setminus \{1\}$ is prime if its only divisors in $\mathbb{N}$ are $1$ and $p$.

--------------------------------------------------------------------------------
# Lemma 1
Let $m, a, b \in \mathbb{Z}$ with $m \ne 0$. If $m \mid (a \cdot b)$ and $\gcd(m, a) = 1$, then $m \mid b$.

Define $S := \{ u m + v a \in \mathbb{N} \mid u, v \in \mathbb{Z} \}$. Because $|m| = \operatorname{sgn}(m) m + 0 \cdot a \in S$, $S$ is a non-empty subset of $\mathbb{N}$. By the Well-Ordering Principle, $S$ possesses a minimal element $d := \min S = u_0 m + v_0 a$ for some $u_0, v_0 \in \mathbb{Z}$.

For $x \in \{m, a\}$, the set $R_x := \{ x - q d \mid q \in \mathbb{Z}, \, x - q d \ge 0 \}$ is non-empty (taking $q = -|x|$ gives $x + |x| d \ge x + |x| \ge 0$). If $0 \in R_x$, then $x = q_x d$ with remainder $r_x = 0$; otherwise $R_x \subseteq \mathbb{N}$ has a minimal element $r_x := \min R_x = x - q_x d \in \mathbb{N}$ by the Well-Ordering Principle, and $r_x < d$ (since $r_x \ge d$ would give $0 \le r_x - d = x - (q_x + 1)d \in R_x$, contradicting $0 \notin R_x$ or minimality). Writing $m = q_1 d + r_1$ and $a = q_2 d + r_2$ with $0 \le r_1, r_2 < d$, one has $r_1 = (1 - q_1 u_0) m + (-q_1 v_0) a$; if $r_1 > 0$, then $r_1 \in S$ with $r_1 < d$, contradicting the minimality of $d$. Thus $r_1 = 0$, so $d \mid m$, and symmetrically $d \mid a$. Because $\gcd(m, a) = 1$, it follows that $d = 1$, giving:
$$
u_0 m + v_0 a = 1 \tag{1}
$$
Multiplying (1) across by $b$ yields:
$$
u_0 m b + v_0 a b = b \tag{2}
$$
Because $m \mid (a \cdot b)$, there exists an integer $k \in \mathbb{Z}$ such that $a b = k m$. Substituting this expression into (2):
$$
u_0 m b + v_0 (k m) = b \implies m(u_0 b + v_0 k) = b \tag{3}
$$
Because $u_0, b, v_0, k \in \mathbb{Z}$, the quantity $u_0 b + v_0 k$ is an integer. Consequently, (3) demonstrates that $m \mid b$.

---
# Lemma 2
Let $p \in \mathbb{N}$ be a prime number, and let $a_1, a_2, \dots, a_r \in \mathbb{Z}$. If $p \mid \prod_{j=1}^r a_j$, then $p \mid a_i$ for at least one index $i \in \{1, \dots, r\}$.

For $r = 1$, the claim $p \mid a_1 \implies p \mid a_1$ holds trivially. Proceed by induction on the number of factors $r \ge 2$.

### Base Step
Assume that $p \mid (a_1 a_2)$. If $p \mid a_1$, the claim holds. Suppose instead that $p \nmid a_1$. Because $p$ is prime, its only positive divisors are $1$ and $p$. Because $p \nmid a_1$, it follows that $\gcd(p, a_1) = 1$. Applying Lemma 1 with $m = p$, $a = a_1$, and $b = a_2$ establishes that $p \mid a_2$.

### Inductive Step
Assume as the inductive hypothesis that the claim holds for any product of $k$ factors ($k \ge 2$). Consider a product of $k + 1$ factors such that $p \mid (a_1 a_2 \cdots a_k a_{k+1})$. Regrouping the product:
$$
p \mid \left( \left(\prod_{j=1}^k a_j\right) \cdot a_{k+1} \right) \tag{4}
$$
Applying the base step ($r = 2$) to (4) demonstrates that either $p \mid a_{k+1}$ or $p \mid \prod_{j=1}^k a_j$. If $p \mid a_{k+1}$, the condition is satisfied. If $p \mid \prod_{j=1}^k a_j$, the inductive hypothesis ensures that $p \mid a_i$ for some $i \in \{1, \dots, k\}$. 

By induction, Lemma 2 holds for all $r \ge 1$.

---
# Theorem 1

### Existence of Prime Factorization
Let $E \subseteq \mathbb{N}$ be the set of natural numbers defined by:
$$
E := \{ n \in \mathbb{N} \mid n = 1 \lor (\forall m \in \mathbb{N}, \, 2 \le m \le n \implies m \text{ is a product of primes}) \} \tag{5}
$$
By definition, $1 \in E$. Since $2$ is prime, $2$ is a product of a single prime factor, so $2 \in E$. 

Assume as the inductive hypothesis that $n \in E$ for some $n \ge 2$. Consider the integer $n + 1$:
* If $n + 1$ is prime, it is directly a product of a single prime factor.
* If $n + 1$ is composite, there exist integers $a, b \in \mathbb{N}$ such that $n + 1 = a \cdot b$ with $2 \le a, b \le (n + 1)/2 \le n$. Because $n \in E$, both $a$ and $b$ admit representations as products of primes: $a = \prod_{i=1}^s p_i$ and $b = \prod_{j=1}^t q_j$. Consequently:
$$
n + 1 = \left(\prod_{i=1}^s p_i\right)\left(\prod_{j=1}^t q_j\right) \tag{6}
$$
which is a product of primes.

In both cases, $n + 1$ is a product of primes, which implies that $(n + 1) \in E$. By induction, $E = \mathbb{N}$, establishing that every integer $n > 1$ admits a prime factorization.

### Uniqueness of Prime Factorization
By commutativity of multiplication, any prime factorization of $n > 1$ can be ordered non-decreasingly. It therefore suffices to prove by induction on $k \in \mathbb{N}$ that for any $l \in \mathbb{N}$ and non-decreasing primes $p_1 \le p_2 \le \dots \le p_k$ and $q_1 \le q_2 \le \dots \le q_l$:
$$
\prod_{i=1}^k p_i = \prod_{j=1}^l q_j \implies (k = l) \wedge (\forall i \in \{1, \dots, k\}, \, p_i = q_i) \tag{7}
$$
* **Base Step ($k = 1$):** Here $p_1 = \prod_{j=1}^l q_j$. If $l \ge 2$, then $q_1 \mid p_1$ with $1 < q_1 < \prod_{j=1}^l q_j = p_1$, contradicting that $p_1$ is prime. Hence $l = 1$ and $p_1 = q_1$.
* **Inductive Step:** Assume the claim holds for $k \ge 1$, and suppose $\prod_{i=1}^{k+1} p_i = \prod_{j=1}^l q_j$. Because $p_1 \mid \prod_{j=1}^l q_j$, Lemma 2 gives $p_1 \mid q_m$ for some $m \in \{1, \dots, l\}$; since $q_m$ is prime and $p_1 > 1$, $p_1 = q_m \ge q_1$. Symmetrically, $q_1 \mid \prod_{i=1}^{k+1} p_i$ gives $q_1 = p_r \ge p_1$ for some $r \in \{1, \dots, k+1\}$, so by antisymmetry:
$$
p_1 = q_1 \tag{8}
$$
If $l = 1$, cancelling $p_1 = q_1$ yields $\prod_{i=2}^{k+1} p_i = 1$, which is impossible since each $p_i \ge 2$ implies $\prod_{i=2}^{k+1} p_i \ge 2$. Thus $l \ge 2$, and dividing by $p_1 = q_1$ yields:
$$
\prod_{i=2}^{k+1} p_i = \prod_{j=2}^l q_j \tag{9}
$$
Applying the inductive hypothesis to the $k$-factor product on the left-hand side of (9) gives $k = l - 1$ (so $k + 1 = l$) and $p_i = q_i$ for all $i \in \{2, \dots, k+1\}$, completing the induction.

Therefore, the prime factorization is unique up to the permutation of the prime factors.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
