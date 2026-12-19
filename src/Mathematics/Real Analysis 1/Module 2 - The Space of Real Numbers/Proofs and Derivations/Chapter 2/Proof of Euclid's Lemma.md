---
dg-publish: true
---
Let $a, b \in \mathbb{Z}$ and let $p \in \mathbb{N} \setminus \{1\}$ be a prime number. Assume that $p \mid (a \cdot b)$. To establish that $(p \mid a) \lor (p \mid b)$, evaluate two exhaustive cases based on the divisibility of $a$ by $p$:

---
# Case 1
If $p \mid a$, the disjunction $(p \mid a) \lor (p \mid b)$ holds immediately.

---
# Case 2
Because $p$ is a prime number ($p > 1$), its only positive divisors in $\mathbb{N}$ are $1$ and $p$. Because $\gcd(a, p) \mid p$ and $p \nmid a$, the greatest common divisor of $a$ and $p$ must be unity:
$$
\gcd(a, p) = 1 \tag{1}
$$
Define $S := \{ u a + v p \in \mathbb{N} \mid u, v \in \mathbb{Z} \}$. Because $p = 0 \cdot a + 1 \cdot p \in S$, $S$ is a non-empty subset of $\mathbb{N}$ and therefore has a minimal element $d := \min S = u a + v p$ for some $u, v \in \mathbb{Z}$. For $x \in \{a, p\}$, the set $R_x := \{ x - q d \mid q \in \mathbb{Z}, \, x - q d \ge 0 \}$ is non-empty (take $q = 0$ if $x \ge 0$, or $q = x$ if $x < 0$ so $x - x d = x(1 - d) \ge 0$). If $0 \in R_x$, then $d \mid x$; otherwise $R_x \subseteq \mathbb{N}$ has a minimal element $r = x - q d \in \mathbb{N}$ by the Well-Ordering Principle, satisfying $0 < r < d$ (since $r \ge d$ gives $0 \le r - d = x - (q + 1)d \in R_x$, contradicting $0 \notin R_x$ or minimality of $r$). Since $r = x - q(u a + v p)$ is a positive integer linear combination of $a$ and $p$, $r \in S$ with $r < d$, contradicting $d = \min S$. Hence $d \mid a$ and $d \mid p$, and by (1) $d = 1$:
$$
u a + v p = 1 \tag{2}
$$
Multiplying (2) across by the integer $b$ yields:
$$
u a b + v p b = b \tag{3}
$$
Because $p \mid (a \cdot b)$ by hypothesis, there exists an integer $k \in \mathbb{Z}$ such that $a b = k p$. Substituting this equality into (3):
$$
u (k p) + v p b = b \tag{4}
$$
Factoring the prime scalar $p$ from the left-hand side of (4):
$$
p (u k + v b) = b \tag{5}
$$
Because $u, k, v, b \in \mathbb{Z}$, the quantity $u k + v b$ is an integer. By the definition of divisibility, (5) proves that:
$$
p \mid b \tag{6}
$$
Thus, if $p$ does not divide $a$, it must divide $b$, confirming that $p \mid (a \cdot b) \implies (p \mid a) \lor (p \mid b)$.

---
# Coprime Specialization
Suppose $a$ and $b$ are relatively prime ($\gcd(a, b) = 1$) and $p \mid (a \cdot b)$. By the first part of this lemma, $p$ divides at least one factor. If $p$ divided both $a$ and $b$, then $p$ would be a common divisor of $a$ and $b$, which requires $p \le \gcd(a, b) = 1$, contradicting the definition of a prime ($p > 1$). Therefore, $p$ divides exactly one of the two factors.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
