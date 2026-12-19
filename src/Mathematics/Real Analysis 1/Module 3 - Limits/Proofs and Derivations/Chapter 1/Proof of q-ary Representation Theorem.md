---
dg-publish: true
---
Let $q \in \mathbb{N}$ with $q \ge 2$ be an integer base. For any non-negative real number $x \ge 0$, a *canonical $q$-ary expansion* of $x$ is a representation of the form
$$
\begin{gather}
x = \lfloor x \rfloor + \sum_{n=1}^\infty \frac{d_n}{q^n}
\end{gather}
$$
where the integer part $\lfloor x \rfloor \in \mathbb{N} \cup \{0\}$ is expressed in finite base-$q$ positional form, each fractional digit satisfies $d_n \in \{0, 1, \dots, q - 1\}$, and the digit sequence contains no infinite tail of $q - 1$ digits (there exists no $N \in \mathbb{N} \cup \{0\}$ such that $d_n = q - 1$ for all $n > N$). For any negative real number $x < 0$, the canonical $q$-ary expansion is defined by signed-magnitude representation as the negation of the canonical $q$-ary expansion of $|x| = -x > 0$.

---
# Proposition 1
Let $x \in \mathbb{Q}$ be a rational number. If $x < 0$, then $|x| = -x > 0$ is also rational (since $x \in \mathbb{Q} \iff -x \in \mathbb{Q}$), and the canonical $q$-ary expansion of $x$ is the negation of that of $|x|$. Therefore, it suffices to assume $x \ge 0$, expressed as $x = \frac{a}{b}$ with $a \in \mathbb{N} \cup \{0\}$, $b \in \mathbb{N}$, and $\gcd(a, b) = 1$.

Decomposing $x = \lfloor x \rfloor + \{x\}$, where $\lfloor x \rfloor \in \mathbb{N} \cup \{0\}$ possesses a finite $q$-ary representation and $\{x\} = \frac{r_0}{b} \in [0, 1)$ with $r_0 \in \{0, 1, \dots, b - 1\}$, it suffices to analyze the fractional part. Replacing $x$ by $\{x\}$, assume without loss of generality that $0 \le x < 1$ and $x = \frac{r_0}{b}$.

By the [[Proof that Euclid's Algorithm Works|Division Algorithm]], dividing $q \cdot r_n$ by $b$ at each step $n \in \mathbb{N} \cup \{0\}$ uniquely defines the next digit $d_{n+1}$ and remainder $r_{n+1}$:
$$
\begin{gather}
q \cdot r_n = d_{n+1} b + r_{n+1}, \quad d_{n+1} = \left\lfloor \frac{q \cdot r_n}{b} \right\rfloor \in \{0, 1, \dots, q - 1\}, \quad r_{n+1} \in \{0, 1, \dots, b - 1\} \tag{1}
\end{gather}
$$
Induction establishes that for every $N \in \mathbb{N} \cup \{0\}$ (with the empty sum for $N = 0$ equal to $0$):
$$
\begin{gather}
x - \sum_{n=1}^N \frac{d_n}{q^n} = \frac{r_N}{b q^N} \tag{2}
\end{gather}
$$
For the base case $N = 0$, $x - 0 = \frac{r_0}{b} = \frac{r_0}{b q^0}$. Assuming step 2 holds for some $N \in \mathbb{N} \cup \{0\}$, dividing step 1 (at index $n = N$) by $b q^{N+1}$ gives $\frac{r_N}{b q^N} = \frac{d_{N+1}}{q^{N+1}} + \frac{r_{N+1}}{b q^{N+1}}$, and hence:
$$
\begin{gather}
x - \sum_{n=1}^{N+1} \frac{d_n}{q^n} = \frac{r_N}{b q^N} - \frac{d_{N+1}}{q^{N+1}} = \frac{r_{N+1}}{b q^{N+1}}
\end{gather}
$$
Because $0 \le r_N \le b - 1 < b$, step 2 implies:
$$
\begin{gather}
0 \le x - \sum_{n=1}^N \frac{d_n}{q^n} = \frac{r_N}{b q^N} < \left(\frac{1}{q}\right)^N
\end{gather}
$$
Because $q \ge 2$, $0 < \frac{1}{q} < 1$, so the [[Proof of Theorem About r and n|Convergence of Geometric Sequences]] gives $\lim_{N \to \infty} \left(\frac{1}{q}\right)^N = 0$. Applying the [[Proof of Inequalities Involving Limits|Squeeze Theorem]] and the [[Proof of Arithmetic Operations Involving Limits|Arithmetic Properties of Limits]] yields:
$$
\begin{gather}
x = \sum_{n=1}^\infty \frac{d_n}{q^n} \tag{3}
\end{gather}
$$
To verify that step 3 is canonical, suppose for contradiction that there exists $N \in \mathbb{N} \cup \{0\}$ such that $d_n = q - 1$ for all $n > N$. For every $M \in \mathbb{N}$, the telescoping sum satisfies $\sum_{m=1}^M \frac{q - 1}{q^m} = \sum_{m=1}^M \left(\frac{1}{q^{m-1}} - \frac{1}{q^m}\right) = 1 - \left(\frac{1}{q}\right)^M$. Combining steps 2 and 3 and taking $M \to \infty$ via the [[Proof of Theorem About r and n|Convergence of Geometric Sequences]] and the [[Proof of Arithmetic Operations Involving Limits|Arithmetic Properties of Limits]] gives:
$$
\begin{gather}
\frac{r_N}{b q^N} = x - \sum_{n=1}^N \frac{d_n}{q^n} = \lim_{M \to \infty} \sum_{n=N+1}^{N+M} \frac{q - 1}{q^n} = \frac{1}{q^N} \lim_{M \to \infty} \left(1 - \frac{1}{q^M}\right) = \frac{1}{q^N}
\end{gather}
$$
Multiplying by $q^N$ yields $\frac{r_N}{b} = 1$, contradicting $r_N \le b - 1$. Thus the expansion in step 3 is the canonical $q$-ary expansion of $x$.

Because each remainder $r_n$ belongs to the finite set $\{0, 1, \dots, b - 1\}$ of cardinality $b$, the [[Proof of the Pigeonhole Principle|Pigeonhole Principle]] guarantees that among the first $b + 1$ remainders $r_0, r_1, \dots, r_b$, at least two remainders must coincide. Let $j$ and $k$ be the minimal pair of indices such that $0 \le j < k \le b$ and $r_j = r_k$. Define the period length $p := k - j \ge 1$.

Because the digit $d_{n+1}$ and the next remainder $r_{n+1}$ in step 1 are determined entirely by $r_n$, the equality $r_j = r_k$ implies by induction that:
$$
\begin{gather}
r_{n+p} = r_n \quad (\forall n \ge j) \qquad \text{and} \qquad d_{n+p} = d_n \quad (\forall n > j) \tag{4}
\end{gather}
$$
Step 4 demonstrates that after a non-repeating pre-period of length $j$, the sequence of digits repeats periodically with period $p$. Therefore, the canonical $q$-ary expansion of $x$ is eventually periodic.

---
# Proposition 2
Conversely, suppose that the canonical $q$-ary expansion of a real number $x \in \mathbb{R}$ is eventually periodic. If $x < 0$, its canonical $q$-ary expansion is the negation of that of $|x| = -x > 0$, which therefore shares the same eventually periodic digit sequence; because $-x \in \mathbb{Q} \iff x \in \mathbb{Q}$, it suffices to assume $x \ge 0$.

Write $x = \lfloor x \rfloor + \sum_{n=1}^\infty \frac{d_n}{q^n}$, where after a fractional pre-period of length $k \ge 0$, a block of $p \ge 1$ digits repeats indefinitely ($d_{n+p} = d_n$ for all $n > k$). Define the integers (with the empty sum for $k = 0$ equal to $0$)
$$
\begin{gather}
A := q^k \lfloor x \rfloor + \sum_{n=1}^k d_n q^{k-n} \in \mathbb{N} \cup \{0\}, \qquad D := \sum_{j=1}^p d_{k+j} q^{p-j} \in \{0, 1, \dots, q^p - 1\}
\end{gather}
$$
so that $A$ encodes both the integer part $\lfloor x \rfloor$ and the $k$ fractional pre-period digits, and $D$ encodes the repeating block of length $p$.

Because the partial sums of the $q$-ary series converge to $x$, the subsequence of partial sums at indices $k + m p$ ($m \in \mathbb{N}$) also converges to $x$. Grouping each repeating block of $p$ consecutive terms yields:
$$
\begin{gather}
s_{k+mp} := \lfloor x \rfloor + \sum_{n=1}^{k+mp} \frac{d_n}{q^n} = \frac{A}{q^k} + \frac{1}{q^k} \sum_{i=1}^m \frac{D}{(q^p)^i} \tag{5}
\end{gather}
$$
For each $m \in \mathbb{N}$, factoring $D$ out of the finite sum in step 5 isolates a finite geometric sum:
$$
\begin{gather}
\sum_{i=1}^m \left(\frac{1}{q^p}\right)^i = \frac{1}{q^p} \cdot \frac{1 - (1/q^p)^m}{1 - 1/q^p} = \frac{1 - (1/q^p)^m}{q^p - 1} \tag{6}
\end{gather}
$$
Because $q \ge 2$ and $p \ge 1$, $0 < \frac{1}{q^p} < 1$, so the [[Proof of Theorem About r and n|Convergence of Geometric Sequences]] gives $\lim_{m \to \infty} \left(\frac{1}{q^p}\right)^m = 0$. Applying the [[Proof of Arithmetic Operations Involving Limits|Arithmetic Properties of Limits]] to steps 5 and 6 as $m \to \infty$ gives:
$$
\begin{gather}
x = \lim_{m \to \infty} s_{k+mp} = \frac{A}{q^k} + \frac{D}{q^k (q^p - 1)} = \frac{A(q^p - 1) + D}{q^k (q^p - 1)} \tag{7}
\end{gather}
$$
Because $A, D, q, p, k$ are integers with $q \ge 2$, $p \ge 1$, and $k \ge 0$, both the numerator $A(q^p - 1) + D$ and the denominator $q^k (q^p - 1)$ are integers, with $q^k (q^p - 1) \in \mathbb{N}$. Consequently, $x \in \mathbb{Q}$ is a rational number.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
