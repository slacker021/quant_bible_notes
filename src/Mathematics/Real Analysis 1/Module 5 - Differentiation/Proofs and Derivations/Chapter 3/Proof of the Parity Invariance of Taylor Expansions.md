---
dg-publish: true
---
Let $r > 0$, let the domain $I := (-r, r)$ be a symmetric open interval centered at the origin, and let $f: (-r, r) \to \mathbb{R}$ be a function possessing derivatives up to order $n \ge 1$ at $x_0 = 0$.

---
# Proposition 1
Assume that $f$ is an even function on $(-r, r)$, satisfying the symmetry identity:
$$
\begin{gather}
f(-x) = f(x), \quad \forall x \in (-r, r) \tag{1}
\end{gather}
$$

By [[Proof of the Local Taylor Formula with Peano Remainder|The Local Taylor Formula with Peano Remainder]], the Taylor polynomial $P_n(0; x) := \sum_{m=0}^n \frac{f^{(m)}(0)}{m!} x^m$ satisfies $f(x) - P_n(0; x) = o(x^n)$ as $x \to 0$. Substituting $-x$ for $x$ and using the even symmetry $f(-x) = f(x)$ yields $f(x) - P_n(0; -x) = o((-x)^n) = o(x^n)$ as $x \to 0$. By [[Proof of the Uniqueness of Asymptotic Polynomials|Uniqueness of Asymptotic Polynomials]], $P_n(0; -x) = P_n(0; x)$ identically:
$$
\begin{gather}
\sum_{m=0}^n (-1)^m \frac{f^{(m)}(0)}{m!} x^m = \sum_{m=0}^n \frac{f^{(m)}(0)}{m!} x^m \tag{2}
\end{gather}
$$
Equating coefficients of $x^{2k+1}$ for any odd integer $0 \le 2k + 1 \le n$ gives $-\frac{f^{(2k+1)}(0)}{(2k+1)!} = \frac{f^{(2k+1)}(0)}{(2k+1)!}$, and hence:
$$
\begin{gather}
2 f^{(2k+1)}(0) = 0 \implies f^{(2k+1)}(0) = 0 \tag{5}
\end{gather}
$$

By [[Proof of the Local Taylor Formula with Peano Remainder|The Local Taylor Formula]], the Taylor polynomial of degree $n$ centered at $x_0 = 0$ is:
$$
\begin{gather}
P_n(0; x) = \sum_{m=0}^n \frac{f^{(m)}(0)}{m!} x^m \tag{6}
\end{gather}
$$
Splitting the sum in step 6 into even and odd indices:
$$
\begin{gather}
P_n(0; x) = \sum_{0 \le 2k \le n} \frac{f^{(2k)}(0)}{(2k)!} x^{2k} + \sum_{0 \le 2k+1 \le n} \frac{f^{(2k+1)}(0)}{(2k+1)!} x^{2k+1} \tag{7}
\end{gather}
$$
By step 5, every odd-order derivative coefficient in the second summation of step 7 vanishes:
$$
\begin{gather}
\frac{f^{(2k+1)}(0)}{(2k+1)!} = 0, \quad \forall 2k + 1 \le n \tag{8}
\end{gather}
$$
Consequently, step 7 simplifies to:
$$
\begin{gather}
P_n(0; x) = \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{f^{(2k)}(0)}{(2k)!} x^{2k} \tag{9}
\end{gather}
$$
which contains exclusively even powers of $x$.

---
# Proposition 2
Assume that $f$ is an odd function on $(-r, r)$, satisfying the anti-symmetry identity:
$$
\begin{gather}
f(-x) = -f(x), \quad \forall x \in (-r, r) \tag{10}
\end{gather}
$$

By [[Proof of the Local Taylor Formula with Peano Remainder|The Local Taylor Formula with Peano Remainder]], $f(x) - P_n(0; x) = o(x^n)$ as $x \to 0$. Substituting $-x$ and using the odd symmetry $f(-x) = -f(x)$ gives $f(x) - \big(-P_n(0; -x)\big) = o(x^n)$ as $x \to 0$. By [[Proof of the Uniqueness of Asymptotic Polynomials|Uniqueness of Asymptotic Polynomials]], $-P_n(0; -x) = P_n(0; x)$ identically:
$$
\begin{gather}
\sum_{m=0}^n (-1)^{m+1} \frac{f^{(m)}(0)}{m!} x^m = \sum_{m=0}^n \frac{f^{(m)}(0)}{m!} x^m \tag{11}
\end{gather}
$$
Equating coefficients of $x^{2k}$ for any even integer $0 \le 2k \le n$ gives $-\frac{f^{(2k)}(0)}{(2k)!} = \frac{f^{(2k)}(0)}{(2k)!}$, and hence:
$$
\begin{gather}
2 f^{(2k)}(0) = 0 \implies f^{(2k)}(0) = 0 \tag{14}
\end{gather}
$$

Evaluating the Taylor polynomial of degree $n$ centered at $x_0 = 0$:
$$
\begin{gather}
P_n(0; x) = \sum_{0 \le 2k \le n} \frac{f^{(2k)}(0)}{(2k)!} x^{2k} + \sum_{0 \le 2k+1 \le n} \frac{f^{(2k+1)}(0)}{(2k+1)!} x^{2k+1} \tag{15}
\end{gather}
$$
By step 14, every even-order derivative coefficient in the first summation of step 15 vanishes:
$$
\begin{gather}
\frac{f^{(2k)}(0)}{(2k)!} = 0, \quad \forall 2k \le n \tag{16}
\end{gather}
$$
Consequently, step 15 simplifies to:
$$
\begin{gather}
P_n(0; x) = \sum_{k=0}^{\lfloor (n-1)/2 \rfloor} \frac{f^{(2k+1)}(0)}{(2k+1)!} x^{2k+1} \tag{17}
\end{gather}
$$
which contains exclusively odd powers of $x$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$