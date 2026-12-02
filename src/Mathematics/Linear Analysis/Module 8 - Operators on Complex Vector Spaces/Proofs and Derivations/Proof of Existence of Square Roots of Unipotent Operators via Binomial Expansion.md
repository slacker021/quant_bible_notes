---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a nilpotent operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), meaning there exists an integer $m \ge 1$ such that $N^m = 0_{\mathcal{L}(V)}$. Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $N^2 = 0_{\mathcal{L}(V)}$ and $S := I_V + \frac{1}{2}N$ satisfies $S^2 = I_V + N + \frac{1}{4}N^2 = I_V + N$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ with $I_V = 0_{\mathcal{L}(V)}$. Setting $S := I_V \in \mathcal{L}(V)$ gives $S^2 = I_V = I_V + N$.

---
### Polynomial Construction and Verification ($n \ge 1$)
Assume henceforth that $n \ge 1$. By [[Proof of Dimension Bound on Nilpotency Index]], $N^n = 0_{\mathcal{L}(V)}$, and consequently $N^r = N^{r-n} N^n = 0_{\mathcal{L}(V)}$ for every integer $r \ge n$. Define $N^0 := I_V$, and define the generalized binomial coefficients $c_r \in \mathbb{Q} \subseteq \mathbb{F}$ for $r \ge 0$ by
$$
\begin{gather}
c_0 := 1, \qquad c_r := \frac{\frac{1}{2}\left(\frac{1}{2} - 1\right)\cdots\left(\frac{1}{2} - r + 1\right)}{r!} \quad (r \ge 1). \tag{1}
\end{gather}
$$
Consider the polynomial $p \in \mathcal{P}(\mathbb{F})$ ([[Chapter 1 - Polynomials and Factorization]]) given by
$$
\begin{gather}
p(z) := \sum_{j=0}^{n-1} c_j z^j, \tag{2}
\end{gather}
$$
and set $S := p(N) = \sum_{j=0}^{n-1} c_j N^j \in \mathcal{L}(V)$.

To compute $p(z)^2$, expand the product as
$$
\begin{gather}
p(z)^2 = \sum_{r=0}^{2n-2} d_r z^r, \qquad d_r := \sum_{\substack{j + k = r \\ 0 \le j, k \le n-1}} c_j c_k. \tag{3}
\end{gather}
$$
For every integer $r$ with $0 \le r \le n - 1$, each pair of non-negative integers $(j, k)$ satisfying $j + k = r$ automatically satisfies $0 \le j \le r \le n - 1$ and $0 \le k \le r \le n - 1$; hence
$$
\begin{gather}
d_r = \sum_{j=0}^{r} c_j c_{r-j} \qquad (0 \le r \le n - 1). \tag{4}
\end{gather}
$$

To evaluate the sum in step 4, define for each integer $r \ge 0$ the auxiliary polynomial $Q_r \in \mathcal{P}(\mathbb{F})$ by
$$
\begin{gather}
Q_r(x) := \sum_{j=0}^{r} \binom{x}{j}\binom{x}{r-j} - \binom{2x}{r}, \tag{5}
\end{gather}
$$
where $\binom{x}{0} := 1$ and $\binom{x}{j} := \frac{x(x-1)\cdots(x-j+1)}{j!}$ for $j \ge 1$. For every integer $m \ge r$, $\binom{m}{j}$ is the ordinary binomial coefficient, and comparing the coefficient of $z^r$ in $(1 + z)^m (1 + z)^m = (1 + z)^{2m}$ gives the Vandermonde identity $\sum_{j=0}^r \binom{m}{j}\binom{m}{r-j} = \binom{2m}{r}$, so $Q_r(m) = 0_{\mathbb{F}}$. Because $\deg Q_r \le r$ and $Q_r$ vanishes at infinitely many scalars, [[Chapter 1 - Polynomials and Factorization]] forces $Q_r$ to be the zero polynomial. Evaluating $Q_r$ at $x = \frac{1}{2}$ yields
$$
\begin{gather}
\sum_{j=0}^{r} c_j c_{r-j} = \binom{1}{r} = \begin{cases} 1 & \text{if } r \in \{0, 1\}, \\ 0 & \text{if } r \ge 2. \end{cases} \tag{6}
\end{gather}
$$

Combining steps 3, 4, and 6 shows that $d_0 = 1$, $d_1 = 1$, and $d_r = 0$ for $2 \le r \le n - 1$. Therefore there exists a polynomial $q \in \mathcal{P}(\mathbb{F})$ such that
$$
\begin{gather}
p(z)^2 = 1 + z + z^n q(z). \tag{7}
\end{gather}
$$
Evaluating step 7 at $N$ via [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and using $N^n = 0_{\mathcal{L}(V)}$ yields
$$
\begin{gather}
S^2 = \big(p(N)\big)^2 = I_V + N + N^n q(N) = I_V + N + 0_{\mathcal{L}(V)} q(N) = I_V + N. \tag{8}
\end{gather}
$$
Thus $S \in \mathcal{L}(V)$ is a square root of $I_V + N$, and moreover $S$ is a polynomial in $N$.
$$\textbf{Q.E.D.}$$
