---
dg-publish: true
---
Let $\{x_k\}_{k=1}^\infty$ be a sequence in $\mathbb{R}^m$ with $x_k = (x_k^1, \dots, x_k^m)$ for each $k \in \mathbb{N}$, and let $K \subseteq \mathbb{R}^m$ be an arbitrary subset.

---
# Part 1
Suppose that $\{x_k\}_{k=1}^\infty$ is bounded in $\mathbb{R}^m$. Then there exists $R > 0$ such that $d(0, x_k) \le R$ for all $k \in \mathbb{N}$. By the [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|Coordinate Equivalence inequality]], for every coordinate index $i \in \{1, \dots, m\}$ and every $k \in \mathbb{N}$:
$$
\begin{gather}
|x_k^i| = |x_k^i - 0| \le d(x_k, 0) \le R. \tag{1}
\end{gather}
$$
Thus each coordinate sequence $\{x_k^i\}_{k=1}^\infty$ is bounded in $\mathbb{R}$. Nested subsequences are extracted inductively across $i = 1, \dots, m$:
- For $i = 1$, because $\{x_k^1\}_{k=1}^\infty$ is bounded in $\mathbb{R}$, the [[Proof of the Bolzano-Weierstrass Lemma|Bolzano-Weierstrass Lemma for Sequences]] yields a strictly increasing index sequence $\{k_j^{(1)}\}_{j=1}^\infty$ such that $\{x_{k_j^{(1)}}^1\}_{j=1}^\infty$ converges to some $a^1 \in \mathbb{R}$.
- Inductively, suppose for some $i \in \{1, \dots, m - 1\}$ that a strictly increasing index sequence $\{k_j^{(i)}\}_{j=1}^\infty$ has been constructed such that for every $s \in \{1, \dots, i\}$, the subsequence $\{x_{k_j^{(i)}}^s\}_{j=1}^\infty$ converges to a limit $a^s \in \mathbb{R}$. By step 1, the $(i+1)$-th coordinate subsequence $\{x_{k_j^{(i)}}^{i+1}\}_{j=1}^\infty$ is bounded in $\mathbb{R}$. Applying the [[Proof of the Bolzano-Weierstrass Lemma|Bolzano-Weierstrass Lemma for Sequences]] again produces a subsequence $\{k_j^{(i+1)}\}_{j=1}^\infty$ of $\{k_j^{(i)}\}_{j=1}^\infty$ such that $\{x_{k_j^{(i+1)}}^{i+1}\}_{j=1}^\infty$ converges to some $a^{i+1} \in \mathbb{R}$. Because every subsequence of a convergent real sequence converges to the same limit, $\{x_{k_j^{(i+1)}}^s\}_{j=1}^\infty$ remains convergent to $a^s$ for all $s \in \{1, \dots, i\}$.

After $m$ steps, set $k_j := k_j^{(m)}$ for each $j \in \mathbb{N}$ and define $a := (a^1, \dots, a^m) \in \mathbb{R}^m$. Then $\lim_{j \to \infty} |x_{k_j}^i - a^i| = 0$ for every $i \in \{1, \dots, m\}$. By the Coordinate Equivalence inequality:
$$
\begin{gather}
0 \le d(x_{k_j}, a) \le \sqrt{m} \max_{1 \le i \le m} |x_{k_j}^i - a^i|. \tag{2}
\end{gather}
$$
Since the right-hand side of step 2 tends to $0$ as $j \to \infty$, the squeeze theorem gives $\lim_{j \to \infty} d(x_{k_j}, a) = 0$. Hence $\{x_{k_j}\}_{j=1}^\infty$ converges to $a$ in $\mathbb{R}^m$.

---
# Part 2

### Forward Direction
Suppose that $K$ is compact in $\mathbb{R}^m$. By the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine-Borel Characterization of Compactness in $\mathbb{R}^m$]], $K$ is closed and bounded in $\mathbb{R}^m$. Let $\{x_k\}_{k=1}^\infty$ be any sequence in $K$. Because $K$ is bounded, $\{x_k\}$ is bounded in $\mathbb{R}^m$, so by Part 1 there exists a subsequence $\{x_{k_j}\}_{j=1}^\infty$ converging to some $a \in \mathbb{R}^m$. Every neighborhood of $a$ contains terms $x_{k_j} \in K$, so either $a \in K$ or $a$ is a limit point of $K$. Because $K$ is closed in $\mathbb{R}^m$, the [[Proof of the Characterization of Closed Sets via Limit Points and Closure|characterization of closed sets via limit points]] implies that $a \in K$.

### Backward Direction
Conversely, suppose that every sequence in $K$ contains a subsequence converging to a point in $K$.

First, $K$ is bounded in $\mathbb{R}^m$. Suppose for contradiction that $K$ is unbounded. Then for each $k \in \mathbb{N}$, $K$ is not contained in $B(0; k)$, so there exists a point $x_k \in K$ satisfying:
$$
\begin{gather}
d(0, x_k) \ge k. \tag{3}
\end{gather}
$$
Any subsequence $\{x_{k_j}\}_{j=1}^\infty$ satisfies $d(0, x_{k_j}) \ge k_j \ge j$, which diverges to $+\infty$ as $j \to \infty$. However, any convergent sequence $\{z_j\}_{j=1}^\infty$ with limit $z \in \mathbb{R}^m$ satisfies $d(0, z_j) \le d(0, z) + d(z, z_j)$ and is therefore bounded. Thus $\{x_k\}$ admits no convergent subsequence in $\mathbb{R}^m$, contradicting the hypothesis. Hence $K$ is bounded in $\mathbb{R}^m$.

Second, $K$ is closed in $\mathbb{R}^m$. Let $a \in \mathbb{R}^m$ be an arbitrary limit point of $K$. For each $k \in \mathbb{N}$, the punctured ball $B(a; 1/k) \setminus \{a\}$ intersects $K$, so there exists $x_k \in K$ with:
$$
\begin{gather}
0 < d(x_k, a) < \frac{1}{k}. \tag{4}
\end{gather}
$$
By step 4, $\lim_{k \to \infty} x_k = a$. By hypothesis, $\{x_k\}$ contains a subsequence $\{x_{k_j}\}_{j=1}^\infty$ converging to some point $b \in K$. By the triangle inequality,
$$
\begin{gather}
0 \le d(a, b) \le d(a, x_{k_j}) + d(x_{k_j}, b) < \frac{1}{k_j} + d(x_{k_j}, b) \xrightarrow[j \to \infty]{} 0, \tag{5}
\end{gather}
$$
so $d(a, b) = 0$, whence $a = b \in K$. Because $K$ contains all of its limit points, the [[Proof of the Characterization of Closed Sets via Limit Points and Closure|characterization of closed sets via limit points]] implies that $K$ is closed in $\mathbb{R}^m$.

Since $K$ is both closed and bounded in $\mathbb{R}^m$, the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine-Borel Characterization of Compactness in $\mathbb{R}^m$]] establishes that $K$ is compact in $\mathbb{R}^m$.
$$\textbf{Q.E.D.}$$
