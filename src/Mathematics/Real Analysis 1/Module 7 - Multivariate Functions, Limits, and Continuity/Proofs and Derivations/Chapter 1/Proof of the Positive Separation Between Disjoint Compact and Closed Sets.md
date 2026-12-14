---
dg-publish: true
---
Let $K \subseteq \mathbb{R}^m$ be a non-empty compact set and let $F \subseteq \mathbb{R}^m$ be a non-empty closed set such that $K \cap F = \emptyset$.

Because $d(x_1, x_2) \ge 0$ for all $x_1 \in K$ and $x_2 \in F$, the infimum $d(K, F) = \inf_{x_1 \in K,\, x_2 \in F} d(x_1, x_2)$ satisfies $d(K, F) \ge 0$. Suppose for contradiction that $d(K, F) = 0$.

By the definition of the infimum, for each $k \in \mathbb{N}$ the positive number $1/k$ is not a lower bound of $\{d(x_1, x_2) \mid x_1 \in K,\; x_2 \in F\}$. Consequently, for each $k \in \mathbb{N}$ there exist points $x_k \in K$ and $y_k \in F$ such that:
$$
\begin{gather}
d(x_k, y_k) < \frac{1}{k}. \tag{1}
\end{gather}
$$
Because $K$ is compact in $\mathbb{R}^m$ and $\{x_k\}_{k=1}^\infty$ is a sequence in $K$, the [[Proof of the Bolzano-Weierstrass Theorem in R^m|Bolzano-Weierstrass theorem in $\mathbb{R}^m$]] guarantees the existence of a subsequence $\{x_{k_j}\}_{j=1}^\infty$ converging to some point $x_* \in K$.

By the [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|triangle inequality for the Euclidean metric]] and step 1, for every $j \in \mathbb{N}$:
$$
\begin{gather}
0 \le d(y_{k_j}, x_*) \le d(y_{k_j}, x_{k_j}) + d(x_{k_j}, x_*) < \frac{1}{k_j} + d(x_{k_j}, x_*). \tag{2}
\end{gather}
$$
Since $k_j \ge j \to \infty$ and $\lim_{j \to \infty} d(x_{k_j}, x_*) = 0$, the right-hand side of step 2 converges to $0$ as $j \to \infty$. By the squeeze theorem, $\lim_{j \to \infty} d(y_{k_j}, x_*) = 0$, so the sequence $\{y_{k_j}\}_{j=1}^\infty$ in $F$ converges to $x_*$.

Because every neighborhood of $x_*$ contains terms $y_{k_j} \in F$, either $x_* \in F$ or $x_*$ is a limit point of $F$. Since $F$ is closed in $\mathbb{R}^m$, the [[Proof of the Characterization of Closed Sets via Limit Points and Closure|characterization of closed sets via limit points]] implies that $x_* \in F$.

Therefore $x_* \in K \cap F$, contradicting the hypothesis $K \cap F = \emptyset$. Thus $d(K, F) > 0$.
$$\textbf{Q.E.D.}$$
