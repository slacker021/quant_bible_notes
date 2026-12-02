---
dg-publish: true
---
Let $\{K_n\}_{n=1}^\infty$ be a sequence of non-empty compact subsets of $\mathbb{R}^m$ satisfying the nestedness condition $K_1 \supseteq K_2 \supseteq \dots \supseteq K_n \supseteq \dots$

# Part 1: Non-Emptiness of the Intersection
Suppose for contradiction that:
$$
\begin{gather}
\bigcap_{n=1}^\infty K_n = \emptyset. \tag{1}
\end{gather}
$$
For each $n \in \mathbb{N}$, define the complement $G_n := \mathbb{R}^m \setminus K_n$. By [[Proof of the Closedness of Compact Sets and Compactness of Closed Subsets]], each compact set $K_n$ is closed in $\mathbb{R}^m$, so each $G_n$ is open in $\mathbb{R}^m$. By De Morgan's law and step 1:
$$
\begin{gather}
\bigcup_{n=1}^\infty G_n = \bigcup_{n=1}^\infty (\mathbb{R}^m \setminus K_n) = \mathbb{R}^m \setminus \bigcap_{n=1}^\infty K_n = \mathbb{R}^m \setminus \emptyset = \mathbb{R}^m \supseteq K_1. \tag{2}
\end{gather}
$$
Hence $\{G_n\}_{n=1}^\infty$ is an open covering of $K_1$. Because $K_1$ is compact in $\mathbb{R}^m$, there exists a finite subcovering $G_{n_1}, G_{n_2}, \dots, G_{n_r}$ such that:
$$
\begin{gather}
K_1 \subseteq \bigcup_{j=1}^r G_{n_j}. \tag{3}
\end{gather}
$$
Set $N := \max(n_1, n_2, \dots, n_r)$. Because the sequence $\{K_n\}$ is nested, $K_N \subseteq K_{n_j}$ for every $j \in \{1, \dots, r\}$ and $K_N \subseteq K_1$. Taking complements gives $G_{n_j} = \mathbb{R}^m \setminus K_{n_j} \subseteq \mathbb{R}^m \setminus K_N = G_N$ for every $j \in \{1, \dots, r\}$, while $N \in \{n_1, \dots, n_r\}$ implies $G_N \subseteq \bigcup_{j=1}^r G_{n_j}$. Therefore $\bigcup_{j=1}^r G_{n_j} = G_N = \mathbb{R}^m \setminus K_N$. Combining this equality with step 3 yields:
$$
\begin{gather}
K_N \subseteq K_1 \subseteq \bigcup_{j=1}^r G_{n_j} = \mathbb{R}^m \setminus K_N. \tag{4}
\end{gather}
$$
Step 4 forces $K_N = \emptyset$, contradicting the hypothesis that every $K_n$ is non-empty. Thus $\bigcap_{n=1}^\infty K_n \neq \emptyset$.

---
# Part 2: Uniqueness When $\lim_{n \to \infty} d(K_n) = 0$
Suppose in addition that $\lim_{n \to \infty} d(K_n) = 0$. By Part 1, $\bigcap_{n=1}^\infty K_n$ contains at least one point. Let $x, y \in \bigcap_{n=1}^\infty K_n$ be arbitrary. For every $n \in \mathbb{N}$, both $x$ and $y$ belong to $K_n$, so by non-negativity of the Euclidean metric and the definition of the diameter $d(K_n)$:
$$
\begin{gather}
0 \le d(x, y) \le d(K_n). \tag{5}
\end{gather}
$$
Passing to the limit as $n \to \infty$ in step 5 and applying the squeeze theorem together with $\lim_{n \to \infty} d(K_n) = 0$ yields $d(x, y) = 0$. By the identity of indiscernibles for the Euclidean metric ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]), $x = y$. Hence $\bigcap_{n=1}^\infty K_n$ contains at most one point, and therefore consists of a single point.
$$\textbf{Q.E.D.}$$
