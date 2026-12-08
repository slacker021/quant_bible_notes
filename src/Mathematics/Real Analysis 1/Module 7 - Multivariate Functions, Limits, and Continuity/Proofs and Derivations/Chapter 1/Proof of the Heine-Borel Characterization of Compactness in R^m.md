---
dg-publish: true
---
Let $K \subseteq \mathbb{R}^m$ be an arbitrary subset.

---
# Forward Direction
Suppose that $K$ is compact in $\mathbb{R}^m$. By the [[Proof of the Closedness of Compact Sets and Compactness of Closed Subsets|closedness of compact sets]], $K$ is closed in $\mathbb{R}^m$, and by the [[Proof of the Boundedness of Compact Subsets of R^m|boundedness of compact subsets of $\mathbb{R}^m$]], $K$ is bounded in $\mathbb{R}^m$. Hence $K$ is both closed and bounded in $\mathbb{R}^m$.

---
# Backward Direction
Conversely, suppose that $K$ is closed and bounded in $\mathbb{R}^m$. The argument proceeds by two exhaustive cases.
### Case 1
If $K = \emptyset$, then any open covering of $K$ admits the empty subcollection as a finite subcovering. Therefore $K$ is compact in $\mathbb{R}^m$.

### Case 2
Suppose that $K \neq \emptyset$. Because $K$ is bounded in $\mathbb{R}^m$, there exists a radius $R > 0$ such that $K \subseteq B(0; R)$:
$$
\begin{gather}
\forall x \in K, \qquad d(0, x) < R. \tag{1}
\end{gather}
$$
For any $x = (x^1, \dots, x^m) \in K$ and any coordinate index $i \in \{1, \dots, m\}$, the [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|Coordinate Equivalence inequality]] together with step 1 yields:
$$
\begin{gather}
|x^i| = |x^i - 0| \le d(x, 0) < R. \tag{2}
\end{gather}
$$
Consequently, $-R \le x^i \le R$ for every $i \in \{1, \dots, m\}$. Defining the closed $m$-dimensional interval:
$$
\begin{gather}
I := [-R, R]^m = \left\{ x = (x^1, \dots, x^m) \in \mathbb{R}^m \;\middle|\; -R \le x^i \le R, \quad i = 1, \dots, m \right\}, \tag{3}
\end{gather}
$$
step 2 shows that $K \subseteq I$. By the [[Proof of the Compactness of a Closed m-Dimensional Interval|compactness of closed $m$-dimensional intervals]], $I$ is compact in $\mathbb{R}^m$. Because $K \subseteq I$ and $K$ is closed in $\mathbb{R}^m$, [[Proof of the Closedness of Compact Sets and Compactness of Closed Subsets|closed subsets of compact sets are compact]], which implies that $K$ is compact in $\mathbb{R}^m$.
$$\textbf{Q.E.D.}$$
