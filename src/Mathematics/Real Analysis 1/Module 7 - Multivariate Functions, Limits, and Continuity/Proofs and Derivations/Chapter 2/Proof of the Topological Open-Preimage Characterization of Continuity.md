---
dg-publish: true
---
Let $f : \mathbb{R}^m \to \mathbb{R}^n$ be a mapping.

# Part 1: Continuity Implies Open Preimages of Open Sets
Suppose $f$ is continuous at every point of $\mathbb{R}^m$, and let $V \subseteq \mathbb{R}^n$ be an open set. If $f^{-1}(V) = \emptyset$, then $f^{-1}(V)$ is open in $\mathbb{R}^m$.

Assume now that $f^{-1}(V) \neq \emptyset$, and let $a \in f^{-1}(V)$ be arbitrary. Then $f(a) \in V$. Because $V$ is open in $\mathbb{R}^n$, there exists $\varepsilon > 0$ such that:
$$
\begin{gather}
B(f(a); \varepsilon) \subseteq V. \tag{1}
\end{gather}
$$
Because $f$ is continuous at $a$, there exists $\delta > 0$ such that for every $x \in \mathbb{R}^m$,
$$
\begin{gather}
d(x, a) < \delta \implies d(f(x), f(a)) < \varepsilon, \tag{2}
\end{gather}
$$
which is equivalent to $f(B(a; \delta)) \subseteq B(f(a); \varepsilon)$. Combining this inclusion with step 1 yields:
$$
\begin{gather}
f(B(a; \delta)) \subseteq B(f(a); \varepsilon) \subseteq V, \tag{3}
\end{gather}
$$
and therefore $B(a; \delta) \subseteq f^{-1}(V)$. Since every $a \in f^{-1}(V)$ is an interior point of $f^{-1}(V)$, the preimage $f^{-1}(V)$ is open in $\mathbb{R}^m$.

---
# Part 2: Open Preimages of Open Sets Imply Continuity
Conversely, suppose that $f^{-1}(V)$ is open in $\mathbb{R}^m$ for every open set $V \subseteq \mathbb{R}^n$. Let $a \in \mathbb{R}^m$ and $\varepsilon > 0$ be arbitrary. Define:
$$
\begin{gather}
V := B(f(a); \varepsilon) = \{y \in \mathbb{R}^n \mid d(y, f(a)) < \varepsilon\}. \tag{4}
\end{gather}
$$
Because open balls in $\mathbb{R}^n$ are open sets, $V$ is open in $\mathbb{R}^n$. By hypothesis, $f^{-1}(V)$ is open in $\mathbb{R}^m$. Moreover, $f(a) \in V$ implies $a \in f^{-1}(V)$. Because $f^{-1}(V)$ is open and contains $a$, there exists $\delta > 0$ such that:
$$
\begin{gather}
B(a; \delta) \subseteq f^{-1}(V). \tag{5}
\end{gather}
$$
For any $x \in \mathbb{R}^m$ with $d(x, a) < \delta$, step 5 gives $x \in f^{-1}(V)$, so $f(x) \in V = B(f(a); \varepsilon)$ by step 4, that is:
$$
\begin{gather}
d(f(x), f(a)) < \varepsilon. \tag{6}
\end{gather}
$$
Since $a \in \mathbb{R}^m$ and $\varepsilon > 0$ were arbitrary, step 6 establishes that $f$ is continuous on $\mathbb{R}^m$.
$$\textbf{Q.E.D.}$$
