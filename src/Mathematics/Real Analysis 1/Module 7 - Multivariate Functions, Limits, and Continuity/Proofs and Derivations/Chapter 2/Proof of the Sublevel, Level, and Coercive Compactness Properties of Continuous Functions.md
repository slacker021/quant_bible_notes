---
dg-publish: true
---
Let $f : \mathbb{R}^m \to \mathbb{R}$ be a continuous function and let $c \in \mathbb{R}$.

---
# Proposition 1
Consider the strict sublevel set:
$$
\begin{gather}
\{x \in \mathbb{R}^m \mid f(x) < c\} = f^{-1}((-\infty, c)). \tag{1}
\end{gather}
$$
Because $(-\infty, c)$ is an open subset of $\mathbb{R}$ and $f$ is continuous on $\mathbb{R}^m$, [[Proof of the Topological Open-Preimage Characterization of Continuity|the topological open-preimage characterization of continuity]] implies that $f^{-1}((-\infty, c))$ is open in $\mathbb{R}^m$.

---
# Proposition 2
Consider the sublevel set $\{x \in \mathbb{R}^m \mid f(x) \le c\}$. Its complement in $\mathbb{R}^m$ is:
$$
\begin{gather}
\mathbb{R}^m \setminus \{x \in \mathbb{R}^m \mid f(x) \le c\} = \{x \in \mathbb{R}^m \mid f(x) > c\} = f^{-1}((c, +\infty)). \tag{2}
\end{gather}
$$
Since $(c, +\infty)$ is open in $\mathbb{R}$ and $f$ is continuous on $\mathbb{R}^m$, [[Proof of the Topological Open-Preimage Characterization of Continuity|the topological open-preimage characterization of continuity]] implies that $f^{-1}((c, +\infty))$ is open in $\mathbb{R}^m$. By step 2, $\{x \in \mathbb{R}^m \mid f(x) \le c\}$ is the complement of an open set in $\mathbb{R}^m$, and is therefore closed in $\mathbb{R}^m$.

Next, define $g : \mathbb{R}^m \to \mathbb{R}$ by $g(x) := -f(x)$. By Part 5 of [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings in $\mathbb{R}^m$]], $g$ is continuous on $\mathbb{R}^m$. The level set $\{x \in \mathbb{R}^m \mid f(x) = c\}$ satisfies:
$$
\begin{gather}
\{x \in \mathbb{R}^m \mid f(x) = c\} = \{x \in \mathbb{R}^m \mid f(x) \le c\} \cap \{x \in \mathbb{R}^m \mid g(x) \le -c\}. \tag{3}
\end{gather}
$$
By the preceding paragraph applied to both $f$ and $g$, each set on the right-hand side of step 3 is closed in $\mathbb{R}^m$. Because the intersection of two closed sets is closed, $\{x \in \mathbb{R}^m \mid f(x) = c\}$ is closed in $\mathbb{R}^m$.

---
# Proposition 3
Assume in addition that $\lim_{x \to \infty} f(x) = +\infty$. By the definition of the limit at infinity, for $M := c + 1$ there exists $r > 0$ such that for all $x \in \mathbb{R}^m$,
$$
\begin{gather}
d(0, x) > r \implies f(x) > c + 1 > c. \tag{4}
\end{gather}
$$
Taking the contrapositive of step 4 shows that every $x \in \mathbb{R}^m$ with $f(x) \le c$ satisfies $d(0, x) \le r$, that is:
$$
\begin{gather}
\{x \in \mathbb{R}^m \mid f(x) \le c\} \subseteq \overline{B}(0; r). \tag{5}
\end{gather}
$$
Step 5 establishes that $\{x \in \mathbb{R}^m \mid f(x) \le c\}$ is bounded in $\mathbb{R}^m$, and Part 2 establishes that it is closed in $\mathbb{R}^m$. By [[Proof of the Heine-Borel Characterization of Compact Sets in R^m|the Heine–Borel theorem]], $\{x \in \mathbb{R}^m \mid f(x) \le c\}$ is compact in $\mathbb{R}^m$.

Finally, because $\{x \in \mathbb{R}^m \mid f(x) = c\} \subseteq \{x \in \mathbb{R}^m \mid f(x) \le c\} \subseteq \overline{B}(0; r)$, the level set $\{x \in \mathbb{R}^m \mid f(x) = c\}$ is also bounded; since it is closed by Part 2, it is likewise compact in $\mathbb{R}^m$ by the Heine–Borel theorem.
$$\textbf{Q.E.D.}$$
