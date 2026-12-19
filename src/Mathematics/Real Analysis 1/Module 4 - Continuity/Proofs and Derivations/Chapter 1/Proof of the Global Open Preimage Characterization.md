---
dg-publish: true
---
Let $E \subseteq \mathbb{R}$ and let $f: E \to \mathbb{R}$.

---
# Necessity
Assume that the function $f$ is continuous at every point of the domain $E$.

Let $G \subseteq \mathbb{R}$ be an arbitrary open subset of the codomain. Consider the complete preimage:
$$
\begin{gather}
f^{-1}(G) := \{x \in E \mid f(x) \in G\} \tag{1}
\end{gather}
$$

If $f^{-1}(G) = \emptyset$, then setting $\Omega := \emptyset$ demonstrates that $f^{-1}(G) = \emptyset \cap E$. Because the empty set is open in $\mathbb{R}$, $f^{-1}(G)$ is relatively open in $E$.

Now assume that $f^{-1}(G)$ is non-empty. Let $a \in f^{-1}(G)$ be an arbitrary element. By step 1, $f(a) \in G$. 

Because $G$ is open in $\mathbb{R}$ and $f(a) \in G$, there exists $\varepsilon_a > 0$ such that $(f(a) - \varepsilon_a, f(a) + \varepsilon_a) \subseteq G$. By the metric $\varepsilon$-$\delta$ definition of pointwise continuity at $a \in E$ (which holds for both accumulation points and isolated points of $E$), there exists $\delta_a > 0$ such that for all $x \in E$, $|x - a| < \delta_a$ implies $|f(x) - f(a)| < \varepsilon_a$. Setting the open neighborhood $U_a := (a - \delta_a, a + \delta_a)$ of $a$ in $\mathbb{R}$ yields:
$$
\begin{gather}
f(U_a \cap E) \subseteq G \tag{2}
\end{gather}
$$

Taking preimages on both sides of step 2 establishes that:
$$
\begin{gather}
U_a \cap E \subseteq f^{-1}(G) \tag{3}
\end{gather}
$$

Define the ambient set $\Omega \subseteq \mathbb{R}$ as the union of these neighborhoods over all points in the preimage:
$$
\begin{gather}
\Omega := \bigcup_{a \in f^{-1}(G)} U_a \tag{4}
\end{gather}
$$

Because each $U_a$ is an open subset of $\mathbb{R}$, and an arbitrary union of open sets is open, $\Omega$ is an open set in $\mathbb{R}$. 

Intersecting $\Omega$ with the domain $E$ yields:
$$
\begin{gather}
\Omega \cap E = \left(\bigcup_{a \in f^{-1}(G)} U_a\right) \cap E = \bigcup_{a \in f^{-1}(G)} \big(U_a \cap E\big) \tag{5}
\end{gather}
$$

For each $a \in f^{-1}(G)$, because $a \in U_a \cap E$, the inclusion $f^{-1}(G) \subseteq \Omega \cap E$ holds. Conversely, by step 3, each constituent subset satisfies $U_a \cap E \subseteq f^{-1}(G)$, which guarantees that $\bigcup_{a \in f^{-1}(G)} (U_a \cap E) \subseteq f^{-1}(G)$. Combining these inclusions demonstrates that:
$$
\begin{gather}
f^{-1}(G) = \Omega \cap E \tag{6}
\end{gather}
$$

Because $\Omega$ is open in $\mathbb{R}$, step 6 proves that $f^{-1}(G)$ is relatively open in $E$.

---
# Sufficiency
Conversely, assume that for every open set $G \subseteq \mathbb{R}$, the preimage $f^{-1}(G)$ is relatively open in $E$:
$$
\begin{gather}
\forall G \subseteq \mathbb{R} \text{ open}, \ \exists \Omega \subseteq \mathbb{R} \text{ open such that } f^{-1}(G) = \Omega \cap E \tag{7}
\end{gather}
$$

Let $a \in E$ be an arbitrary domain point, and let $\varepsilon > 0$ be an arbitrary positive tolerance. Consider the open interval $G := (f(a) - \varepsilon, f(a) + \varepsilon) \subseteq \mathbb{R}$.

Because $G$ is open in $\mathbb{R}$, applying step 7 guarantees the existence of an open set $\Omega \subseteq \mathbb{R}$ such that:
$$
\begin{gather}
f^{-1}(G) = \Omega \cap E \tag{8}
\end{gather}
$$

Because $f(a) \in G$, the point $a$ belongs to $f^{-1}(G) = \Omega \cap E$, so $a \in \Omega$. Because $\Omega$ is open in $\mathbb{R}$, there exists $\delta > 0$ such that $(a - \delta, a + \delta) \subseteq \Omega$. For any $x \in E$ satisfying $|x - a| < \delta$, it follows that $x \in \Omega \cap E = f^{-1}(G)$, and hence:
$$
\begin{gather}
|f(x) - f(a)| < \varepsilon \tag{9}
\end{gather}
$$

Step 9 satisfies the metric $\varepsilon$-$\delta$ criterion for continuity at $a$ (valid whether $a$ is an accumulation point or an isolated point of $E$). Because $a \in E$ was arbitrary, $f$ is continuous on the entirety of $E$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$