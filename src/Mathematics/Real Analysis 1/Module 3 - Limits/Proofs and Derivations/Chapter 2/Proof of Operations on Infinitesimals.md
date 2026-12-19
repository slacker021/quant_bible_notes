---
dg-publish: true
---
Let $\mathcal{B}$ be a base in $X$, and let $\alpha, \beta: X \to \mathbb{R}$ be infinitesimal functions over $\mathcal{B}$, meaning:
$$
\begin{gather}
\lim_{\mathcal{B}} \alpha(x) = 0 \quad \text{and} \quad \lim_{\mathcal{B}} \beta(x) = 0 \tag{1}
\end{gather}
$$
---
# Proposition 1
Let $\varepsilon > 0$ be given. By step 1, there exists $B_1 \in \mathcal{B}$ such that $|\alpha(x)| < \frac{\varepsilon}{2}$ for all $x \in B_1$, and there exists $B_2 \in \mathcal{B}$ such that $|\beta(x)| < \frac{\varepsilon}{2}$ for all $x \in B_2$.

By filter directedness, there exists $B \in \mathcal{B}$ such that $B \subseteq B_1 \cap B_2$. For all $x \in B$, applying the Triangle Inequality yields:
$$
\begin{gather}
|(\alpha + \beta)(x)| = |\alpha(x) + \beta(x)| \le |\alpha(x)| + |\beta(x)| < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon \tag{2}
\end{gather}
$$
Thus, $\lim_{\mathcal{B}} (\alpha + \beta)(x) = 0$, proving that the sum of two infinitesimals is an infinitesimal over $\mathcal{B}$.

The extension to any finite number $n \in \mathbb{N}$ of infinitesimal functions $\alpha_1, \dots, \alpha_n: X \to \mathbb{R}$ over $\mathcal{B}$ follows by mathematical induction on $n$:
- **Base case ($n = 1$):** The sum reduces to $\alpha_1$, which is infinitesimal over $\mathcal{B}$ by hypothesis.
- **Inductive step:** Assume that for some $n \in \mathbb{N}$, the sum $S_n := \sum_{k=1}^{n} \alpha_k$ of any $n$ infinitesimal functions over $\mathcal{B}$ is infinitesimal over $\mathcal{B}$. Given $n + 1$ infinitesimal functions $\alpha_1, \dots, \alpha_{n+1}: X \to \mathbb{R}$ over $\mathcal{B}$, the sum decomposes as $\sum_{k=1}^{n+1} \alpha_k = S_n + \alpha_{n+1}$. Because $S_n$ is infinitesimal by the inductive hypothesis and $\alpha_{n+1}$ is infinitesimal by assumption, the binary case established in step 2 implies that $S_n + \alpha_{n+1}$ is infinitesimal over $\mathcal{B}$.

By mathematical induction, the sum $\sum_{k=1}^{n} \alpha_k$ of any finite number $n \in \mathbb{N}$ of infinitesimals over $\mathcal{B}$ is an infinitesimal over $\mathcal{B}$.

---
# Proposition 2
Let $\varepsilon > 0$ be given. Setting $\varepsilon_0 := \min(1, \varepsilon) > 0$, there exists $B_1 \in \mathcal{B}$ such that $|\alpha(x)| < \sqrt{\varepsilon_0}$ for all $x \in B_1$, and there exists $B_2 \in \mathcal{B}$ such that $|\beta(x)| < \sqrt{\varepsilon_0}$ for all $x \in B_2$.

Choose $B \in \mathcal{B}$ with $B \subseteq B_1 \cap B_2$. For all $x \in B$:
$$
\begin{gather}
|(\alpha \cdot \beta)(x)| = |\alpha(x)| \cdot |\beta(x)| < \sqrt{\varepsilon_0} \cdot \sqrt{\varepsilon_0} = \varepsilon_0 \le \varepsilon \tag{3}
\end{gather}
$$
Thus, $\lim_{\mathcal{B}} (\alpha \cdot \beta)(x) = 0$, proving that the product of two infinitesimals is an infinitesimal.

---
# Proposition 3
Let $\phi: X \to \mathbb{R}$ be an ultimately bounded function over $\mathcal{B}$. By definition, there exist a constant $M > 0$ and an element $B_1 \in \mathcal{B}$ such that:
$$
\begin{gather}
|\phi(x)| \le M \quad \forall x \in B_1 \tag{4}
\end{gather}
$$
Let $\varepsilon > 0$ be given. Because $\lim_{\mathcal{B}} \alpha(x) = 0$, there exists $B_2 \in \mathcal{B}$ such that:
$$
\begin{gather}
|\alpha(x)| < \frac{\varepsilon}{M} \quad \forall x \in B_2 \tag{5}
\end{gather}
$$
Choose $B \in \mathcal{B}$ such that $B \subseteq B_1 \cap B_2$. For all $x \in B$, since $|\alpha(x)| \ge 0$ and $M > 0$, combining step 4 and step 5 yields:
$$
\begin{gather}
|(\alpha \cdot \phi)(x)| = |\alpha(x)| \cdot |\phi(x)| \le |\alpha(x)| \cdot M < \frac{\varepsilon}{M} \cdot M = \varepsilon \tag{6}
\end{gather}
$$
Thus, $\lim_{\mathcal{B}} (\alpha \cdot \phi)(x) = 0$, proving that the product of an infinitesimal and an ultimately bounded function is an infinitesimal.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$