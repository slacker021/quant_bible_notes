---
dg-publish: true
---
Let $X$ and $Y$ be non-empty sets equipped with filter bases $\mathcal{B}_X$ and $\mathcal{B}_Y$, respectively. Let $g : Y \to \mathbb{R}^n$ ($n \in \mathbb{N}$) satisfy $\lim_{\mathcal{B}_Y} g(y) = A \in \mathbb{R}^n$, and let $f : X \to Y$ satisfy the compatibility condition that for every $B_Y \in \mathcal{B}_Y$ there exists $B_X \in \mathcal{B}_X$ with $f(B_X) \subseteq B_Y$.

Let $\varepsilon > 0$ be arbitrary. Since $\lim_{\mathcal{B}_Y} g(y) = A$, there exists $B_Y \in \mathcal{B}_Y$ such that
$$d(g(y), A) < \varepsilon \quad \text{for all } y \in B_Y. \tag{1}$$
By the compatibility condition on $f$, there exists $B_X \in \mathcal{B}_X$ such that
$$f(B_X) \subseteq B_Y. \tag{2}$$
For every $x \in B_X$, step 2 gives $y := f(x) \in B_Y$, so substituting $y = f(x)$ into step 1 yields
$$d\bigl((g \circ f)(x), A\bigr) = d\bigl(g(f(x)), A\bigr) < \varepsilon \quad \text{for all } x \in B_X. \tag{3}$$
Because $\varepsilon > 0$ was arbitrary and $B_X \in \mathcal{B}_X$, step 3 establishes that $\lim_{\mathcal{B}_X} (g \circ f)(x) = A$.

$$\textbf{Q.E.D.}$$