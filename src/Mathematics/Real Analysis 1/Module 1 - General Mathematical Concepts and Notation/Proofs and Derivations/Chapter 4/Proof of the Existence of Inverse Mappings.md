---
dg-publish: true
---
Let $X$ and $Y$ be sets, and let $f: X \to Y$ be a mapping. For mappings $u: A \to B$ and $v: B \to C$, write $(v \circ u)(a) := v(u(a))$ for pointwise composition, and let $\operatorname{id}_A: A \to A$ denote the identity mapping $\operatorname{id}_A(a) := a$.

**Sufficiency (Existence of a Two-Sided Inverse):** Assume that $f: X \to Y$ is [[Chapter 4 - Functions and Cardinality|bijective]], meaning that $f$ is both surjective and injective. Define the candidate [[Chapter 4 - Functions and Cardinality|inverse mapping]] $g \subseteq Y \times X$ as the binary relation:
$$
\begin{gather}
g := \{(y, x) \in Y \times X \mid (x, y) \in f\} \tag{1}
\end{gather}
$$
For each element $y \in Y$, the set of associated second coordinates in step 1 is the preimage set—where $f^{-1}$ is a function:
$$
\begin{gather}
f^{-1}(\{y\}) = \{x \in X \mid f(x) = y\} \tag{2}
\end{gather}
$$
Because $f$ is surjective, every $y \in Y$ admits at least one $x \in X$ such that $f(x) = y$, so the set in step 2 is non-empty for every $y \in Y$. Note that if $X = \emptyset$, surjectivity forces $Y = \emptyset$ as well, in which case step 1 yields the empty relation $g = \emptyset \subseteq \emptyset \times \emptyset$, constituting the empty mapping $\emptyset \to \emptyset$ vacuously.

To establish single-valuedness for every $y \in Y$, suppose $x_1, x_2 \in f^{-1}(\{y\})$, so that:
$$
\begin{gather}
f(x_1) = y \quad \wedge \quad f(x_2) = y \tag{3}
\end{gather}
$$
From step 3, it follows that $f(x_1) = f(x_2)$. Injectivity of $f$ then forces $x_1 = x_2$. Consequently, each $y \in Y$ is paired in step 1 with a unique element $x \in X$, confirming that $g: Y \to X$ is a well-defined single-valued mapping satisfying:
$$
\begin{gather}
g(y) = x \iff f(x) = y \tag{4}
\end{gather}
$$
For an arbitrary element $x \in X$, setting $y = f(x) \in Y$ in step 4 yields $g(y) = x$, and therefore:
$$
\begin{gather}
(g \circ f)(x) = g(f(x)) = x = \operatorname{id}_X(x) \tag{5}
\end{gather}
$$
Because step 5 holds for every $x \in X$ (vacuously when $X = \emptyset$), the left-inverse identity $g \circ f = \operatorname{id}_X$ holds.

Similarly, for an arbitrary element $y \in Y$, setting $x = g(y) \in X$ in step 4 gives $f(x) = y$, so that:
$$
\begin{gather}
(f \circ g)(y) = f(g(y)) = y = \operatorname{id}_Y(y) \tag{6}
\end{gather}
$$
Because step 6 holds for every $y \in Y$ (vacuously when $Y = \emptyset$), the right-inverse identity $f \circ g = \operatorname{id}_Y$ holds. Hence, $g: Y \to X$ is a two-sided inverse mapping of $f$.

**Uniqueness of the Inverse:** Suppose there exist two mappings $g_1: Y \to X$ and $g_2: Y \to X$ satisfying both two-sided inverse relations:
$$
\begin{gather}
g_1 \circ f = \operatorname{id}_X \quad \wedge \quad f \circ g_1 = \operatorname{id}_Y \tag{7} \\[2mm]
g_2 \circ f = \operatorname{id}_X \quad \wedge \quad f \circ g_2 = \operatorname{id}_Y \tag{8}
\end{gather}
$$
For any $y \in Y$ (holding vacuously when $Y = \emptyset$), set $x = g_2(y) \in X$. By step 8, $f(x) = (f \circ g_2)(y) = \operatorname{id}_Y(y) = y$. Substituting $y = f(x)$ and applying step 7 gives:
$$
\begin{gather}
g_1(y) = g_1(f(x)) = (g_1 \circ f)(x) = \operatorname{id}_X(x) = x = g_2(y) \tag{9}
\end{gather}
$$
Because step 9 holds for every $y \in Y$ and $g_1, g_2$ share domain $Y$ and codomain $X$, it follows that $g_1 = g_2$. Thus, the two-sided inverse mapping of $f$ is unique and is canonically denoted as $f^{-1}: Y \to X$.

**Necessity of Bijectivity:** Conversely, assume there exists a mapping $g: Y \to X$ satisfying $g \circ f = \operatorname{id}_X$ and $f \circ g = \operatorname{id}_Y$.

To establish injectivity, let $x_1, x_2 \in X$ satisfy:
$$
\begin{gather}
f(x_1) = f(x_2) \tag{10}
\end{gather}
$$
Applying $g$ to both sides of step 10 and invoking $g \circ f = \operatorname{id}_X$ produces:
$$
\begin{gather}
x_1 = \operatorname{id}_X(x_1) = (g \circ f)(x_1) = g(f(x_1)) = g(f(x_2)) = (g \circ f)(x_2) = \operatorname{id}_X(x_2) = x_2 \tag{11}
\end{gather}
$$
Step 11 holds for all $x_1, x_2 \in X$ (vacuously when $X = \emptyset$), establishing that $f$ is injective.

To establish surjectivity, let $y \in Y$ be arbitrary (noting that the existence of $g: Y \to X$ precludes $X = \emptyset$ whenever $Y \neq \emptyset$, while $Y = \emptyset$ renders surjectivity vacuous). Setting $x = g(y) \in X$ and applying $f \circ g = \operatorname{id}_Y$ yields:
$$
\begin{gather}
f(x) = f(g(y)) = (f \circ g)(y) = \operatorname{id}_Y(y) = y \tag{12}
\end{gather}
$$
By step 12, every $y \in Y$ possesses an antecedent $x \in X$ under $f$, confirming that $f$ is surjective. Because $f$ is both injective and surjective, $f$ is bijective.

Therefore, $f: X \to Y$ is bijective if and only if there exists a unique two-sided inverse mapping $f^{-1}: Y \to X$ satisfying $f^{-1} \circ f = \operatorname{id}_X$ and $f \circ f^{-1} = \operatorname{id}_Y$.

$$\textbf{Q.E.D.}$$