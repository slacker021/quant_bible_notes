---
dg-publish: true
---
Let $X, Y, Z,$ and $W$ be sets, and let $f: X \to Y$, $g: Y \to Z$, and $h: Z \to W$ be mappings.

**Domain and Codomain Agreement:** Because the codomain $Y$ of $f: X \to Y$ coincides with the domain of $g: Y \to Z$, the [[Chapter 4 - Functions and Cardinality|composition of functions]] yields a well-defined mapping $g \circ f: X \to Z$. Since the codomain $Z$ of $g \circ f$ coincides with the domain of $h: Z \to W$, composing $g \circ f$ with $h$ is well-defined and yields:
$$
\begin{gather}
h \circ (g \circ f) : X \to W \tag{1}
\end{gather}
$$
Analogously, because the codomain $Z$ of $g: Y \to Z$ coincides with the domain of $h: Z \to W$, the composite mapping $h \circ g: Y \to W$ is well-defined. Since the codomain $Y$ of $f: X \to Y$ coincides with the domain of $h \circ g$, composing $f$ with $h \circ g$ is well-defined and yields: 
$$
\begin{gather}
(h \circ g) \circ f : X \to W \tag{2}
\end{gather}
$$
By steps 1 and 2, both composite mappings $h \circ (g \circ f)$ and $(h \circ g) \circ f$ share the common domain $X$ and the common codomain $W$.

**Pointwise Evaluation:** If $X = \emptyset$, then both $h \circ (g \circ f)$ and $(h \circ g) \circ f$ have empty domain $\emptyset$ and codomain $W$, so pointwise agreement holds vacuously (indeed, both composite relations are subsets of $\emptyset \times W = \emptyset$ and hence equal to the unique empty mapping $\emptyset \to W$). Should any of $Y$, $Z$, or $W$ be empty, the existence of the total mappings $f$, $g$, and $h$ forces $X = \emptyset$, reducing to this same boundary case.

Suppose now that $X \neq \emptyset$, and let $x \in X$ be an arbitrary element of the domain. Because $f(x) \in Y$, $g(f(x)) \in Z$, and $h(g(f(x))) \in W$ are well-defined elements, applying the [[Chapter 4 - Functions and Cardinality|pointwise evaluation formula]] for composite mappings to $h \circ (g \circ f)$ at $x$ yields: 
$$
\begin{align}
(h \circ (g \circ f))(x) &= h\big((g \circ f)(x)\big) \nonumber \\[2mm]
&= h\big(g(f(x))\big) \tag{3}
\end{align}
$$
Applying the same operational formula to $(h \circ g) \circ f$ at $x$ yields: 
$$
\begin{align}
((h \circ g) \circ f)(x) &= (h \circ g)\big(f(x)\big) \nonumber \\[2mm]
&= h\big(g(f(x))\big) \tag{4}
\end{align}
$$
By transitivity of equality across steps 3 and 4, $(h \circ (g \circ f))(x) = ((h \circ g) \circ f)(x)$ for every $x \in X$. Since both composite functions also possess the identical domain $X$ and codomain $W$ established in steps 1 and 2, the principle of extensionality for functions confirms that: 
$$
\begin{gather}
h \circ (g \circ f) = (h \circ g) \circ f
\end{gather}
$$
$$\textbf{Q.E.D.}$$
