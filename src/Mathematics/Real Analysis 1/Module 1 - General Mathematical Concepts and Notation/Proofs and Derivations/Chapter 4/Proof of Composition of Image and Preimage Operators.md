---
dg-publish: true
---
Let $f: X \to Y$ be a mapping, let $A \subseteq X$, and let $B' \subseteq Y$.

---
# Proposition 1
If $A = \emptyset$ (in particular when $X = \emptyset$), the inclusion $\emptyset \subseteq f^{-1}(f(\emptyset))$ holds vacuously because the empty set is a subset of every set. Assume therefore that $A \neq \emptyset$, and let $x \in A$ be an arbitrary element. Because $A \subseteq X$, it follows that $x \in X$, so $f(x) \in Y$ is well-defined; by the definition of the [[Chapter 4 - Functions and Cardinality|direct image]], $f(A) = \{f(a) \mid a \in A\} \subseteq Y$, and hence:
$$
\begin{gather}
x \in X \quad \text{and} \quad f(x) \in f(A) \tag{1}
\end{gather}
$$
By the definition of the [[Chapter 4 - Functions and Cardinality|preimage]], for any subset $S \subseteq Y$:
$$
\begin{gather}
f^{-1}(S) := \{z \in X \mid f(z) \in S\} \tag{2}
\end{gather}
$$
Because $f(A) \subseteq Y$, instantiating $S = f(A)$ in step 2 is valid and yields:
$$
\begin{gather}
f^{-1}(f(A)) = \{z \in X \mid f(z) \in f(A)\} \tag{3}
\end{gather}
$$
By step 1, $x$ belongs to the domain $X$ and satisfies $f(x) \in f(A)$, so $x$ fulfills the membership criteria of step 3:
$$
\begin{gather}
x \in f^{-1}(f(A)) \tag{4}
\end{gather}
$$
Because $x \in A$ was arbitrary and the empty-set case holds vacuously, every element of $A$ lies in $f^{-1}(f(A))$, which establishes:
$$
\begin{gather}
A \subseteq f^{-1}(f(A)) \tag{5}
\end{gather}
$$

---
# Proposition 2
Consider first the boundary case in which $f(f^{-1}(B')) = \emptyset$ (which encompasses $X = \emptyset$, $B' = \emptyset$, and $f^{-1}(B') = \emptyset$). Because the empty set is a subset of every set, the inclusion $f(f^{-1}(B')) \subseteq B'$ holds vacuously.

Suppose now that $f(f^{-1}(B')) \neq \emptyset$, and let $y \in f(f^{-1}(B'))$ be an arbitrary element. By the [[Chapter 4 - Functions and Cardinality|definition of the direct image]], there exists at least one element $x \in f^{-1}(B') \subseteq X$ such that:
$$
\begin{gather}
f(x) = y \tag{6}
\end{gather}
$$
Because $x \in X$, the value $f(x) \in Y$ is well-defined, and by the [[Chapter 4 - Functions and Cardinality|definition of the preimage]], the membership $x \in f^{-1}(B')$ implies:
$$
\begin{gather}
f(x) \in B' \tag{7}
\end{gather}
$$
Substituting the equality of step 6 into step 7 yields:
$$
\begin{gather}
y \in B' \tag{8}
\end{gather}
$$
Because every element $y \in f(f^{-1}(B'))$ necessarily satisfies $y \in B'$, it follows that:
$$
\begin{gather}
f(f^{-1}(B')) \subseteq B' \tag{9}
\end{gather}
$$
$$\textbf{Q.E.D.}$$
