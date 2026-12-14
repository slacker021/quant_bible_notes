---
dg-publish: true
---
Let $f: X \to Y$ be a mapping, and let $A'$ and $B'$ be arbitrary subsets of $Y$.

---
# Lemma 1
Assume that $A' \subseteq B'$. If $f^{-1}(A') = \emptyset$ (which occurs in particular whenever $A' = \emptyset$), then the inclusion $f^{-1}(A') \subseteq f^{-1}(B')$ holds vacuously because the empty set is a subset of every set.

Otherwise, suppose $f^{-1}(A') \neq \emptyset$, and let $x \in f^{-1}(A')$ be an arbitrary element. Since $f: X \to Y$ is a mapping, $f(x) \in Y$ whenever $x \in X$; invoking the [[Chapter 4 - Functions and Cardinality|definition of the preimage]] yields:
$$
\begin{gather}
x \in f^{-1}(A') \implies x \in X \text{ and } f(x) \in A' \tag{1}
\end{gather}
$$
Because $A' \subseteq B'$ and $f(x) \in Y$ is well-defined by step 1, subset inclusion yields:
$$
\begin{gather}
f(x) \in A' \implies f(x) \in B' \tag{2}
\end{gather}
$$
By steps 1 and 2, the element $x$ lies in the domain $X$ and its image lies in $B' \subseteq Y$; applying the definition of the preimage once more produces:
$$
\begin{gather}
x \in X \text{ and } f(x) \in B' \implies x \in f^{-1}(B') \tag{3}
\end{gather}
$$
Chaining steps 1, 2, and 3 shows that every element of $f^{-1}(A')$ belongs to $f^{-1}(B')$, establishing the subset inclusion in the non-empty case as well. Together with the vacuous case $f^{-1}(A') = \emptyset$, the inclusion holds unconditionally under the assumption $A' \subseteq B'$:
$$
\begin{gather}
A' \subseteq B' \implies f^{-1}(A') \subseteq f^{-1}(B') \tag{4}
\end{gather}
$$

---
# Lemma 2
Since $A'$, $B'$, and $A' \cap B'$ are subsets of $Y$, the definition of the [[Chapter 4 - Functions and Cardinality|preimage]] ensures that both $f^{-1}(A' \cap B')$ and $f^{-1}(A') \cap f^{-1}(B')$ are subsets of $X$. Applying the definitions of the preimage and [[Chapter 2 - Naive Set Theory|set intersection]] yields, for every $x \in X$, the chain of logical equivalences:
$$
\begin{aligned}
x \in f^{-1}(A' \cap B') &\iff f(x) \in A' \cap B' \\
&\iff (f(x) \in A') \land (f(x) \in B') \\
&\iff (x \in f^{-1}(A')) \land (x \in f^{-1}(B')) \\
&\iff x \in f^{-1}(A') \cap f^{-1}(B')
\end{aligned} \tag{5}
$$
Each transition in step 5 is reversible and holds unconditionally, including when $X = \emptyset$ (vacuously) or when $A' \cap B'$ or $f^{-1}(A') \cap f^{-1}(B')$ is empty (where both membership statements evaluate to false). Since neither set contains elements outside $X$, the [[Chapter 2 - Naive Set Theory|Principle of Extensionality]] confirms that:
$$
\begin{gather}
f^{-1}(A' \cap B') = f^{-1}(A') \cap f^{-1}(B') \tag{6}
\end{gather}
$$

---
# Lemma 3
Since $A', B' \subseteq Y$, it follows that $A' \cup B' \subseteq Y$. By the [[Chapter 4 - Functions and Cardinality|definition of the preimage]], all three preimages $f^{-1}(A' \cup B')$, $f^{-1}(A')$, and $f^{-1}(B')$ are subsets of the domain $X$; consequently, the union $f^{-1}(A') \cup f^{-1}(B')$ is also a subset of $X$.

For an arbitrary element $x \in X$, applying the definition of the preimage together with the [[Chapter 2 - Naive Set Theory|definition of set union]] yields the following chain of reversible logical equivalences:
$$
\begin{aligned}
x \in f^{-1}(A' \cup B') &\iff f(x) \in A' \cup B' \\[2mm]
&\iff (f(x) \in A') \lor (f(x) \in B') \\[2mm]
&\iff (x \in f^{-1}(A')) \lor (x \in f^{-1}(B')) \\[2mm]
&\iff x \in f^{-1}(A') \cup f^{-1}(B')
\end{aligned} \tag{7}
$$
Each transition in step 7 is reversible and holds unconditionally, including when $X = \emptyset$ (where universal quantification over $x \in X$ holds vacuously and both sets equal $\emptyset$) or when any of $A'$, $B'$, $A' \cup B'$, or their preimages is empty (where the corresponding membership assertions evaluate to false). Since neither $f^{-1}(A' \cup B')$ nor $f^{-1}(A') \cup f^{-1}(B')$ contains elements outside $X$, the membership equivalence holds for every object $x$, and the [[Chapter 2 - Naive Set Theory|Principle of Extensionality]] confirms that:
$$
\begin{gather}
f^{-1}(A' \cup B') = f^{-1}(A') \cup f^{-1}(B') \tag{8}
\end{gather}
$$
$$\textbf{Q.E.D.}$$