---
dg-publish: true
---
Let $f: X \to Y$ be a mapping.

---
# Theorem 1
Assume that $f$ is [[Chapter 4 - Functions and Cardinality|injective]], and let $A \subseteq X$ be an arbitrary subset. By the [[Proof of Composition of Image and Preimage Operators|expansion property of image-preimage composition]], the inclusion $A \subseteq f^{-1}(f(A))$ holds for any mapping $f$, including the boundary cases $A = \emptyset$ and $X = \emptyset$.

To establish the reverse inclusion $f^{-1}(f(A)) \subseteq A$, observe first that if $f^{-1}(f(A)) = \emptyset$ (in particular when $A = \emptyset$ or $X = \emptyset$), then $f^{-1}(f(A)) \subseteq A$ holds vacuously. Suppose now that $f^{-1}(f(A)) \neq \emptyset$, and let $x \in f^{-1}(f(A))$ be an arbitrary element. By the definition of the [[Chapter 4 - Functions and Cardinality|preimage]]:
$$
\begin{gather}
x \in X \quad \text{and} \quad f(x) \in f(A) \tag{1}
\end{gather}
$$
By the definition of the [[Chapter 4 - Functions and Cardinality|direct image]], step 1 yields:
$$
\begin{gather}
\exists a \in A \text{ such that } f(x) = f(a) \tag{2}
\end{gather}
$$
Fix such an element $a \in A$ from step 2. Since $A \subseteq X$, both $x$ (by step 1) and $a$ lie in the domain $X$. Applying injectivity of $f$ to the equality in step 2 yields:
$$
\begin{gather}
x = a \tag{3}
\end{gather}
$$
Because $a \in A$, step 3 implies that $x \in A$, establishing $f^{-1}(f(A)) \subseteq A$. Combining both inclusions confirms that $f^{-1}(f(A)) = A$. Since $A \subseteq X$ was arbitrary, it follows that:
$$
\begin{gather}
\forall A \subseteq X \, \left(f^{-1}(f(A)) = A\right) \tag{4}
\end{gather}
$$

---
# Theorem 2
Assume that $f^{-1}(f(S)) = S$ holds for every subset $S \subseteq X$, and let $A, B \subseteq X$ be arbitrary subsets. By the [[Proof of Properties of the Direct Image|properties of the direct image]], the forward inclusion $f(A \cap B) \subseteq f(A) \cap f(B)$ holds for any mapping $f$.

To establish the reverse inclusion $f(A) \cap f(B) \subseteq f(A \cap B)$, note first that if $f(A) \cap f(B) = \emptyset$, the inclusion holds immediately because the empty set is a subset of every set. Suppose otherwise, and let $y \in f(A) \cap f(B)$ be an arbitrary element. By the definition of [[Chapter 2 - Naive Set Theory|set intersection]]:
$$
\begin{gather}
y \in f(A) \quad \wedge \quad y \in f(B) \tag{5}
\end{gather}
$$
Because $y \in f(A)$, the definition of the [[Chapter 4 - Functions and Cardinality|direct image]] guarantees the existence of an element $x \in A$ (and hence $x \in X$, since $A \subseteq X$) satisfying:
$$
\begin{gather}
x \in A \quad \wedge \quad f(x) = y \tag{6}
\end{gather}
$$
Combining step 5 and step 6 gives $f(x) = y \in f(B)$. Because $x \in X$, applying the definition of the [[Chapter 4 - Functions and Cardinality|preimage]] yields:
$$
\begin{gather}
f(x) \in f(B) \implies x \in f^{-1}(f(B)) \tag{7}
\end{gather}
$$
Since $B \subseteq X$, the hypothesis $f^{-1}(f(S)) = S$ applies to $S = B$ to give $f^{-1}(f(B)) = B$, which together with step 7 confirms that:
$$
\begin{gather}
x \in B \tag{8}
\end{gather}
$$
Combining step 6 and step 8 places $x$ in $A \cap B$. Taking the direct image of this membership relation yields:
$$
\begin{gather}
y = f(x) \in f(A \cap B) \tag{9}
\end{gather}
$$
Because $y \in f(A) \cap f(B)$ was arbitrary, the reverse inclusion $f(A) \cap f(B) \subseteq f(A \cap B)$ holds. Mutual inclusion with the forward inclusion establishes equality for these fixed subsets; since $A, B \subseteq X$ were arbitrary, it follows that:
$$
\begin{gather}
\forall A, B \subseteq X \, \left(f(A \cap B) = f(A) \cap f(B)\right) \tag{10}
\end{gather}
$$

---
# Theorem 3
Assume that $f(U \cap V) = f(U) \cap f(V)$ holds for all subsets $U, V \subseteq X$. Let $A, B \subseteq X$ be arbitrary subsets satisfying $A \cap B = \emptyset$. Applying this assumption to $A$ and $B$ yields:
$$
\begin{gather}
f(A) \cap f(B) = f(A \cap B) = f(\emptyset) \tag{11}
\end{gather}
$$
By the definition of the direct image, the empty set contains no elements and therefore satisfies $f(\emptyset) = \emptyset$. Substituting this identity into step 11 gives $f(A) \cap f(B) = \emptyset$. Discharging the assumption $A \cap B = \emptyset$ for arbitrary $A, B \subseteq X$ establishes:
$$
\begin{gather}
\forall A, B \subseteq X \, \left(A \cap B = \emptyset \implies f(A) \cap f(B) = \emptyset\right) \tag{12}
\end{gather}
$$

---
# Theorem 4
Assume that $U \cap V = \emptyset \implies f(U) \cap f(V) = \emptyset$ holds for all subsets $U, V \subseteq X$. Let $A, B \subseteq X$ be arbitrary subsets satisfying $B \subseteq A$.

To establish the forward inclusion $f(A \setminus B) \subseteq f(A) \setminus f(B)$, observe that $(A \setminus B) \cap B = \emptyset$ by the definition of [[Chapter 2 - Naive Set Theory|set difference]]. Because $A \setminus B \subseteq X$ and $B \subseteq X$, instantiating the assumed disjointness condition with $U = A \setminus B$ and $V = B$ yields:
$$
\begin{gather}
f(A \setminus B) \cap f(B) = \emptyset \tag{13}
\end{gather}
$$
Because $A \setminus B \subseteq A$, the [[Proof of Properties of the Direct Image|monotonicity property of direct images]] establishes that:
$$
\begin{gather}
f(A \setminus B) \subseteq f(A) \tag{14}
\end{gather}
$$
Since every element of $f(A \setminus B)$ belongs to $f(A)$ by step 14 and cannot belong to $f(B)$ by step 13, it follows that:
$$
\begin{gather}
f(A \setminus B) \subseteq f(A) \setminus f(B) \tag{15}
\end{gather}
$$

To establish the reverse inclusion, note first that if $f(A) \setminus f(B) = \emptyset$—which holds in particular when $X = \emptyset$, $A = \emptyset$, or $A \setminus B = \emptyset$ (since $B \subseteq A$ then forces $A = B$)—the inclusion holds vacuously. Otherwise, let $y \in f(A) \setminus f(B)$ be an arbitrary element, so that by the definition of set difference:
$$
\begin{gather}
y \in f(A) \quad \wedge \quad y \notin f(B) \tag{16}
\end{gather}
$$
By the definition of the [[Chapter 4 - Functions and Cardinality|direct image]], $y \in f(A)$ guarantees the existence of an element $x \in A$ such that $f(x) = y$. If $x \in B$, then $y = f(x) \in f(B)$, which contradicts step 16 (this remains impossible when $B = \emptyset$, as $f(\emptyset) = \emptyset$). Hence $x \notin B$, and combining this with $x \in A$ yields:
$$
\begin{gather}
x \in A \setminus B \tag{17}
\end{gather}
$$
By the definition of the direct image, step 17 implies $y = f(x) \in f(A \setminus B)$. Because $y \in f(A) \setminus f(B)$ was arbitrary, the reverse inclusion follows:
$$
\begin{gather}
f(A) \setminus f(B) \subseteq f(A \setminus B) \tag{18}
\end{gather}
$$
By mutual inclusion from step 15 and step 18, $f(A \setminus B) = f(A) \setminus f(B)$ holds whenever $B \subseteq A$. Because $A, B \subseteq X$ were arbitrary, generalizing over all subsets of $X$ yields:
$$
\begin{gather}
\forall A, B \subseteq X \, \left(B \subseteq A \implies f(A \setminus B) = f(A) \setminus f(B)\right) \tag{19}
\end{gather}
$$

---
# Theorem 5
Assume that $f(A \setminus B) = f(A) \setminus f(B)$ holds for all subsets $A, B \subseteq X$ satisfying $B \subseteq A$. If $X = \emptyset$ (or, more generally, if $X$ contains at most one element), no pair of distinct elements exists in $X$, so the injectivity condition holds vacuously and $f$ is injective.

Suppose now that $X$ contains at least two elements, and let $x_1, x_2 \in X$ be arbitrary elements satisfying $x_1 \neq x_2$. Define the subsets $A := \{x_1, x_2\}$ and $B := \{x_2\}$. Because $x_1, x_2 \in X$ and $x_2 \in \{x_1, x_2\}$, it follows that $B \subseteq A \subseteq X$. Since $x_1 \neq x_2$, removing $x_2$ from $A$ leaves only $x_1$, so the set difference evaluates to:
$$
\begin{gather}
A \setminus B = \{x_1\} \tag{20}
\end{gather}
$$
Because $B \subseteq A \subseteq X$, applying the assumed set-difference identity to $A$ and $B$ yields:
$$
\begin{gather}
f(\{x_1\}) = f(A \setminus B) = f(A) \setminus f(B) = f(\{x_1, x_2\}) \setminus f(\{x_2\}) \tag{21}
\end{gather}
$$
Evaluating the direct images in step 21 gives:
$$
\begin{gather}
\{f(x_1)\} = \{f(x_1), f(x_2)\} \setminus \{f(x_2)\} \tag{22}
\end{gather}
$$
Suppose for the sake of contradiction that $f(x_1) = f(x_2)$. Then the right-hand side of step 22 simplifies to $\{f(x_2)\} \setminus \{f(x_2)\} = \emptyset$, forcing $\{f(x_1)\} = \emptyset$. This is impossible because $f(x_1) \in \{f(x_1)\}$ renders $\{f(x_1)\}$ non-empty. Therefore:
$$
\begin{gather}
f(x_1) \neq f(x_2) \tag{23}
\end{gather}
$$
Since $x_1, x_2 \in X$ were arbitrary elements satisfying $x_1 \neq x_2$, it follows by contraposition that $f(x_1) = f(x_2) \implies x_1 = x_2$ for all $x_1, x_2 \in X$, establishing that $f$ is [[Chapter 4 - Functions and Cardinality|injective]].

This closes the cycle of implications, establishing that all five statements in the theorem are logically equivalent.
$$\textbf{Q.E.D.}$$
