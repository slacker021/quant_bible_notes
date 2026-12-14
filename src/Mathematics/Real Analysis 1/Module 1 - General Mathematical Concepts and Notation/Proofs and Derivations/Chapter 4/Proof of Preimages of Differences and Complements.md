---
dg-publish: true
---
Let $f: X \to Y$ be a mapping, and let $A'$ and $B'$ be arbitrary subsets of $Y$.

---
# Proposition 1
By definition of the preimage, $f^{-1}(S) = \{x \in X : f(x) \in S\} \subseteq X$ for every subset $S \subseteq Y$; in particular, both $f^{-1}(A' \setminus B')$ and $f^{-1}(A') \setminus f^{-1}(B')$ are subsets of $X$. When $X = \emptyset$, every subset of $X$ is empty, so both sets equal $\emptyset$. For every $x \in X$ (including the boundary cases in which $A'$, $B'$, or $A' \setminus B'$ is empty), the definitions of the preimage and set difference, together with the fact that $f(x) \notin B' \iff x \notin f^{-1}(B')$ by logical negation, yield the chain of reversible equivalences:
$$
\begin{aligned}
x \in f^{-1}(A' \setminus B') &\iff f(x) \in A' \setminus B' \\
&\iff (f(x) \in A') \land (f(x) \notin B') \\
&\iff (x \in f^{-1}(A')) \land (x \notin f^{-1}(B')) \\
&\iff x \in f^{-1}(A') \setminus f^{-1}(B')
\end{aligned} \tag{1}
$$
Because the equivalence of step 1 holds universally for all $x \in X$ and both $f^{-1}(A' \setminus B')$ and $f^{-1}(A') \setminus f^{-1}(B')$ are contained in $X$, no element outside $X$ can belong to either set; hence the Principle of Extensionality confirms that:
$$
\begin{gather}
f^{-1}(A' \setminus B') = f^{-1}(A') \setminus f^{-1}(B') \tag{2}
\end{gather}
$$

---
# Proposition 2

### Method 1 (Algebraic Reduction via Set Difference)
Because $f: X \to Y$ is a mapping from domain $X$ into codomain $Y$, the [[Chapter 4 - Functions and Cardinality|preimage]] of the total codomain satisfies $f^{-1}(Y) = \{x \in X \mid f(x) \in Y\} \subseteq X$. Conversely, every element $x \in X$ satisfies $f(x) \in Y$ and thus belongs to $f^{-1}(Y)$, a condition that holds vacuously when $X = \emptyset$. Consequently, the preimage of the total codomain equals the total domain:
$$
\begin{gather}
f^{-1}(Y) = X \tag{3}
\end{gather}
$$
By definition of the [[Chapter 2 - Naive Set Theory|set complement]], $C_Y(A') = Y \setminus A'$. Because $Y \subseteq Y$ and $A' \subseteq Y$, the set difference identity established in step 2 applies to $Y$ and $A'$. Moreover, $f^{-1}(A') \subseteq X$, so the complement $C_X(f^{-1}(A')) = X \setminus f^{-1}(A')$ is well-defined. Combining these facts with step 3 gives:
$$
\begin{aligned}
f^{-1}(C_Y(A')) &= f^{-1}(Y \setminus A') \\
&= f^{-1}(Y) \setminus f^{-1}(A') \\
&= X \setminus f^{-1}(A') \\
&= C_X(f^{-1}(A'))
\end{aligned} \tag{4}
$$
Step 4 establishes the required complementation identity.

### Method 2 (Pointwise Verification)
Alternatively, both $f^{-1}(C_Y(A'))$ and $C_X(f^{-1}(A'))$ are subsets of $X$, so any element outside $X$ belongs to neither set. Consider an arbitrary element $x \in X$; when $X = \emptyset$, both sets equal $\emptyset$ and the universal membership condition over $X$ holds vacuously. For $x \in X$, $f(x) \in Y$ holds by definition of $f: X \to Y$, and the definition of the preimage gives $x \in f^{-1}(A') \iff f(x) \in A'$, so $f(x) \notin A' \iff x \notin f^{-1}(A')$. Unpacking the definitions yields:
$$
\begin{aligned}
x \in f^{-1}(C_Y(A')) &\iff f(x) \in C_Y(A') \\
&\iff (f(x) \in Y) \land (f(x) \notin A') \\
&\iff (x \in X) \land (x \notin f^{-1}(A')) \\
&\iff x \in C_X(f^{-1}(A'))
\end{aligned} \tag{5}
$$
Because each transition in step 5 is an unbroken logical equivalence and both sets are subsets of $X$, every element in the universe belongs to $f^{-1}(C_Y(A'))$ if and only if it belongs to $C_X(f^{-1}(A'))$. By the [[Chapter 2 - Naive Set Theory|Principle of Extensionality]]:
$$
\begin{gather}
f^{-1}(C_Y(A')) = C_X(f^{-1}(A')) \tag{6}
\end{gather}
$$
At the boundary cases, because $f^{-1}(\emptyset) = \{x \in X \mid f(x) \in \emptyset\} = \emptyset$, when $A' = \emptyset$, step 3 gives $f^{-1}(C_Y(\emptyset)) = f^{-1}(Y) = X$ while $C_X(f^{-1}(\emptyset)) = C_X(\emptyset) = X$; when $A' = Y$, $f^{-1}(C_Y(Y)) = f^{-1}(\emptyset) = \emptyset$ while step 3 yields $C_X(f^{-1}(Y)) = C_X(X) = \emptyset$; and when $X = \emptyset$, both sets are subsets of $\emptyset$ and therefore equal $\emptyset$.

$$\textbf{Q.E.D.}$$
