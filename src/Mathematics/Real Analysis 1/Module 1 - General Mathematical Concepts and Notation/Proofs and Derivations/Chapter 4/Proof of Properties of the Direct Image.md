---
dg-publish: true
---
Let $f: X \to Y$ be a mapping, and let $A$ and $B$ be arbitrary subsets of $X$.

---
# Proposition 1
Assume that $A \subseteq B$. If $f(A) = \emptyset$—which occurs in particular when $A = \emptyset$, since the [[Chapter 4 - Functions and Cardinality|definition of the direct image]] gives $f(\emptyset) = \emptyset$—then $f(A) \subseteq f(B)$ holds vacuously because the empty set is a subset of every set. Suppose now that $f(A) \neq \emptyset$, and let $y \in f(A)$ be an arbitrary element. By the definition of the direct image under $f$, there exists at least one element $x \in A$ such that:
$$
\begin{gather}
f(x) = y \tag{1}
\end{gather}
$$
Because $A \subseteq B$, the condition $x \in A$ requires:
$$
\begin{gather}
x \in B \tag{2}
\end{gather}
$$
Because $x \in B$ and $y = f(x)$, the definition of the direct image confirms that:
$$
\begin{gather}
y \in f(B) \tag{3}
\end{gather}
$$
Since $y \in f(B)$ holds for every $y \in f(A)$ (and $f(A) \subseteq f(B)$ holds vacuously when $f(A) = \emptyset$), it follows that:
$$
\begin{gather}
A \subseteq B \implies f(A) \subseteq f(B) \tag{4}
\end{gather}
$$

To demonstrate that $f(A) \subseteq f(B)$ does not imply $A \subseteq B$ in general, consider the constant mapping $f: \{1, 2\} \to \{0\}$ defined by $f(1) = 0$ and $f(2) = 0$. Let $A = \{1\}$ and $B = \{2\}$. Evaluating the direct images yields:
$$
\begin{gather}
f(A) = \{0\} \quad \wedge \quad f(B) = \{0\} \tag{5}
\end{gather}
$$
Here, $f(A) \subseteq f(B)$ holds by reflexivity, yet $A \not\subseteq B$ because $1 \in A$ and $1 \notin B$. Therefore, the converse of step 4 fails in general.

---
# Proposition 2
Assume that $A \neq \emptyset$; consequently, there exists at least one witness element $x_0 \in A$. Since $A \subseteq X$, it follows that $x_0 \in X$. Because $f: X \to Y$ is a well-defined mapping, $f$ assigns $x_0$ to a unique value $y_0 = f(x_0) \in Y$. By the [[Chapter 4 - Functions and Cardinality|definition of the direct image]]:
$$
\begin{gather}
f(A) = \{f(x) \in Y \mid x \in A\} \tag{6}
\end{gather}
$$
Since $x_0 \in A$ and $y_0 = f(x_0) \in Y$, the element $y_0$ satisfies the defining condition of step 6, and therefore $y_0 \in f(A)$. Because $f(A)$ contains at least one element, $f(A) \neq \emptyset$. Discharging the assumption $A \neq \emptyset$ yields:
$$
\begin{gather}
A \neq \emptyset \implies f(A) \neq \emptyset \tag{7}
\end{gather}
$$

---
# Proposition 3
If $f(A \cap B) = \emptyset$ (in particular, whenever $A \cap B = \emptyset$, since $f(\emptyset) = \emptyset$), then the inclusion $f(A \cap B) \subseteq f(A) \cap f(B)$ holds vacuously because the empty set is a subset of every set. Suppose instead that $f(A \cap B) \neq \emptyset$, and let $y \in f(A \cap B)$ be an arbitrary element. By the definition of the [[Chapter 4 - Functions and Cardinality|direct image]], there exists an element $x \in A \cap B$ such that $f(x) = y$. By the definition of the [[Chapter 2 - Naive Set Theory|set intersection]]:
$$
\begin{gather}
x \in A \cap B \implies (x \in A) \wedge (x \in B) \tag{8}
\end{gather}
$$
Applying step 8 to $x \in A \cap B$ gives $x \in A$ and $x \in B$. Because $f(x) = y$, the definition of the direct image applied to each conjunct yields:
$$
\begin{gather}
(y \in f(A)) \wedge (y \in f(B)) \tag{9}
\end{gather}
$$
By the definition of the set intersection, step 9 implies that:
$$
\begin{gather}
y \in f(A) \cap f(B) \tag{10}
\end{gather}
$$
Because $y \in f(A \cap B)$ was chosen arbitrarily in the non-empty case—and the case $f(A \cap B) = \emptyset$ was already established—step 8 through step 10, together with the definition of a [[Chapter 2 - Naive Set Theory|subset]], establish that:
$$
\begin{gather}
f(A \cap B) \subseteq f(A) \cap f(B) \tag{11}
\end{gather}
$$

---
# Proposition 4

If $A \cup B = \emptyset$ (equivalently, $A = \emptyset$ and $B = \emptyset$), then by the definition of the [[Chapter 4 - Functions and Cardinality|direct image]], no element $x \in \emptyset$ exists, so $f(A \cup B) = f(\emptyset) = \emptyset = \emptyset \cup \emptyset = f(A) \cup f(B)$ holds directly. Assume henceforth that $A \cup B \neq \emptyset$; note that if either $A = \emptyset$ or $B = \emptyset$ individually, the subset inclusions and disjunctive case analysis below remain unconditionally valid because the [[Proof that the Empty Set is the Subset of Any Set|empty set is a subset of every set]] and an impossible branch in a disjunction holds vacuously.

### Forward Inclusion
Because $A \cup B \neq \emptyset$, [[#Proposition 2|non-emptiness preservation]] guarantees that $f(A \cup B) \neq \emptyset$. Let $y \in f(A \cup B)$ be an arbitrary element. By the definition of the [[Chapter 4 - Functions and Cardinality|direct image]], there exists an element $x \in A \cup B$ such that $f(x) = y$. By the definition of the [[Chapter 2 - Naive Set Theory|set union]]:
$$
\begin{gather}
x \in A \cup B \implies (x \in A) \lor (x \in B) \tag{12}
\end{gather}
$$
This disjunction yields two exhaustive cases:
$$
\begin{gather}
\text{Case 1: If } x \in A \text{, then } y = f(x) \text{ yields } y \in f(A) \text{, and consequently } y \in f(A) \cup f(B). \\[2mm]
\text{Case 2: If } x \in B \text{, then } y = f(x) \text{ yields } y \in f(B) \text{, and consequently } y \in f(A) \cup f(B). \tag{13}
\end{gather}
$$
In both cases, $y \in f(A) \cup f(B)$. Because $y \in f(A \cup B)$ was arbitrary, step 12 and step 13 establish that:
$$
\begin{gather}
f(A \cup B) \subseteq f(A) \cup f(B) \tag{14}
\end{gather}
$$

### Reverse Inclusion
By the definition of the [[Chapter 2 - Naive Set Theory|set union]], $A \subseteq A \cup B$ and $B \subseteq A \cup B$. Applying the [[#Proposition 1|monotonicity property]] of the direct image:
$$
\begin{gather}
A \subseteq A \cup B \implies f(A) \subseteq f(A \cup B) \tag{15}
\end{gather}
$$
$$
\begin{gather}
B \subseteq A \cup B \implies f(B) \subseteq f(A \cup B) \tag{16}
\end{gather}
$$
Combining step 15 and step 16 via the [[Proof of Elementary Lemma of Set Complementation|union inclusion property]] yields:
$$
\begin{gather}
f(A) \cup f(B) \subseteq f(A \cup B) \tag{17}
\end{gather}
$$
By mutual inclusion in step 14 and step 17, the [[Chapter 2 - Naive Set Theory|Principle of Extensionality]] confirms that:
$$
\begin{gather}
f(A \cup B) = f(A) \cup f(B) \tag{18}
\end{gather}
$$

$$\textbf{Q.E.D.}$$
