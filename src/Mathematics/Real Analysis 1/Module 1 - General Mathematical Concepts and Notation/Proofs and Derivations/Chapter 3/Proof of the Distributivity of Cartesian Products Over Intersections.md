---
dg-publish: true
---
Let $X, Y, X',$ and $Y'$ be arbitrary sets.

---
# Forward Inclusion
Suppose that $(X \times Y) \cap (X' \times Y') \neq \emptyset$, and let $z \in (X \times Y) \cap (X' \times Y')$ be an arbitrary element. Because every element of an intersection belongs to its first factor and every element of a [[Chapter 3 - Cartesian Products and Relations|Cartesian product]] is an ordered pair, $z = (a, b)$ for some elements $a$ and $b$. By the definition of set intersection:
$$
\begin{gather}
(a, b) \in X \times Y \quad \wedge \quad (a, b) \in X' \times Y' \tag{1}
\end{gather}
$$
Applying the definition of the Cartesian product together with the equality criterion for ordered pairs to both conjuncts of step 1 gives:
$$
\begin{gather}
(a \in X \wedge b \in Y) \quad \wedge \quad (a \in X' \wedge b \in Y') \tag{2}
\end{gather}
$$
By the associativity and commutativity of logical conjunction ($\wedge$), the terms in step 2 can be regrouped by coordinate:
$$
\begin{gather}
(a \in X \wedge a \in X') \quad \wedge \quad (b \in Y \wedge b \in Y') \tag{3}
\end{gather}
$$
By the definition of set intersection, step 3 translates to:
$$
\begin{gather}
a \in (X \cap X') \quad \wedge \quad b \in (Y \cap Y') \tag{4}
\end{gather}
$$
By the definition of the Cartesian product, step 4 implies that:
$$
\begin{gather}
(a, b) \in (X \cap X') \times (Y \cap Y') \tag{5}
\end{gather}
$$
Combining the vacuous empty-set case with step 1 through step 5 for an arbitrary element $z = (a, b)$ establishes that:
$$
\begin{gather}
(X \times Y) \cap (X' \times Y') \subseteq (X \cap X') \times (Y \cap Y') \tag{6}
\end{gather}
$$
---
# Reverse Inclusion
Suppose instead that $(X \cap X') \times (Y \cap Y') \neq \emptyset$, and let $z \in (X \cap X') \times (Y \cap Y')$ be an arbitrary element. By the definition of the Cartesian product, $z = (a, b)$ is an ordered pair for some elements $a$ and $b$; applying the equality criterion for ordered pairs yields:
$$
\begin{gather}
a \in (X \cap X') \quad \wedge \quad b \in (Y \cap Y') \tag{7}
\end{gather}
$$
Applying the definition of set intersection to both conjuncts of step 7 gives:
$$
\begin{gather}
(a \in X \wedge a \in X') \quad \wedge \quad (b \in Y \wedge b \in Y') \tag{8}
\end{gather}
$$
By the associativity and commutativity of logical conjunction ($\wedge$), regrouping the conjuncts in step 8 by Cartesian factors yields:
$$
\begin{gather}
(a \in X \wedge b \in Y) \quad \wedge \quad (a \in X' \wedge b \in Y') \tag{9}
\end{gather}
$$
Applying the definition of the Cartesian product to both components of step 9 establishes that:
$$
\begin{gather}
(a, b) \in X \times Y \quad \wedge \quad (a, b) \in X' \times Y' \tag{10}
\end{gather}
$$
By the definition of set intersection, step 10 implies that:
$$
\begin{gather}
(a, b) \in (X \times Y) \cap (X' \times Y') \tag{11}
\end{gather}
$$
Combining the vacuous empty-set case with step 7 through step 11 for an arbitrary element $z = (a, b)$ establishes that:
$$
\begin{gather}
(X \cap X') \times (Y \cap Y') \subseteq (X \times Y) \cap (X' \times Y') \tag{12}
\end{gather}
$$
By virtue of mutual inclusion in step 6 and step 12, the Principle of Extensionality confirms that:
$$
\begin{gather}
(X \times Y) \cap (X' \times Y') = (X \cap X') \times (Y \cap Y') \tag{13}
\end{gather}
$$