---
dg-publish: true
---
Let $E$ and $M$ be arbitrary sets, and let $\emptyset$ denote the empty set.

By the formal definition of the empty set, $\emptyset$ contains no elements: 
$$
\begin{gather}
\forall x \, (x \notin \emptyset), \text{ where } x = x \text{ and } \emptyset : = \{x \in M \mid x \neq x  \} \tag{1}
\end{gather}
$$
By the definition of subset inclusion, a set $A$ is a subset of a set $B$, denoted $A \subseteq B$, if and only if every element belonging to $A$ also belongs to $B$:
$$
\begin{gather}
A \subseteq B \iff \forall x \, (x \in A \implies x \in B) \tag{2}
\end{gather}
$$
Assigning $A = \emptyset$ and $B = E$ into step 2 yields the conditional requirement: 
$$
\begin{gather}
\emptyset \subseteq E \iff \forall x \, (x \in \emptyset \implies x \in E) \tag{3}
\end{gather}
$$
Let $x$ be an arbitrary mathematical object. In classical logic, a conditional statement $P \implies Q$ evaluates to true whenever the antecedent $P$ is false, regardless of the truth value of the consequent $Q$. By universal instantiation of step 1, $x \notin \emptyset$, so the antecedent $x \in \emptyset$ is false. Consequently, the implication: 
$$
\begin{gather}
x \in \emptyset \implies x \in E \tag{4}
\end{gather}
$$
holds vacuously. Because $x$ is arbitrary, universal generalization satisfies the universal condition on the right-hand side of step 3, and it follows that: 
$$
\begin{gather}
\emptyset \subseteq E \tag{5}
\end{gather}
$$
$$
\textbf{Q.E.D}
$$