---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $P \in \mathcal{L}(V)$ be a linear operator ([[Chapter 1 - Vector Space of Linear Maps]]) satisfying $P^2 = P$, where $P^2 := PP \in \mathcal{L}(V)$ (Proposition 1 of [[Proof of Algebraic Properties of Products of Linear Maps]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $P(x_1, x_2) := (x_1, 0_{\mathbb{F}})$—which satisfies $P^2(x_1, x_2) = P(x_1, 0_{\mathbb{F}}) = (x_1, 0_{\mathbb{F}}) = P(x_1, x_2)$, $\operatorname{null} P = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$, $\operatorname{range} P = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$, and $\mathbb{F}^2 = \operatorname{null} P \oplus \operatorname{range} P$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $P = 0_{\mathcal{L}(V)}$, and $P = I_V$)
1. **Zero Space ($V = \{0_V\}$) or Zero Operator ($P = 0_{\mathcal{L}(V)}$):** Here $\operatorname{null} P = V$ and $\operatorname{range} P = \{0_V\}$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]). By Proposition 4 of [[Proof of Algebraic Properties of Subspace Addition]], $\operatorname{null} P + \operatorname{range} P = V + \{0_V\} = V$, and $\operatorname{null} P \cap \operatorname{range} P = V \cap \{0_V\} = \{0_V\}$, so [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] gives $V = \operatorname{null} P \oplus \operatorname{range} P$.
2. **Identity Operator ($P = I_V$):** Here $\operatorname{null} P = \{0_V\}$ and $\operatorname{range} P = V$. By Proposition 4 of [[Proof of Algebraic Properties of Subspace Addition]], $\operatorname{null} P + \operatorname{range} P = \{0_V\} + V = V$, and $\operatorname{null} P \cap \operatorname{range} P = \{0_V\} \cap V = \{0_V\}$, so [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] gives $V = \operatorname{null} P \oplus \operatorname{range} P$.

---
### General Direct-Sum Verification
In full generality, [[Proof that the Null Space Is a Subspace]] and [[Proof that the Range Is a Subspace]] establish that $\operatorname{null} P$ and $\operatorname{range} P$ are subspaces of $V$. By [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]], $V = \operatorname{null} P \oplus \operatorname{range} P$ holds if and only if $V = \operatorname{null} P + \operatorname{range} P$ and $\operatorname{null} P \cap \operatorname{range} P = \{0_V\}$.

1. **Spanning Sum ($V = \operatorname{null} P + \operatorname{range} P$):** Because $\operatorname{null} P$ and $\operatorname{range} P$ are subspaces of $V$, [[Proof that Sum of Subspaces is the Smallest Containing Subspace]] guarantees $\operatorname{null} P + \operatorname{range} P \subseteq V$. Conversely, let $v \in V$ be arbitrary, and decompose $v$ via the additive inverse $-Pv \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) as:
$$
\begin{gather}
v = (v - Pv) + Pv \tag{1}
\end{gather}
$$
Applying additivity of $P$, Proposition 2 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] ($P(-Pv) = -P(Pv)$), and the idempotence hypothesis $P^2 = P$ yields:
$$
\begin{gather}
P(v - Pv) = Pv + P(-Pv) = Pv - P(Pv) = Pv - P^2 v = Pv - Pv = 0_V \tag{2}
\end{gather}
$$
Step 2 places $v - Pv \in \operatorname{null} P$, while $Pv \in \operatorname{range} P$ by definition ([[Chapter 2 - Null Spaces and Ranges]]). Step 1 therefore places $v \in \operatorname{null} P + \operatorname{range} P$, establishing $V = \operatorname{null} P + \operatorname{range} P$.
2. **Zero Intersection ($\operatorname{null} P \cap \operatorname{range} P = \{0_V\}$):** Because $\operatorname{null} P$ and $\operatorname{range} P$ are subspaces of $V$, [[Proof of the Subspace Criterion]] places $0_V \in \operatorname{null} P \cap \operatorname{range} P$, so $\{0_V\} \subseteq \operatorname{null} P \cap \operatorname{range} P$. Conversely, let $v \in \operatorname{null} P \cap \operatorname{range} P$ be arbitrary. Because $v \in \operatorname{null} P$, $Pv = 0_V$. Because $v \in \operatorname{range} P$, there exists $u \in V$ such that $v = Pu$. Applying the hypothesis $P^2 = P$ yields:
$$
\begin{gather}
v = Pu = P^2 u = P(Pu) = Pv = 0_V \tag{3}
\end{gather}
$$
Step 3 establishes $\operatorname{null} P \cap \operatorname{range} P \subseteq \{0_V\}$, forcing $\operatorname{null} P \cap \operatorname{range} P = \{0_V\}$.

Applying [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] concludes that $V = \operatorname{null} P \oplus \operatorname{range} P$.
$$\textbf{Q.E.D.}$$