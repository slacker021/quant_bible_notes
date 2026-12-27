---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $P \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] satisfying $P^2 = P$, where $P^2 := PP \in \mathcal{L}(V)$ by [[Proof of Algebraic Properties of Products of Linear Maps|Proposition 1 of the algebraic properties of products of linear maps]]. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with $P(x_1, x_2) := (x_1, 0_{\mathbb{F}})$—which satisfies $P^2(x_1, x_2) = P(x_1, 0_{\mathbb{F}}) = (x_1, 0_{\mathbb{F}}) = P(x_1, x_2)$, $\operatorname{null} P = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$, $\operatorname{range} P = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$, and $\mathbb{F}^2 = \operatorname{null} P \oplus \operatorname{range} P$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $P = 0_{\mathcal{L}(V)}$, and $P = I_V$)
1. **Zero Space ($V = \{0_V\}$) or Zero Operator ($P = 0_{\mathcal{L}(V)}$):** Here $\operatorname{null} P = V$ and $\operatorname{range} P = \{0_V\}$ by definition of the zero operator and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]]. By [[Proof of Algebraic Properties of Subspace Addition|the algebraic properties of subspace addition]], $\operatorname{null} P + \operatorname{range} P = V + \{0_V\} = V$, and $\operatorname{null} P \cap \operatorname{range} P = V \cap \{0_V\} = \{0_V\}$, so the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]] gives $V = \operatorname{null} P \oplus \operatorname{range} P$.
2. **Identity Operator ($P = I_V$):** Here $\operatorname{null} P = \{0_V\}$ and $\operatorname{range} P = V$. By [[Proof of Algebraic Properties of Subspace Addition|the algebraic properties of subspace addition]], $\operatorname{null} P + \operatorname{range} P = \{0_V\} + V = V$, and $\operatorname{null} P \cap \operatorname{range} P = \{0_V\} \cap V = \{0_V\}$, so the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]] gives $V = \operatorname{null} P \oplus \operatorname{range} P$.

---
### General Direct-Sum Verification
In full generality, the [[Proof that the Null Space Is a Subspace|null space]] and [[Proof that the Range Is a Subspace|range]] of $P$ are subspaces of $V$. By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]], $V = \operatorname{null} P \oplus \operatorname{range} P$ holds if and only if $V = \operatorname{null} P + \operatorname{range} P$ and $\operatorname{null} P \cap \operatorname{range} P = \{0_V\}$.

1. **Spanning Sum ($V = \operatorname{null} P + \operatorname{range} P$):** Because $\operatorname{null} P$ and $\operatorname{range} P$ are subspaces of $V$, the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sum of subspaces is the smallest containing subspace]], which guarantees $\operatorname{null} P + \operatorname{range} P \subseteq V$. Conversely, let $v \in V$ be arbitrary, and decompose $v$ via the [[Proof of Uniqueness of Additive Identity and Inverses|additive inverse]] $-Pv \in V$ as:
$$
\begin{gather}
v = (v - Pv) + Pv \tag{1}
\end{gather}
$$
Applying additivity of $P$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] ($P(-Pv) = -P(Pv)$), and the idempotence hypothesis $P^2 = P$ yields:
$$
\begin{gather}
P(v - Pv) = Pv + P(-Pv) = Pv - P(Pv) = Pv - P^2 v = Pv - Pv = 0_V \tag{2}
\end{gather}
$$
Step 2 places $v - Pv \in \operatorname{null} P$, while $Pv \in \operatorname{range} P$ by [[Chapter 2 - Null Spaces and Ranges|definition of the range]]. Step 1 therefore places $v \in \operatorname{null} P + \operatorname{range} P$, establishing $V = \operatorname{null} P + \operatorname{range} P$.
2. **Zero Intersection ($\operatorname{null} P \cap \operatorname{range} P = \{0_V\}$):** Because $\operatorname{null} P$ and $\operatorname{range} P$ are subspaces of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] places $0_V \in \operatorname{null} P \cap \operatorname{range} P$, so $\{0_V\} \subseteq \operatorname{null} P \cap \operatorname{range} P$. Conversely, let $v \in \operatorname{null} P \cap \operatorname{range} P$ be arbitrary. Because $v \in \operatorname{null} P$, $Pv = 0_V$. Because $v \in \operatorname{range} P$, there exists $u \in V$ such that $v = Pu$. Applying the hypothesis $P^2 = P$ yields:
$$
\begin{gather}
v = Pu = P^2 u = P(Pu) = Pv = 0_V \tag{3}
\end{gather}
$$
Step 3 establishes $\operatorname{null} P \cap \operatorname{range} P \subseteq \{0_V\}$, forcing $\operatorname{null} P \cap \operatorname{range} P = \{0_V\}$.

Applying the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]] concludes that $V = \operatorname{null} P \oplus \operatorname{range} P$.
$$\textbf{Q.E.D.}$$