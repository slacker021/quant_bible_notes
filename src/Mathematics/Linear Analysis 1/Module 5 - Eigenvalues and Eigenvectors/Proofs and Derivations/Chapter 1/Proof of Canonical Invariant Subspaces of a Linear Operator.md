---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over $\mathbb{F}$]] with $T(x_1, x_2) := (x_1, 0_{\mathbb{F}})$ and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$—where $\operatorname{null} T = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$, $\operatorname{range} T = U$, and $T|_U = I_U \in \mathcal{L}(U)$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three parts simultaneously.

---
### Part 1 (Linearity of the Restriction Operator $T|_U \in \mathcal{L}(U)$)
Let $U$ be a subspace of $V$ invariant under $T$. By definition of $T$-invariance, $Tu \in U$ for every $u \in U$, so the formula $(T|_U)(u) := Tu$ defines a function $T|_U : U \to U$. Moreover, $U$ is itself a [[Chapter 3 - Subspaces, Sums, and Direct Sums|vector space over $\mathbb{F}$]] under the restricted operations of $V$. For arbitrary $u_1, u_2 \in U$ and $\lambda \in \mathbb{F}$, closure of $U$ under addition and scalar multiplication ensures $u_1 + u_2 \in U$ and $\lambda u_1 \in U$, and [[Chapter 1 - Vector Space of Linear Maps|linearity of $T$]] on $V$ yields:
$$
\begin{align}
(T|_U)(u_1 + u_2) &= T(u_1 + u_2) = T u_1 + T u_2 = (T|_U)(u_1) + (T|_U)(u_2), \tag{1} \\[2mm]
(T|_U)(\lambda u_1) &= T(\lambda u_1) = \lambda (T u_1) = \lambda (T|_U)(u_1). \tag{2}
\end{align}
Step 1 and step 2 verify additivity and homogeneity of $T|_U$, proving $T|_U \in \mathcal{L}(U)$.

---
### Part 2 (Invariance of $\{0_V\}$, $V$, $\operatorname{null} T$, and $\operatorname{range} T$)
1. **Zero Subspace $\{0_V\}$:** The set $\{0_V\}$ is a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace of $V$]]. For any $u \in \{0_V\}$, one has $u = 0_V$, so [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields $Tu = T(0_V) = 0_V \in \{0_V\}$. Thus $\{0_V\}$ is invariant under $T$.
2. **Ambient Space $V$:** $V$ is a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace of itself]]. Because $T : V \to V$ has codomain $V$, every $u \in V$ satisfies $Tu \in V$. Thus $V$ is invariant under $T$.
3. **Null Space $\operatorname{null} T$:** $\operatorname{null} T$ is a [[Proof that the Null Space Is a Subspace|subspace of $V$]]. For any $u \in \operatorname{null} T$, $Tu = 0_V$ by definition of the [[Chapter 2 - Null Spaces and Ranges|null space]]. Because [[Proof that the Null Space Is a Subspace|$0_V \in \operatorname{null} T$]], it follows that $Tu = 0_V \in \operatorname{null} T$. Thus $\operatorname{null} T$ is invariant under $T$.
4. **Range $\operatorname{range} T$:** $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace of $V$]]. For any $u \in \operatorname{range} T \subseteq V$, the image $Tu$ is of the form $T(u)$ with $u \in V$, which lies in $\operatorname{range} T$ by definition of the [[Chapter 2 - Null Spaces and Ranges|range]]. Thus $\operatorname{range} T$ is invariant under $T$.

---
### Part 3 (Sufficient Inclusion Conditions)
Let $U$ be a subspace of $V$.
- **Case $U \subseteq \operatorname{null} T$:** For every $u \in U$, the inclusion $U \subseteq \operatorname{null} T$ implies $Tu = 0_V$. Because $U$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] guarantees $0_V \in U$, whence $Tu = 0_V \in U$. Thus $U$ is invariant under $T$.
- **Case $\operatorname{range} T \subseteq U$:** For every $u \in U \subseteq V$, the image $Tu$ belongs to $\operatorname{range} T$ by definition of the [[Chapter 2 - Null Spaces and Ranges|range]]. The inclusion $\operatorname{range} T \subseteq U$ therefore forces $Tu \in U$. Thus $U$ is invariant under $T$.
$$\textbf{Q.E.D.}$$