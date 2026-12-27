---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. The [[Chapter 2 - Null Spaces and Ranges|range]] of $T$ is the subset $\operatorname{range} T := \{Tv : v \in V\} \subseteq W$. Taking $V = \mathbb{F}$ and $W = \mathbb{F}^2$ as [[Proof of Algebraic Properties of Fn|standard coordinate spaces]] over $\mathbb{F}$ with $T(x) := (x, 0_{\mathbb{F}})$—which satisfies $T \in \mathcal{L}(\mathbb{F}, \mathbb{F}^2)$ and $\operatorname{range} T = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $W = \{0_W\}$, and $T = 0_{\mathcal{L}(V, W)}$)
1. **Zero Domain ($V = \{0_V\}$) or Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** If $V = \{0_V\}$, then every $v \in V$ equals $0_V$, so [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $Tv = T(0_V) = 0_W$; if $T = 0_{\mathcal{L}(V, W)}$, then $Tv = 0_W$ for every $v \in V$ by definition of the [[Chapter 1 - Vector Space of Linear Maps|zero linear map]]. Because $0_V \in V$ ensures $0_W = T(0_V) \in \operatorname{range} T$, both cases force $\operatorname{range} T = \{0_W\}$. Since $0_W \in \{0_W\}$, $0_W + 0_W = 0_W$ by the additive identity axiom in $W$, and $\lambda 0_W = 0_W$ for all $\lambda \in \mathbb{F}$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], [[Proof of the Subspace Criterion|the subspace criterion]] establishes that $\{0_W\}$ is a subspace of $W$.
2. **Zero Codomain ($W = \{0_W\}$):** Because $0_V \in V$ and $T$ [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preserves zero]], $T(0_V) = 0_W$, so $\{0_W\} \subseteq \operatorname{range} T \subseteq W = \{0_W\}$, forcing $\operatorname{range} T = \{0_W\} = W$, which is a subspace of $W$ by [[Proof of the Subspace Criterion|the subspace criterion]].

---
### Verification of the Subspace Criterion
In full generality (including the boundary cases above), [[Proof of the Subspace Criterion|the subspace criterion]] reduces the claim to verifying three closure conditions for $\operatorname{range} T \subseteq W$:

1. **Additive Identity:** Because $0_V \in V$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields $0_W = T(0_V) \in \operatorname{range} T$.
2. **Closure under Addition:** Let $w_1, w_2 \in \operatorname{range} T$ be arbitrary. By definition of [[Chapter 2 - Null Spaces and Ranges|the range]], there exist vectors $v_1, v_2 \in V$ such that $Tv_1 = w_1$ and $Tv_2 = w_2$. Because $v_1 + v_2 \in V$, [[Chapter 1 - Vector Space of Linear Maps|additivity]] of $T$ yields:
$$
\begin{gather}
w_1 + w_2 = Tv_1 + Tv_2 = T(v_1 + v_2) \in \operatorname{range} T \tag{1}
\end{gather}
$$
Step 1 confirms that $\operatorname{range} T$ is closed under addition.
3. **Closure under Scalar Multiplication:** Let $w \in \operatorname{range} T$ and $\lambda \in \mathbb{F}$ be arbitrary. By definition of the range, there exists $v \in V$ such that $Tv = w$. Because $\lambda v \in V$, [[Chapter 1 - Vector Space of Linear Maps|homogeneity]] of $T$ yields:
$$
\begin{gather}
\lambda w = \lambda(Tv) = T(\lambda v) \in \operatorname{range} T \tag{2}
\end{gather}
$$
Step 2 confirms that $\operatorname{range} T$ is closed under scalar multiplication.

Because $\operatorname{range} T$ contains $0_W$ and is closed under addition and scalar multiplication in $W$, [[Proof of the Subspace Criterion|the subspace criterion]] certifies that $\operatorname{range} T$ is a subspace of $W$.
$$\textbf{Q.E.D.}$$