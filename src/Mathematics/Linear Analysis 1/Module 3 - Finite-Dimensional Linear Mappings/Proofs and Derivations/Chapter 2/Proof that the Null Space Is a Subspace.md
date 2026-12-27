---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. By definition, the [[Chapter 2 - Null Spaces and Ranges|null space]] of $T$ is the subset $\operatorname{null} T := \{v \in V : Tv = 0_W\} \subseteq V$. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ as [[Proof of Algebraic Properties of Fn|coordinate vector spaces]] over $\mathbb{F}$ with the coordinate projection $T(x_1, x_2) := x_1$—which satisfies $T \in \mathcal{L}(\mathbb{F}^2, \mathbb{F})$ and $\operatorname{null} T = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$ and $T = 0_{\mathcal{L}(V, W)}$)
1. **Zero Domain ($V = \{0_V\}$):** Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps map zero to zero]], $T(0_V) = 0_W$, so $0_V \in \operatorname{null} T \subseteq V = \{0_V\}$, forcing $\operatorname{null} T = \{0_V\}$. Because $0_V + 0_V = 0_V$ by the additive identity axiom in $V$ and $\lambda 0_V = 0_V$ for all $\lambda \in \mathbb{F}$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], the [[Proof of the Subspace Criterion|subspace criterion]] establishes that $\{0_V\}$ is a subspace of $V$.
2. **Zero Linear Map ($T = 0_{\mathcal{L}(V, W)}$):** Because $Tv = 0_W$ for every $v \in V$, $\operatorname{null} T = V$, which is a subspace of $V$ by the [[Proof of the Subspace Criterion|subspace criterion]].

---
### Verification of the Subspace Criterion
In full generality (including the boundary cases above), the [[Proof of the Subspace Criterion|subspace criterion]] reduces the claim to verifying three closure conditions for $\operatorname{null} T \subseteq V$:

1. **Additive Identity:** Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps map zero to zero]], $T(0_V) = 0_W$. Hence $0_V \in \operatorname{null} T$.
2. **Closure under Addition:** Let $u, v \in \operatorname{null} T$ be arbitrary, so $Tu = 0_W$ and $Tv = 0_W$. Applying [[Chapter 1 - Vector Space of Linear Maps|additivity]] of $T$ and the additive identity axiom in $W$ yields:
$$
\begin{gather}
T(u + v) = Tu + Tv = 0_W + 0_W = 0_W \tag{1}
\end{gather}
$$
Step 1 places $u + v \in \operatorname{null} T$.
3. **Closure under Scalar Multiplication:** Let $u \in \operatorname{null} T$ and $\lambda \in \mathbb{F}$ be arbitrary, so $Tu = 0_W$. Applying [[Chapter 1 - Vector Space of Linear Maps|homogeneity]] of $T$ and [[Proof of Elementary Arithmetic Properties of Vector Spaces|scalar multiplication by zero]] in $W$ yields:
$$
\begin{gather}
T(\lambda u) = \lambda(Tu) = \lambda 0_W = 0_W \tag{2}
\end{gather}
$$
Step 2 places $\lambda u \in \operatorname{null} T$.

Because $\operatorname{null} T$ contains $0_V$ and is closed under addition and scalar multiplication in $V$, the [[Proof of the Subspace Criterion|subspace criterion]] certifies that $\operatorname{null} T$ is a subspace of $V$.
$$\textbf{Q.E.D.}$$