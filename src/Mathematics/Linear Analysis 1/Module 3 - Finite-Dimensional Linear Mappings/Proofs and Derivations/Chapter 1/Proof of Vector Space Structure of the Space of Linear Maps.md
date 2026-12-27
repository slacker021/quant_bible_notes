---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $\mathcal{L}(V, W) \subseteq W^V$ denote the set of all linear maps from $V$ to $W$ equipped with the pointwise addition and scalar multiplication defined in [[Chapter 1 - Vector Space of Linear Maps|the chapter on the vector space of linear maps]]. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ as [[Proof of Algebraic Properties of Fn|coordinate vector spaces]] over $\mathbb{F}$ with the non-zero linear maps $T_1(x_1, x_2) := x_1$ and $T_2(x_1, x_2) := x_2$ in $\mathcal{L}(\mathbb{F}^2, \mathbb{F})$—for which $(T_1 + T_2)(x_1, x_2) = x_1 + x_2$ and $(1_{\mathbb{F}} + 1_{\mathbb{F}})T_1(x_1, x_2) = (1_{\mathbb{F}} + 1_{\mathbb{F}})x_1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Ambient Function Space Structure
Because $0_V \in V$ [[Proof of Uniqueness of Additive Identity and Inverses|exists uniquely]], the domain $V$ is non-empty. Consequently, [[Proof of Vector Space Structure of Function Spaces|the vector space structure of function spaces]] establishes that the set $W^V := \{f : V \to W\}$ of all functions from $V$ to $W$ is a vector space over $\mathbb{F}$ under pointwise addition $(f + g)(v) := f(v) + g(v)$ and pointwise scalar multiplication $(\lambda f)(v) := \lambda(f(v))$, with additive identity the constant zero function $0_{W^V} : V \to W$ defined by $0_{W^V}(v) := 0_W$ for all $v \in V$.

The operations of addition and scalar multiplication on $\mathcal{L}(V, W)$ specified in [[Chapter 1 - Vector Space of Linear Maps|the chapter on the vector space of linear maps]] are precisely the restrictions of the pointwise operations on $W^V$ to the subset $\mathcal{L}(V, W) \subseteq W^V$. By [[Proof of the Subspace Criterion|the subspace criterion]], it therefore suffices to verify that $\mathcal{L}(V, W)$ contains $0_{W^V}$ and is closed under addition and scalar multiplication.

---
### Verification of the Subspace Conditions
1. **Additive Identity:** Define $0_{\mathcal{L}(V, W)} := 0_{W^V}$, so $0_{\mathcal{L}(V, W)}(v) = 0_W$ for all $v \in V$. For arbitrary $u, v \in V$ and $\lambda \in \mathbb{F}$, the additive identity axiom in $W$ and [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic property]] $\lambda 0_W = 0_W$ yield:
$$
\begin{gather}
0_{\mathcal{L}(V, W)}(u + v) = 0_W = 0_W + 0_W = 0_{\mathcal{L}(V, W)}(u) + 0_{\mathcal{L}(V, W)}(v) \tag{1} \\[2mm]
0_{\mathcal{L}(V, W)}(\lambda v) = 0_W = \lambda 0_W = \lambda (0_{\mathcal{L}(V, W)}(v)) \tag{2}
\end{gather}
$$
Step 1 and step 2 verify additivity and homogeneity of $0_{\mathcal{L}(V, W)}$, placing $0_{W^V} = 0_{\mathcal{L}(V, W)} \in \mathcal{L}(V, W)$.

2. **Closure under Addition:** Let $S, T \in \mathcal{L}(V, W)$ be arbitrary. For any $u, v \in V$, applying the definition of $S + T$, additivity of $S$ and $T$, and commutativity and associativity of addition in $W$ yields:
$$
\begin{align}
(S + T)(u + v) &= S(u + v) + T(u + v) \\[2mm]
&= (S u + S v) + (T u + T v) \\[2mm]
&= (S u + T u) + (S v + T v) \\[2mm]
&= (S + T)(u) + (S + T)(v) \tag{3}
\end{align}
$$
For any $\lambda \in \mathbb{F}$ and $v \in V$, applying homogeneity of $S$ and $T$ together with vector distributivity in $W$ yields:
$$
\begin{align}
(S + T)(\lambda v) &= S(\lambda v) + T(\lambda v) \\[2mm]
&= \lambda (S v) + \lambda (T v) \\[2mm]
&= \lambda (S v + T v) \\[2mm]
&= \lambda ((S + T)(v)) \tag{4}
\end{align}
$$
Step 3 and step 4 verify that $S + T \in \mathcal{L}(V, W)$.

3. **Closure under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $T \in \mathcal{L}(V, W)$ be arbitrary. For any $u, v \in V$, applying the definition of $\lambda T$, additivity of $T$, and vector distributivity in $W$ yields:
$$
\begin{align}
(\lambda T)(u + v) &= \lambda (T(u + v)) \\[2mm]
&= \lambda (T u + T v) \\[2mm]
&= \lambda (T u) + \lambda (T v) \\[2mm]
&= (\lambda T)(u) + (\lambda T)(v) \tag{5}
\end{align}
$$
For any $\alpha \in \mathbb{F}$ and $v \in V$, applying homogeneity of $T$, scalar associativity in $W$, and commutativity of scalar multiplication in $\mathbb{F}$ ($\lambda \alpha = \alpha \lambda$) yields:
$$
\begin{align}
(\lambda T)(\alpha v) &= \lambda (T(\alpha v)) \\[2mm]
&= \lambda (\alpha (T v)) \\[2mm]
&= (\lambda \alpha)(T v) \\[2mm]
&= (\alpha \lambda)(T v) \\[2mm]
&= \alpha (\lambda (T v)) \\[2mm]
&= \alpha ((\lambda T)(v)) \tag{6}
\end{align}
$$
Step 5 and step 6 verify that $\lambda T \in \mathcal{L}(V, W)$.

By [[Proof of the Subspace Criterion|the subspace criterion]], $\mathcal{L}(V, W)$ is a subspace of $W^V$, and therefore $\mathcal{L}(V, W)$ is a vector space over $\mathbb{F}$ with additive identity $0_{\mathcal{L}(V, W)}$. In particular, for any $T \in \mathcal{L}(V, W)$, its unique additive inverse $-T = (-1_{\mathbb{F}})T$ belongs to $\mathcal{L}(V, W)$ and satisfies $(-T)(v) = -(Tv)$ for all $v \in V$ (by uniqueness of additive inverses and item 4 of [[Proof of Vector Space Structure of Function Spaces|the vector space structure of function spaces]]).
$$\textbf{Q.E.D.}$$
