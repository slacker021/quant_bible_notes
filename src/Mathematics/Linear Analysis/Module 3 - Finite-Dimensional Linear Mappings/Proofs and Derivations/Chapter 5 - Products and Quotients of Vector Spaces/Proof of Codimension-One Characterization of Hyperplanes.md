---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]). Note that $\mathbb{F}$ is a $1$-dimensional vector space over itself with basis $(1_{\mathbb{F}})$ ([[Proof of Algebraic Properties of Fn]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with $\varphi \in \mathcal{L}(\mathbb{F}^2, \mathbb{F})$ defined by $\varphi(x_1, x_2) := x_1$ and $U := \operatorname{null} \varphi = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$—where $\varphi \neq 0_{\mathcal{L}(V, \mathbb{F})}$ and $\dim(V/U) = 1$ with basis $((1_{\mathbb{F}}, 0_{\mathbb{F}}) + U)$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

Suppose that $\varphi \in \mathcal{L}(V, \mathbb{F})$ ([[Chapter 1 - Vector Space of Linear Maps]]) is nonzero ($\varphi \neq 0_{\mathcal{L}(V, \mathbb{F})}$). Observe that $\varphi \neq 0_{\mathcal{L}(V, \mathbb{F})}$ forces $V \neq \{0_V\}$, because on $\{0_V\}$ Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] would force $\varphi(0_V) = 0_{\mathbb{F}}$ and hence $\varphi = 0_{\mathcal{L}(V, \mathbb{F})}$. No finite-dimensionality hypothesis on $V$ is assumed (in particular, the boundary case $\dim V = 1$ and the infinite-dimensional case $V$ are governed uniformly by the argument below).

### Range of a Nonzero Linear Functional and Quotient Isomorphism
Because $\varphi \neq 0_{\mathcal{L}(V, \mathbb{F})}$, there exists a vector $u \in V$ such that $\varphi(u) \neq 0_{\mathbb{F}}$. Because $\varphi(u)$ is a nonzero element of the field $\mathbb{F}$, its multiplicative inverse $\varphi(u)^{-1} \in \mathbb{F}$ exists. Define:
$$
\begin{gather}
v_0 := \varphi(u)^{-1} u \in V \tag{1}
\end{gather}
$$
By homogeneity of $\varphi$ ([[Chapter 1 - Vector Space of Linear Maps]]), step 1 satisfies:
$$
\begin{gather}
\varphi(v_0) = \varphi\big(\varphi(u)^{-1} u\big) = \varphi(u)^{-1} \varphi(u) = 1_{\mathbb{F}} \tag{2}
\end{gather}
$$
For any scalar $c \in \mathbb{F}$, homogeneity and step 2 yield $\varphi(c v_0) = c \varphi(v_0) = c 1_{\mathbb{F}} = c$, placing $c \in \operatorname{range} \varphi$; hence $\operatorname{range} \varphi = \mathbb{F}$.

By [[Proof that the Null Space Is a Subspace]], $\operatorname{null} \varphi$ is a subspace of $V$, so $V/\operatorname{null} \varphi$ is a vector space over $\mathbb{F}$ with additive identity $0_{V/\operatorname{null} \varphi} = 0_V + \operatorname{null} \varphi$ ([[Chapter 5 - Products and Quotients of Vector Spaces]], [[Proof of Vector Space Structure of the Quotient Space]]). By [[Proof of the First Isomorphism Theorem for Vector Spaces]] (which holds without finite-dimensionality assumptions on $V$), the induced map $\widetilde{\varphi} \in \mathcal{L}(V/\operatorname{null} \varphi, \mathbb{F})$ defined by $\widetilde{\varphi}(v + \operatorname{null} \varphi) := \varphi(v)$ is injective and has $\operatorname{range} \widetilde{\varphi} = \operatorname{range} \varphi = \mathbb{F}$.

### Direct Basis Verification in $V/\operatorname{null} \varphi$
Verify that the single-element list $(v_0 + \operatorname{null} \varphi)$ is a basis of $V/\operatorname{null} \varphi$:
1. **Spanning Property:** Let $v + \operatorname{null} \varphi \in V/\operatorname{null} \varphi$ be arbitrary (with $v \in V$). Using step 2, linearity of $\varphi$, and Proposition 2 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] gives:
$$
\begin{gather}
\varphi\big(v - \varphi(v) v_0\big) = \varphi(v) - \varphi(v)\varphi(v_0) = \varphi(v) - \varphi(v) 1_{\mathbb{F}} = 0_{\mathbb{F}} \tag{3}
\end{gather}
$$
   Step 3 places $v - \varphi(v) v_0 \in \operatorname{null} \varphi$. Applying [[Proof of Equality and Disjointness Criterion for Translates]] together with the scalar-multiplication rule on $V/\operatorname{null} \varphi$ yields:
$$
\begin{gather}
v + \operatorname{null} \varphi = \big(\varphi(v) v_0\big) + \operatorname{null} \varphi = \varphi(v)\big(v_0 + \operatorname{null} \varphi\big) \tag{4}
\end{gather}
$$
   Step 4 shows that $(v_0 + \operatorname{null} \varphi)$ spans $V/\operatorname{null} \varphi$.
2. **Linear Independence:** Suppose $c \in \mathbb{F}$ satisfies $c(v_0 + \operatorname{null} \varphi) = 0_V + \operatorname{null} \varphi$. Applying $\widetilde{\varphi}$ and Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] together with step 2 gives:
$$
\begin{gather}
c = c 1_{\mathbb{F}} = c \varphi(v_0) = c \widetilde{\varphi}(v_0 + \operatorname{null} \varphi) = \widetilde{\varphi}\big(c(v_0 + \operatorname{null} \varphi)\big) = \widetilde{\varphi}(0_{V/\operatorname{null} \varphi}) = 0_{\mathbb{F}} \tag{5}
\end{gather}
$$
   Step 5 shows that $(v_0 + \operatorname{null} \varphi)$ is linearly independent in $V/\operatorname{null} \varphi$.

Because $(v_0 + \operatorname{null} \varphi)$ is a finite list of length $1$ that spans $V/\operatorname{null} \varphi$ and is linearly independent, $V/\operatorname{null} \varphi$ is finite-dimensional with basis $(v_0 + \operatorname{null} \varphi)$, and [[Proof of Invariance of Basis Length]] establishes $\dim(V/\operatorname{null} \varphi) = 1$. (In particular, in the boundary case $\dim V = 1$, $\operatorname{null} \varphi = \{0_V\}$ and $V/\operatorname{null} \varphi$ still has dimension $1$.)

---
# Proposition 2

Suppose that $U$ is a subspace of the arbitrary (not necessarily finite-dimensional) vector space $V$ over $\mathbb{F}$ such that $\dim(V/U) = 1$. In the boundary case $\dim V = 1$, the hypothesis $\dim(V/U) = 1$ forces $U = \{0_V\}$ (otherwise $U = V$ by [[Proof of Monotonicity of Subspace Dimension]] and $\dim V = 1$, which would yield $\dim(V/V) = 0 \neq 1$), and any nonzero functional constructed below has $\operatorname{null} \varphi = \{0_V\}$.

### Construction of $\varphi$ via the Linear Map Lemma
Because $V/U$ is finite-dimensional with $\dim(V/U) = 1$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]] guarantee that $V/U$ possesses a basis of length $1$. By definition of $V/U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]), every element of $V/U$ has the form $v + U$ for some $v \in V$, so there exists $v_0 \in V$ such that $(v_0 + U)$ is a basis of $V/U$.

Applying [[Proof of the Linear Map Lemma]] to the $1$-dimensional domain $V/U$ with basis $(v_0 + U)$ and the target vector $1_{\mathbb{F}} \in \mathbb{F}$ yields a unique linear map $\psi \in \mathcal{L}(V/U, \mathbb{F})$ satisfying:
$$
\begin{gather}
\psi(v_0 + U) = 1_{\mathbb{F}} \tag{6}
\end{gather}
$$
Verify that $\operatorname{null} \psi = \{0_{V/U}\}$: let $x \in \operatorname{null} \psi$ be arbitrary. Because $(v_0 + U)$ spans $V/U$, there exists $c \in \mathbb{F}$ such that $x = c(v_0 + U)$. By homogeneity of $\psi$ and step 6:
$$
\begin{gather}
0_{\mathbb{F}} = \psi(x) = \psi\big(c(v_0 + U)\big) = c \psi(v_0 + U) = c 1_{\mathbb{F}} = c \tag{7}
\end{gather}
$$
Step 7 forces $c = 0_{\mathbb{F}}$ and hence $x = 0_{\mathbb{F}}(v_0 + U) = 0_{V/U}$ (Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]]). Because $0_{V/U} \in \operatorname{null} \psi$ by [[Proof that the Null Space Is a Subspace]] and [[Proof of the Subspace Criterion]], this proves $\operatorname{null} \psi = \{0_{V/U}\}$.

Let $\pi \in \mathcal{L}(V, V/U)$ be the quotient map $\pi(v) := v + U$ (verified linear in [[Proof of Dimension of a Quotient Space]]), and define the composite map:
$$
\begin{gather}
\varphi := \psi \circ \pi : V \to \mathbb{F} \tag{8}
\end{gather}
$$
Because composition of linear maps is linear ([[Chapter 1 - Vector Space of Linear Maps]]), step 8 gives $\varphi \in \mathcal{L}(V, \mathbb{F})$.

### Verification of $\operatorname{null} \varphi = U$
Let $v \in V$ be arbitrary. Using step 8, $\operatorname{null} \psi = \{0_{V/U}\}$, $0_{V/U} = 0_V + U$ ([[Proof of Vector Space Structure of the Quotient Space]]), and [[Proof of Equality and Disjointness Criterion for Translates]] yields the chain of equivalences:
$$
\begin{align}
v \in \operatorname{null} \varphi &\iff \varphi(v) = 0_{\mathbb{F}} \\[2mm]
&\iff \psi(\pi(v)) = 0_{\mathbb{F}} \\[2mm]
&\iff \pi(v) \in \operatorname{null} \psi = \{0_{V/U}\} \\[2mm]
&\iff v + U = 0_V + U \\[2mm]
&\iff v - 0_V \in U \\[2mm]
&\iff v \in U \tag{9}
\end{align}
$$
Step 9 proves $\operatorname{null} \varphi = U$ (note also that $\varphi(v_0) = \psi(v_0 + U) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ by step 6, confirming $\varphi \neq 0_{\mathcal{L}(V, \mathbb{F})}$). No finite-dimensionality hypothesis on $V$ or $U$ was used.
$$\textbf{Q.E.D.}$$
