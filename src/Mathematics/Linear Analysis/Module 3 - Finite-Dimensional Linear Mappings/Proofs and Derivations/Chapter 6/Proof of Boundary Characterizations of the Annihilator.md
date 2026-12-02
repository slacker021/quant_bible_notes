---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $U$ be a subspace of $V$. By [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], $U$ is finite-dimensional; by Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], $V'$ is finite-dimensional with $\dim V' = \dim V$; and by [[Proof that the Annihilator Is a Subspace]], $U^0$ is a subspace of $V'$ (hence finite-dimensional). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]])—where $U = \mathbb{F}^2$ gives $U^0 = \{0_{V'}\}$, $U = \{0_{\mathbb{F}^2}\}$ gives $U^0 = (\mathbb{F}^2)'$, and $W = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$ satisfies $\{0_{V'}\} \subsetneq W^0 = \operatorname{span}(\varphi_2) \subsetneq (\mathbb{F}^2)'$—supplies an explicit non-degenerate witness illustrating both boundary characterizations simultaneously.

---
### Boundary Case ($V = \{0_V\}$)
Suppose $V = \{0_V\}$. Because $U$ is a subspace of $V$, $U = \{0_V\} = V$, while Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] gives $\dim V' = \dim V = 0$ and hence $V' = \{0_{V'}\}$ ([[Proof of Uniqueness of Basis Classification]]). Consequently $U^0 = \{0_{V'}\} = V'$, so both equivalences $U^0 = \{0_{V'}\} \iff U = V$ and $U^0 = V' \iff U = \{0_V\}$ hold simultaneously.

---
### Verification of Part (a) ($U^0 = \{0_{V'}\} \iff U = V$)
Because $U^0$ is a finite-dimensional subspace of $V'$ and $U$ is a subspace of the finite-dimensional space $V$, applying [[Proof of Uniqueness of Basis Classification]], [[Proof of Dimension of the Annihilator]], and [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] yields the chain of equivalences:
$$
\begin{align}
U^0 = \{0_{V'}\} &\iff \dim U^0 = 0 \tag{1} \\[2mm]
&\iff \dim V - \dim U = 0 \tag{2} \\[2mm]
&\iff \dim U = \dim V \tag{3} \\[2mm]
&\iff U = V \tag{4}
\end{align}
$$
Here step 1 follows from [[Proof of Uniqueness of Basis Classification]], step 2 follows from [[Proof of Dimension of the Annihilator]], step 3 rearranges the equality of nonnegative integers, and step 4 follows from [[Proof that a Subspace of Full Dimension Equals the Ambient Space]]. Thus $U^0 = \{0_{V'}\}$ if and only if $U = V$.

---
### Verification of Part (b) ($U^0 = V' \iff U = \{0_V\}$)
Because $U^0$ is a subspace of the finite-dimensional space $V'$, applying [[Proof that a Subspace of Full Dimension Equals the Ambient Space]], Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], [[Proof of Dimension of the Annihilator]], and [[Proof of Uniqueness of Basis Classification]] yields:
$$
\begin{align}
U^0 = V' &\iff \dim U^0 = \dim V' \tag{5} \\[2mm]
&\iff \dim U^0 = \dim V \tag{6} \\[2mm]
&\iff \dim V - \dim U = \dim V \tag{7} \\[2mm]
&\iff \dim U = 0 \tag{8} \\[2mm]
&\iff U = \{0_V\} \tag{9}
\end{align}
$$
Here step 5 follows from [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] (and reflexivity of dimension equality for the forward implication), step 6 uses $\dim V' = \dim V$ from Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], step 7 uses [[Proof of Dimension of the Annihilator]], step 8 cancels $\dim V$, and step 9 uses [[Proof of Uniqueness of Basis Classification]] for the finite-dimensional space $U$. Thus $U^0 = V'$ if and only if $U = \{0_V\}$.
$$\textbf{Q.E.D.}$$