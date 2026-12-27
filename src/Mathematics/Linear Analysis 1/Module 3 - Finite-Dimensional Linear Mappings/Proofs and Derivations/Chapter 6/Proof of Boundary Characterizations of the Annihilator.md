---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $U$ be a subspace of $V$. Since [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], $U$ is finite-dimensional; by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension formula for the dual space]], $V'$ is finite-dimensional with $\dim V' = \dim V$; and since [[Proof that the Annihilator Is a Subspace|the annihilator is a subspace]], $U^0$ is a subspace of $V'$ (hence finite-dimensional). Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$—where $U = \mathbb{F}^2$ gives $U^0 = \{0_{V'}\}$, $U = \{0_{\mathbb{F}^2}\}$ gives $U^0 = (\mathbb{F}^2)'$, and $W = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$ satisfies $\{0_{V'}\} \subsetneq W^0 = \operatorname{span}(\varphi_2) \subsetneq (\mathbb{F}^2)'$ for $\varphi_2(x_1, x_2) := x_2$—supplies an explicit non-degenerate witness illustrating both boundary characterizations simultaneously. Note also that for any finite-dimensional vector space $X$ over $\mathbb{F}$, $X = \{0_X\} \iff \dim X = 0$: if $X = \{0_X\}$, then its [[Proof of Uniqueness of Basis Classification|unique basis]] is $()$ of length $0$, giving $\dim X = 0$; conversely, if $\dim X = 0$, then a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] of $X$ has length $0$ by [[Proof of Invariance of Basis Length|invariance of basis length]], forcing it to be $()$, so $X = \operatorname{span}(()) = \{0_X\}$ since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]].

---
### Boundary Case ($V = \{0_V\}$)
Suppose $V = \{0_V\}$. Because $U$ is a subspace of $V$, $U = \{0_V\} = V$, while [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension formula for the dual space]] gives $\dim V' = \dim V = 0$ and hence $V' = \{0_{V'}\}$ (by the zero-dimensional space characterization above). Consequently $U^0 = \{0_{V'}\} = V'$, so both equivalences $U^0 = \{0_{V'}\} \iff U = V$ and $U^0 = V' \iff U = \{0_V\}$ hold simultaneously.

---
### Verification of Part (a) ($U^0 = \{0_{V'}\} \iff U = V$)
Because $U^0$ is a finite-dimensional subspace of $V'$ and $U$ is a subspace of the finite-dimensional space $V$, combining the zero-dimensional space characterization established above, the [[Proof of Dimension of the Annihilator|dimension of the annihilator]], and the [[Proof that a Subspace of Full Dimension Equals the Ambient Space|full-dimension subspace criterion]] yields the chain of equivalences:
$$
\begin{align}
U^0 = \{0_{V'}\} &\iff \dim U^0 = 0 \tag{1} \\[2mm]
&\iff \dim V - \dim U = 0 \tag{2} \\[2mm]
&\iff \dim U = \dim V \tag{3} \\[2mm]
&\iff U = V \tag{4}
\end{align}
$$
Here step 1 follows from the zero-dimensional space characterization established above, step 2 follows from the [[Proof of Dimension of the Annihilator|dimension of the annihilator]], step 3 rearranges the equality of nonnegative integers, and step 4 follows from the [[Proof that a Subspace of Full Dimension Equals the Ambient Space|full-dimension subspace criterion]] (and reflexivity of dimension equality for the backward implication). Thus $U^0 = \{0_{V'}\}$ if and only if $U = V$.

---
### Verification of Part (b) ($U^0 = V' \iff U = \{0_V\}$)
Because $U^0$ is a subspace of the finite-dimensional space $V'$, combining the [[Proof that a Subspace of Full Dimension Equals the Ambient Space|full-dimension subspace criterion]], the [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dimension of the dual space]], the [[Proof of Dimension of the Annihilator|dimension of the annihilator]], and the zero-dimensional space characterization established above yields:
$$
\begin{align}
U^0 = V' &\iff \dim U^0 = \dim V' \tag{5} \\[2mm]
&\iff \dim U^0 = \dim V \tag{6} \\[2mm]
&\iff \dim V - \dim U = \dim V \tag{7} \\[2mm]
&\iff \dim U = 0 \tag{8} \\[2mm]
&\iff U = \{0_V\} \tag{9}
\end{align}
$$
Here step 5 follows from the [[Proof that a Subspace of Full Dimension Equals the Ambient Space|full-dimension subspace criterion]] (and reflexivity of dimension equality for the forward implication), step 6 uses $\dim V' = \dim V$ from the [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dimension of the dual space]], step 7 uses the [[Proof of Dimension of the Annihilator|dimension of the annihilator]], step 8 cancels $\dim V$, and step 9 uses the zero-dimensional space characterization established above for the finite-dimensional space $U$. Thus $U^0 = V'$ if and only if $U = \{0_V\}$.
$$\textbf{Q.E.D.}$$