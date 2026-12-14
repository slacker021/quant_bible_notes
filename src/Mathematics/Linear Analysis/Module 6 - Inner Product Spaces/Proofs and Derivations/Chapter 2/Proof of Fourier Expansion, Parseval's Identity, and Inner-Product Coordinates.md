---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the norm $\|w\| := \sqrt{\langle w, w \rangle}$, let $e_1, \dots, e_n$ ($n \ge 0$) be an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$ (forcing $V$ to be finite-dimensional with $\dim V = n$ by [[Proof of Invariance of Basis Length|invariance of basis length]]), and let $u, v \in V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (by the [[Proof of Algebraic Properties of Fn|algebraic properties of $\mathbb{F}^n$]]) with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], orthonormal basis $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}), e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, $u = (1_{\mathbb{F}}, 1_{\mathbb{F}})$, and $v = (1_{\mathbb{F}}, 0_{\mathbb{F}})$—where $\langle u, e_1 \rangle = \langle u, e_2 \rangle = 1_{\mathbb{F}}$, $\langle v, e_1 \rangle = 1_{\mathbb{F}}$, $\langle v, e_2 \rangle = 0_{\mathbb{F}}$, $v = 1_{\mathbb{F}} e_1 + 0_{\mathbb{F}} e_2$, $\|v\|^2 = 1 = 1^2 + 0^2$, and $\langle u, v \rangle = 1_{\mathbb{F}} = 1_{\mathbb{F}}\overline{1_{\mathbb{F}}} + 1_{\mathbb{F}}\overline{0_{\mathbb{F}}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$, $n = 0$)
When $n = \dim V = 0$, the orthonormal basis of $V$ is the empty list $()$, and [[Proof that Span is the Smallest Containing Subspace|the span characterization]] yields $V = \operatorname{span}(()) = \{0_V\}$, forcing $u = v = 0_V$. In part (a), the empty sum in $V$ equals $0_V = v$. In part (b), [[Proof of Elementary Properties of the Induced Norm|elementary properties of the induced norm]] give $\|0_V\|^2 = 0$, matching the empty scalar sum. In part (c), [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]] gives $\langle 0_V, 0_V \rangle = 0_{\mathbb{F}}$, matching the empty scalar sum in $\mathbb{F}$. Thus all three identities hold when $\dim V = 0$. Assume henceforth that $n \ge 1$.

---
### Part (a): Fourier Expansion in an Orthonormal Basis
Because $e_1, \dots, e_n$ is a basis of $V$, [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]] guarantees unique scalars $a_1, \dots, a_n \in \mathbb{F}$ such that:
$$
\begin{gather}
v = \sum_{j=1}^n a_j e_j. \tag{1}
\end{gather}
$$
Fix an arbitrary index $k \in \{1, \dots, n\}$. Taking the inner product of step 1 with $e_k$ in the second slot and applying [[Chapter 1 - Inner Products and Norms|additivity]] and [[Proof of Elementary Algebraic Properties of an Inner Product|homogeneity in the first slot]] together with orthonormality ($\langle e_j, e_k \rangle = 1$ if $j = k$, and $\langle e_j, e_k \rangle = 0_{\mathbb{F}}$ if $j \neq k$) yields:
$$
\begin{gather}
\langle v, e_k \rangle = \left\langle \sum_{j=1}^n a_j e_j, \, e_k \right\rangle = \sum_{j=1}^n a_j \langle e_j, e_k \rangle = a_k \cdot 1_{\mathbb{F}} = a_k. \tag{2}
\end{gather}
$$
Substituting $a_k = \langle v, e_k \rangle$ from step 2 back into step 1 establishes the Fourier expansion:
$$
\begin{gather}
v = \sum_{k=1}^n \langle v, e_k \rangle e_k. \tag{3}
\end{gather}
$$

---
### Part (b): Parseval's Identity
Because $e_1, \dots, e_n$ is an orthonormal list in $V$, applying the [[Proof of Norm Characterization of Orthonormal Lists|norm characterization of orthonormal lists]] to the expansion in step 3 yields Parseval's identity:
$$
\begin{gather}
\|v\|^2 = \left\| \sum_{k=1}^n \langle v, e_k \rangle e_k \right\|^2 = \sum_{k=1}^n |\langle v, e_k \rangle|^2. \tag{4}
\end{gather}
$$

---
### Part (c): Inner-Product Coordinates
Substituting the expansion of $v$ from step 3 into the second slot of $\langle u, v \rangle$ and applying additivity and conjugate homogeneity in the second slot (parts (d)–(e) of [[Proof of Elementary Algebraic Properties of an Inner Product|the elementary algebraic properties of an inner product]]) yields:
$$
\begin{align}
\langle u, v \rangle &= \left\langle u, \, \sum_{k=1}^n \langle v, e_k \rangle e_k \right\rangle \\[2mm]
&= \sum_{k=1}^n \overline{\langle v, e_k \rangle} \langle u, e_k \rangle \\[2mm]
&= \sum_{k=1}^n \langle u, e_k \rangle \overline{\langle v, e_k \rangle}. \tag{5}
\end{align}
$$
Steps 3, 4, and 5 establish all three claims.
$$\textbf{Q.E.D.}$$