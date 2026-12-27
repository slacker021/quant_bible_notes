---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $v_1, \dots, v_n$ be a basis of $V$ ($n := \dim V \ge 0$), and let $\varphi_1, \dots, \varphi_n \in V' = \mathcal{L}(V, \mathbb{F})$ denote the [[Chapter 6 - Duality|dual basis]] of $v_1, \dots, v_n$, which is well-defined by the [[Proof of the Linear Map Lemma|Linear Map Lemma]], where $\varphi_j(v_k) = 1_{\mathbb{F}}$ for $k = j$ and $\varphi_j(v_k) = 0_{\mathbb{F}}$ for $k \neq j$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over]] $\mathbb{F}$ with standard basis $e_1, e_2$ and dual basis $\varphi_1, \varphi_2$ ($\varphi_j(x_1, x_2) = x_j$)—where $\varphi_1, \varphi_2$ is linearly independent and spans $(\mathbb{F}^2)'$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
Assume that $n = \dim V = 0$. By [[Proof of Invariance of Basis Length|invariance of basis length]], the given basis of $V$ has length $0$ and is therefore the empty list $()$; hence [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] yields $V = \operatorname{span}(()) = \{0_V\}$, whose dual basis is by definition the empty list $()$ in $V'$. By [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]], $V'$ is finite-dimensional with $\dim V' = \dim V = 0$, so [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] guarantee that $V'$ admits a basis of length $0$—necessarily the empty list $()$. Thus the dual basis $()$ is a basis of $V'$.

---
### General Case ($n \ge 1$): Linear Independence and Full-Dimension Basis Completion
Assume henceforth that $n \ge 1$. To prove that $\varphi_1, \dots, \varphi_n$ is [[Chapter 1 - Span and Linear Independence|linearly independent]] in $V'$, suppose $a_1, \dots, a_n \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 \varphi_1 + \cdots + a_n \varphi_n = 0_{V'} \tag{1}
\end{gather}
$$
Fix an arbitrary index $k \in \{1, \dots, n\}$. Evaluating both sides of step 1 at the basis vector $v_k \in V$ and using [[Chapter 1 - Vector Space of Linear Maps|pointwise addition and scalar multiplication]] in the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space]] $V'$ together with $\varphi_j(v_k) = 1_{\mathbb{F}}$ for $j = k$ and $\varphi_j(v_k) = 0_{\mathbb{F}}$ for $j \neq k$ yields:
$$
\begin{gather}
0_{\mathbb{F}} = 0_{V'}(v_k) = (a_1 \varphi_1 + \cdots + a_n \varphi_n)(v_k) = \sum_{j=1}^n a_j \varphi_j(v_k) = a_k \cdot 1_{\mathbb{F}} + \sum_{\substack{1 \le j \le n \\ j \neq k}} a_j \cdot 0_{\mathbb{F}} = a_k \tag{2}
\end{gather}
$$
Because step 2 holds for every $k \in \{1, \dots, n\}$, $a_1 = \cdots = a_n = 0_{\mathbb{F}}$. Thus $\varphi_1, \dots, \varphi_n$ is linearly independent in $V'$.

By [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]], $V'$ is finite-dimensional with $\dim V' = \dim V = n$. Because $\varphi_1, \dots, \varphi_n$ is a linearly independent list in $V'$ of length $n = \dim V'$, the fact that [[Proof that a Linearly Independent List of Full Dimension is a Basis|a linearly independent list of full dimension is a basis]] concludes that $\varphi_1, \dots, \varphi_n$ is a basis of $V'$. (Equivalently, [[Proof of Coordinate Extraction and Dual-Basis Expansion|dual-basis expansion]] shows directly that $\varphi_1, \dots, \varphi_n$ spans $V'$, yielding a [[Chapter 2 - Bases|basis]] of $V'$.)
$$\textbf{Q.E.D.}$$