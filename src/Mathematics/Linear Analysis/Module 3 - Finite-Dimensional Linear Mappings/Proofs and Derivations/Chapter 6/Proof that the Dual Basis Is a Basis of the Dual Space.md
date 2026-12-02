---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $v_1, \dots, v_n$ be a basis of $V$ ($n := \dim V \ge 0$), and let $\varphi_1, \dots, \varphi_n \in V' = \mathcal{L}(V, \mathbb{F})$ denote the dual basis of $v_1, \dots, v_n$ ([[Chapter 6 - Duality]], well-defined by [[Proof of the Linear Map Lemma]]), where $\varphi_j(v_k) = 1_{\mathbb{F}}$ for $k = j$ and $\varphi_j(v_k) = 0_{\mathbb{F}}$ for $k \neq j$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with standard basis $e_1, e_2$ and dual basis $\varphi_1, \varphi_2$ ($\varphi_j(x_1, x_2) = x_j$)—where $\varphi_1, \varphi_2$ is linearly independent and spans $(\mathbb{F}^2)'$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
Assume that $n = \dim V = 0$. By [[Proof of Uniqueness of Basis Classification]], $V = \{0_V\}$ and the sole basis of $V$ is the empty list $()$, whose dual basis is the empty list $()$ in $V'$. By Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], $V'$ is finite-dimensional with $\dim V' = \dim V = 0$, so [[Proof of Uniqueness of Basis Classification]] gives $V' = \{0_{V'}\}$, and the empty list $()$ is a basis of $V'$.

---
### General Case ($n \ge 1$): Linear Independence and Full-Dimension Basis Completion
Assume henceforth that $n \ge 1$. To prove that $\varphi_1, \dots, \varphi_n$ is linearly independent in $V'$ ([[Chapter 1 - Span and Linear Independence]]), suppose $a_1, \dots, a_n \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 \varphi_1 + \cdots + a_n \varphi_n = 0_{V'} \tag{1}
\end{gather}
$$
Fix an arbitrary index $k \in \{1, \dots, n\}$. Evaluating both sides of step 1 at the basis vector $v_k \in V$ and using pointwise addition and scalar multiplication in $V'$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Proof of Vector Space Structure of the Space of Linear Maps]]) together with $\varphi_j(v_k) = 1_{\mathbb{F}}$ for $j = k$ and $\varphi_j(v_k) = 0_{\mathbb{F}}$ for $j \neq k$ yields:
$$
\begin{gather}
0_{\mathbb{F}} = 0_{V'}(v_k) = (a_1 \varphi_1 + \cdots + a_n \varphi_n)(v_k) = \sum_{j=1}^n a_j \varphi_j(v_k) = a_k \cdot 1_{\mathbb{F}} + \sum_{\substack{1 \le j \le n \\ j \neq k}} a_j \cdot 0_{\mathbb{F}} = a_k \tag{2}
\end{gather}
$$
Because step 2 holds for every $k \in \{1, \dots, n\}$, $a_1 = \cdots = a_n = 0_{\mathbb{F}}$. Thus $\varphi_1, \dots, \varphi_n$ is linearly independent in $V'$.

By Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], $V'$ is finite-dimensional with $\dim V' = \dim V = n$. Because $\varphi_1, \dots, \varphi_n$ is a linearly independent list in $V'$ of length $n = \dim V'$, [[Proof that a Linearly Independent List of Full Dimension is a Basis]] concludes that $\varphi_1, \dots, \varphi_n$ is a basis of $V'$. (Equivalently, Proposition 2 of [[Proof of Coordinate Extraction and Dual-Basis Expansion]] shows directly that $\varphi_1, \dots, \varphi_n$ spans $V'$, yielding a basis of $V'$ by definition in [[Chapter 2 - Bases]].)
$$\textbf{Q.E.D.}$$