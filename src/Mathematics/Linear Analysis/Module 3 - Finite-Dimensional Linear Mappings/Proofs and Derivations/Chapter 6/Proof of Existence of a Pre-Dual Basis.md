---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $\varphi_1, \dots, \varphi_n$ be a basis of the dual space $V' = \mathcal{L}(V, \mathbb{F})$ ([[Chapter 6 - Duality]]), where $n := \dim V' = \dim V \ge 0$ by Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]]. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $\varphi_1(x_1, x_2) := x_1 + x_2$ and $\varphi_2(x_1, x_2) := x_2$—where $\varphi_1, \varphi_2$ is a basis of $(\mathbb{F}^2)'$ and $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (-1_{\mathbb{F}}, 1_{\mathbb{F}})$ form a basis of $\mathbb{F}^2$ satisfying $\varphi_j(v_k) = \delta_{j, k}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
Suppose $n = 0$. Then $\dim V = \dim V' = 0$, so [[Proof of Uniqueness of Basis Classification]] gives $V = \{0_V\}$ and $V' = \{0_{V'}\}$. The given basis of $V'$ is the empty list $()$, and the empty list $()$ is a basis of $V$ whose dual basis is vacuously the empty list $()$.

---
### Construction and Invertibility of the Evaluation Map $\Gamma$ ($n \ge 1$)
Assume henceforth that $n \ge 1$. Define $\Gamma : V \to \mathbb{F}^n$ by:
$$
\begin{gather}
\Gamma(v) := \big(\varphi_1(v), \dots, \varphi_n(v)\big) \qquad \text{for every } v \in V \tag{1}
\end{gather}
$$
1. **Linearity of $\Gamma$:** Let $u, v \in V$ and $\lambda \in \mathbb{F}$ be arbitrary. Using linearity of each $\varphi_j \in \mathcal{L}(V, \mathbb{F})$ ([[Chapter 1 - Vector Space of Linear Maps]]) and componentwise operations in $\mathbb{F}^n$ ([[Proof of Algebraic Properties of Fn]]) yields:
$$
\begin{align}
\Gamma(u + v) &= \big(\varphi_1(u + v), \dots, \varphi_n(u + v)\big) = \big(\varphi_1(u) + \varphi_1(v), \dots, \varphi_n(u) + \varphi_n(v)\big) = \Gamma(u) + \Gamma(v) \tag{2} \\[2mm]
\Gamma(\lambda v) &= \big(\varphi_1(\lambda v), \dots, \varphi_n(\lambda v)\big) = \big(\lambda\varphi_1(v), \dots, \lambda\varphi_n(v)\big) = \lambda \Gamma(v) \tag{3}
\end{align}
$$
   Step 2 and step 3 establish $\Gamma \in \mathcal{L}(V, \mathbb{F}^n)$.
2. **Injectivity of $\Gamma$:** Suppose $v \in \operatorname{null} \Gamma$, so $\Gamma(v) = 0_{\mathbb{F}^n} = (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}})$, meaning $\varphi_j(v) = 0_{\mathbb{F}}$ for every $j \in \{1, \dots, n\}$. Let $\psi \in V'$ be arbitrary. Because $\varphi_1, \dots, \varphi_n$ spans $V'$, there exist scalars $c_1, \dots, c_n \in \mathbb{F}$ such that $\psi = \sum_{j=1}^n c_j \varphi_j$. Evaluating at $v$ gives:
$$
\begin{gather}
\psi(v) = \left(\sum_{j=1}^n c_j \varphi_j\right)(v) = \sum_{j=1}^n c_j \varphi_j(v) = \sum_{j=1}^n c_j \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}} \tag{4}
\end{gather}
$$
   If $v \neq 0_V$, then Proposition 1 of [[Proof of Separation by Linear Functionals and Null-Space Proportionality]] would produce $\psi \in V'$ satisfying $\psi(v) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting step 4. Therefore $v = 0_V$, proving $\operatorname{null} \Gamma = \{0_V\}$. By [[Proof of Null-Space Criterion for Injectivity]], $\Gamma$ is injective.
3. **Invertibility of $\Gamma$:** By [[Proof of Algebraic Properties of Fn]] and [[Proof of Invariance of Basis Length]], $\mathbb{F}^n$ is finite-dimensional with $\dim \mathbb{F}^n = n = \dim V$. Because $\Gamma \in \mathcal{L}(V, \mathbb{F}^n)$ is injective between finite-dimensional spaces of equal dimension, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] certifies that $\Gamma$ is invertible, with unique inverse $\Gamma^{-1} \in \mathcal{L}(\mathbb{F}^n, V)$ ([[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]).

---
### Construction and Verification of the Pre-Dual Basis
Let $e_1, \dots, e_n$ denote the standard basis of $\mathbb{F}^n$ ([[Proof of Algebraic Properties of Fn]]), where $e_k$ has $1_{\mathbb{F}}$ in entry $k$ and $0_{\mathbb{F}}$ in all other entries. Define vectors $v_1, \dots, v_n \in V$ by:
$$
\begin{gather}
v_k := \Gamma^{-1}(e_k) \qquad \text{for each } k \in \{1, \dots, n\} \tag{5}
\end{gather}
$$
Because $\Gamma^{-1} \in \mathcal{L}(\mathbb{F}^n, V)$ is invertible, [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]] ensures that $\Gamma^{-1}$ is both injective and surjective ($\operatorname{range} \Gamma^{-1} = V$). Applying Propositions 1 and 2 of [[Proof of Image Preservation of Linear Independence and Spanning Lists]] to $\Gamma^{-1}$ and the basis $e_1, \dots, e_n$ of $\mathbb{F}^n$ proves that $v_1, \dots, v_n$ is linearly independent and spans $V$; hence $v_1, \dots, v_n$ is a basis of $V$ ([[Chapter 2 - Bases]]).

Finally, for every $k \in \{1, \dots, n\}$, applying $\Gamma$ to step 5 and using $\Gamma \circ \Gamma^{-1} = I_{\mathbb{F}^n}$ yields:
$$
\begin{gather}
\big(\varphi_1(v_k), \dots, \varphi_n(v_k)\big) = \Gamma(v_k) = \Gamma\big(\Gamma^{-1}(e_k)\big) = e_k \tag{6}
\end{gather}
$$
Comparing the $j$-th coordinate on both sides of step 6 for each $j \in \{1, \dots, n\}$ establishes:
$$
\begin{gather}
\varphi_j(v_k) = \begin{cases} 1_{\mathbb{F}} & \text{if } k = j, \\ 0_{\mathbb{F}} & \text{if } k \neq j. \end{cases} \tag{7}
\end{gather}
$$
Step 7 confirms that $\varphi_1, \dots, \varphi_n$ is the dual basis of the basis $v_1, \dots, v_n$ of $V$ ([[Chapter 6 - Duality]]).
$$\textbf{Q.E.D.}$$