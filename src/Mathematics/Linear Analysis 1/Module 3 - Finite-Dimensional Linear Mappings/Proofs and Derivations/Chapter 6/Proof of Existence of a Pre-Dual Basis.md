---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $\varphi_1, \dots, \varphi_n$ be a basis of the [[Chapter 6 - Duality|dual space]] $V' = \mathcal{L}(V, \mathbb{F})$, where $n := \dim V' = \dim V \ge 0$ by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]]. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $\varphi_1(x_1, x_2) := x_1 + x_2$ and $\varphi_2(x_1, x_2) := x_2$—where $\varphi_1, \varphi_2$ is a basis of $(\mathbb{F}^2)'$ and $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (-1_{\mathbb{F}}, 1_{\mathbb{F}})$ form a basis of $\mathbb{F}^2$ satisfying $\varphi_j(v_k) = \delta_{j, k}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
Suppose $n = 0$. Then $\dim V = \dim V' = 0$, so $V$ and $V'$ each admit the empty list $()$ as a basis of length $0$, yielding $V = \operatorname{span}(()) = \{0_V\}$ and $V' = \operatorname{span}(()) = \{0_{V'}\}$. By [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], the empty list $()$ is the unique basis of $V$, and by [[Chapter 6 - Duality|definition]] its dual basis is the empty list $()$, matching the given basis $()$ of $V'$.

---
### Construction and Invertibility of the Evaluation Map $\Gamma$ ($n \ge 1$)
Assume henceforth that $n \ge 1$. Define $\Gamma : V \to \mathbb{F}^n$ by:
$$
\begin{gather}
\Gamma(v) := \big(\varphi_1(v), \dots, \varphi_n(v)\big) \qquad \text{for every } v \in V \tag{1}
\end{gather}
$$
1. **Linearity of $\Gamma$:** Let $u, v \in V$ and $\lambda \in \mathbb{F}$ be arbitrary. Using [[Chapter 1 - Vector Space of Linear Maps|linearity]] of each $\varphi_j \in \mathcal{L}(V, \mathbb{F})$ and [[Proof of Algebraic Properties of Fn|componentwise operations]] in $\mathbb{F}^n$ yields:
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
   If $v \neq 0_V$, then [[Proof of Separation by Linear Functionals and Null-Space Proportionality|separation by linear functionals]] would produce $\psi \in V'$ satisfying $\psi(v) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting step 4. Therefore $v = 0_V$, proving $\operatorname{null} \Gamma = \{0_V\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\Gamma$ is injective.
3. **Invertibility of $\Gamma$:** Because the [[Chapter 2 - Bases|standard basis]] $e_1, \dots, e_n$ of $\mathbb{F}^n$ has length $n$, [[Proof of Invariance of Basis Length|invariance of basis length]] ensures that $\mathbb{F}^n$ is finite-dimensional with $\dim \mathbb{F}^n = n = \dim V$. Because $\Gamma \in \mathcal{L}(V, \mathbb{F}^n)$ is injective between finite-dimensional spaces of equal dimension, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|injectivity implies invertibility on equidimensional spaces]], giving a [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]] $\Gamma^{-1} \in \mathcal{L}(\mathbb{F}^n, V)$.

---
### Construction and Verification of the Pre-Dual Basis
Let $e_1, \dots, e_n$ denote the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^n$, where $e_k$ has $1_{\mathbb{F}}$ in entry $k$ and $0_{\mathbb{F}}$ in all other entries. Define vectors $v_1, \dots, v_n \in V$ by:
$$
\begin{gather}
v_k := \Gamma^{-1}(e_k) \qquad \text{for each } k \in \{1, \dots, n\} \tag{5}
\end{gather}
$$
Because $\Gamma^{-1} \in \mathcal{L}(\mathbb{F}^n, V)$ is invertible, [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertibility implies bijectivity]], so $\Gamma^{-1}$ is both injective and surjective ($\operatorname{range} \Gamma^{-1} = V$). [[Proof of Image Preservation of Linear Independence and Spanning Lists|Image preservation of linear independence and spanning lists]] under $\Gamma^{-1}$ applied to the basis $e_1, \dots, e_n$ of $\mathbb{F}^n$ proves that $v_1, \dots, v_n$ is linearly independent and spans $V$; hence $v_1, \dots, v_n$ is a [[Chapter 2 - Bases|basis]] of $V$.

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
Step 7 confirms that $\varphi_1, \dots, \varphi_n$ is the [[Chapter 6 - Duality|dual basis]] of the basis $v_1, \dots, v_n$ of $V$, establishing existence.

---
### Uniqueness
To establish uniqueness, suppose $w_1, \dots, w_n$ is any basis of $V$ whose dual basis is $\varphi_1, \dots, \varphi_n$ (noting that every basis of $V$ has length $\dim V = n$ by [[Proof of Invariance of Basis Length|invariance of basis length]]). By the [[Chapter 6 - Duality|definition of the dual basis]], $\varphi_j(w_k) = \delta_{j, k}$ for all $j, k \in \{1, \dots, n\}$. Evaluating step 1 at each $w_k$ therefore gives $\Gamma(w_k) = (\varphi_1(w_k), \dots, \varphi_n(w_k)) = e_k$. Applying $\Gamma^{-1}$ to both sides and using $\Gamma^{-1} \circ \Gamma = I_V$ yields:
$$
\begin{gather}
w_k = I_V(w_k) = \Gamma^{-1}\big(\Gamma(w_k)\big) = \Gamma^{-1}(e_k) = v_k \qquad \text{for every } k \in \{1, \dots, n\} \tag{8}
\end{gather}
$$
Step 8 confirms that $(w_1, \dots, w_n) = (v_1, \dots, v_n)$, so $v_1, \dots, v_n$ is the unique basis of $V$ whose dual basis is $\varphi_1, \dots, \varphi_n$.
$$\textbf{Q.E.D.}$$