---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \ge 0$ be a nonnegative integer, let $v_1, \dots, v_m \in V$ in Proposition 1, and let $\varphi_1, \dots, \varphi_m \in V' = \mathcal{L}(V, \mathbb{F})$ be [[Chapter 6 - Duality|linear functionals]] in Proposition 2. By convention, $\mathbb{F}^0 = \{()\}$ is the $0$-dimensional space consisting of the empty tuple, and for $m \ge 1$, $e_1, \dots, e_m$ denotes the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^m$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with $m = 2$, $v_1 = e_1$, $v_2 = e_2$ and dual basis $\varphi_1, \varphi_2$ ($\varphi_j(x_1, x_2) := x_j$)—where $\Gamma_V : (\mathbb{F}^2)' \to \mathbb{F}^2$ and $\Gamma_{V'} : \mathbb{F}^2 \to \mathbb{F}^2$ are both injective and surjective—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Case ($m = 0$)
Suppose $m = 0$, so $v_1, \dots, v_m$ is the empty list $()$ in $V$, $\mathbb{F}^0 = \{()\}$, and $\Gamma_V : V' \to \{()\}$ is the unique zero map $\Gamma_V(\varphi) := ()$ for all $\varphi \in V'$, which is linear with $\operatorname{null} \Gamma_V = V'$ and $\operatorname{range} \Gamma_V = \{()\} = \mathbb{F}^0$.
- **Part (a):** By the [[Proof that Span is the Smallest Containing Subspace|smallest-subspace characterization of span]] and [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], the empty list spans $V$ if and only if $V = \{0_V\}$, which holds if and only if $V' = \{0_{V'}\}$ by Proposition 2 of the [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dichotomy of linear functionals and dimension of the dual space]], which holds if and only if $\operatorname{null} \Gamma_V = \{0_{V'}\}$, that is, $\Gamma_V$ is [[Proof of Null-Space Criterion for Injectivity|injective]].
- **Part (b):** The empty list is vacuously [[Chapter 1 - Span and Linear Independence|linearly independent]] in $V$, and $\Gamma_V$ is surjective onto $\{()\} = \mathbb{F}^0$.

### General Case ($m \ge 1$): Linearity and Null Space of $\Gamma_V$
Define $\Gamma_V : V' \to \mathbb{F}^m$ by $\Gamma_V(\varphi) := (\varphi(v_1), \dots, \varphi(v_m))$. For arbitrary $\varphi, \psi \in V'$ and $\lambda \in \mathbb{F}$, pointwise operations in $V'$ and componentwise operations in $\mathbb{F}^m$ give:
$$
\begin{align}
\Gamma_V(\varphi + \psi) &= \big((\varphi + \psi)(v_1), \dots, (\varphi + \psi)(v_m)\big) = \Gamma_V(\varphi) + \Gamma_V(\psi) \tag{1} \\[2mm]
\Gamma_V(\lambda \varphi) &= \big((\lambda \varphi)(v_1), \dots, (\lambda \varphi)(v_m)\big) = \lambda \Gamma_V(\varphi) \tag{2}
\end{align}
$$
Step 1 and step 2 verify $\Gamma_V \in \mathcal{L}(V', \mathbb{F}^m)$. Set $U := \operatorname{span}(v_1, \dots, v_m)$, which is a [[Proof that Span is the Smallest Containing Subspace|subspace]] of $V$. If $\varphi \in \operatorname{null} \Gamma_V$, then $\varphi(v_k) = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\}$, so by linearity every $u = \sum_{k=1}^m c_k v_k \in U$ satisfies $\varphi(u) = \sum_{k=1}^m c_k \varphi(v_k) = 0_{\mathbb{F}}$, giving $\varphi \in U^0$; conversely, if $\varphi \in U^0$, then $\varphi(v_k) = 0_{\mathbb{F}}$ for all $k$, giving $\Gamma_V(\varphi) = 0_{\mathbb{F}^m}$. Thus:
$$
\begin{gather}
\operatorname{null} \Gamma_V = \big(\operatorname{span}(v_1, \dots, v_m)\big)^0 = U^0 \tag{3}
\end{gather}
$$

### Spanning vs. Injectivity and Linear Independence vs. Surjectivity
1. **Part (a) ($v_1, \dots, v_m$ spans $V \iff \Gamma_V$ is injective):** Using the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], step 3, and [[Proof of Boundary Characterizations of the Annihilator|part (a) of the boundary characterizations of the annihilator]] for the subspace $U \subseteq V$ yields:
$$
\begin{gather}
\Gamma_V \text{ is injective} \iff \operatorname{null} \Gamma_V = \{0_{V'}\} \iff U^0 = \{0_{V'}\} \iff U = V \iff v_1, \dots, v_m \text{ spans } V \tag{4}
\end{gather}
$$
2. **Part (b) ($v_1, \dots, v_m$ is linearly independent $\iff \Gamma_V$ is surjective):**
   - ($\Rightarrow$): Assume $v_1, \dots, v_m$ is linearly independent in $V$, and let $(c_1, \dots, c_m) \in \mathbb{F}^m$ be arbitrary. Since [[Proof that Every Linearly Independent List Extends to a Basis|every linearly independent list extends to a basis]], $v_1, \dots, v_m$ extends to a basis $v_1, \dots, v_m, w_{m+1}, \dots, w_n$ of $V$ (where $n := \dim V \ge m$, with no vectors adjoined if $m = n$). Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]] produces $\varphi \in \mathcal{L}(V, \mathbb{F}) = V'$ satisfying $\varphi(v_k) = c_k$ for $1 \le k \le m$ and $\varphi(w_j) = 0_{\mathbb{F}}$ for $m + 1 \le j \le n$. Then $\Gamma_V(\varphi) = (c_1, \dots, c_m)$, proving that $\Gamma_V$ is surjective.
   - ($\Leftarrow$): Assume $\Gamma_V$ is surjective, and suppose $a_1, \dots, a_m \in \mathbb{F}$ satisfy $\sum_{k=1}^m a_k v_k = 0_V$. Fix an arbitrary $j \in \{1, \dots, m\}$. Because $\Gamma_V$ is surjective, there exists $\varphi \in V'$ such that $\Gamma_V(\varphi) = e_j$, meaning $\varphi(v_j) = 1_{\mathbb{F}}$ and $\varphi(v_k) = 0_{\mathbb{F}}$ for $k \neq j$. Applying $\varphi$ using Propositions 1 and 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations by linear maps]] gives:
$$
\begin{gather}
0_{\mathbb{F}} = \varphi(0_V) = \varphi\!\left(\sum_{k=1}^m a_k v_k\right) = \sum_{k=1}^m a_k \varphi(v_k) = a_j \tag{5}
\end{gather}
$$
     Because step 5 holds for every $j \in \{1, \dots, m\}$, $a_1 = \cdots = a_m = 0_{\mathbb{F}}$, proving that $v_1, \dots, v_m$ is linearly independent.

---
# Proposition 2

### Boundary Case ($m = 0$)
Suppose $m = 0$, so $\varphi_1, \dots, \varphi_m$ is the empty list $()$ in $V'$, $\mathbb{F}^0 = \{()\}$, and $\Gamma_{V'} : V \to \{()\}$ is the unique zero map $\Gamma_{V'}(v) := ()$ for all $v \in V$, which is linear with $\operatorname{null} \Gamma_{V'} = V$ and $\operatorname{range} \Gamma_{V'} = \{()\} = \mathbb{F}^0$.
- **Part (a):** The empty list spans $V'$ if and only if $V' = \{0_{V'}\}$, which holds if and only if $V = \{0_V\}$ by Proposition 2 of the [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dichotomy of linear functionals and dimension of the dual space]], which holds if and only if $\operatorname{null} \Gamma_{V'} = \{0_V\}$, that is, $\Gamma_{V'}$ is injective.
- **Part (b):** The empty list is vacuously linearly independent in $V'$, and $\Gamma_{V'}$ is surjective onto $\{()\} = \mathbb{F}^0$.

### General Case ($m \ge 1$): Linearity and Null Space of $\Gamma_{V'}$
Define $\Gamma_{V'} : V \to \mathbb{F}^m$ by $\Gamma_{V'}(v) := (\varphi_1(v), \dots, \varphi_m(v))$. Using linearity of each $\varphi_k$ and [[Proof of Algebraic Properties of Fn|componentwise operations]] in $\mathbb{F}^m$, for all $u, v \in V$ and $\lambda \in \mathbb{F}$:
$$
\begin{gather}
\Gamma_{V'}(u + v) = \Gamma_{V'}(u) + \Gamma_{V'}(v) \qquad \text{and} \qquad \Gamma_{V'}(\lambda v) = \lambda \Gamma_{V'}(v) \tag{6}
\end{gather}
$$
Step 6 verifies $\Gamma_{V'} \in \mathcal{L}(V, \mathbb{F}^m)$. Moreover, $v \in \operatorname{null} \Gamma_{V'}$ if and only if $\varphi_k(v) = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\}$, so:
$$
\begin{gather}
\operatorname{null} \Gamma_{V'} = \bigcap_{k=1}^m \operatorname{null} \varphi_k \tag{7}
\end{gather}
$$

### Spanning vs. Injectivity and Linear Independence vs. Surjectivity
1. **Part (a) ($\varphi_1, \dots, \varphi_m$ spans $V' \iff \Gamma_{V'}$ is injective):** By Proposition 1 of [[Proof of Annihilator and Dimension of Finite Intersections of Hyperplanes|annihilator and dimension of finite intersections of hyperplanes]] and step 7, $\operatorname{span}(\varphi_1, \dots, \varphi_m) = (\operatorname{null} \Gamma_{V'})^0$. Because $\operatorname{null} \Gamma_{V'}$ is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$, applying [[Proof of Boundary Characterizations of the Annihilator|part (b) of the boundary characterizations of the annihilator]] and the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] gives:
$$
\begin{gather}
\varphi_1, \dots, \varphi_m \text{ spans } V' \iff (\operatorname{null} \Gamma_{V'})^0 = V' \iff \operatorname{null} \Gamma_{V'} = \{0_V\} \iff \Gamma_{V'} \text{ is injective} \tag{8}
\end{gather}
$$
2. **Part (b) ($\varphi_1, \dots, \varphi_m$ is linearly independent $\iff \Gamma_{V'}$ is surjective):**
   - ($\Rightarrow$): Assume $\varphi_1, \dots, \varphi_m$ is linearly independent in $V'$. By Proposition 2 of [[Proof of Annihilator and Dimension of Finite Intersections of Hyperplanes|annihilator and dimension of finite intersections of hyperplanes]] and step 7, $\dim \operatorname{null} \Gamma_{V'} = \dim V - m$. Applying the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $\Gamma_{V'} \in \mathcal{L}(V, \mathbb{F}^m)$ gives:
$$
\begin{gather}
\dim \operatorname{range} \Gamma_{V'} = \dim V - \dim \operatorname{null} \Gamma_{V'} = \dim V - (\dim V - m) = m = \dim \mathbb{F}^m \tag{9}
\end{gather}
$$
     Because $\operatorname{range} \Gamma_{V'}$ is a [[Proof that the Range Is a Subspace|subspace]] of $\mathbb{F}^m$ with $\dim \operatorname{range} \Gamma_{V'} = \dim \mathbb{F}^m$ by step 9, the fact that [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]] forces $\operatorname{range} \Gamma_{V'} = \mathbb{F}^m$, proving that $\Gamma_{V'}$ is surjective.
   - ($\Leftarrow$): Assume $\Gamma_{V'}$ is surjective, and suppose $a_1, \dots, a_m \in \mathbb{F}$ satisfy $\sum_{k=1}^m a_k \varphi_k = 0_{V'}$. Fix an arbitrary $j \in \{1, \dots, m\}$. Because $\Gamma_{V'}$ is surjective, there exists $v \in V$ such that $\Gamma_{V'}(v) = e_j$, meaning $\varphi_j(v) = 1_{\mathbb{F}}$ and $\varphi_k(v) = 0_{\mathbb{F}}$ for $k \neq j$. Evaluating at $v$ yields:
$$
\begin{gather}
0_{\mathbb{F}} = 0_{V'}(v) = \left(\sum_{k=1}^m a_k \varphi_k\right)(v) = \sum_{k=1}^m a_k \varphi_k(v) = a_j \tag{10}
\end{gather}
$$
     Because step 10 holds for every $j \in \{1, \dots, m\}$, $a_1 = \cdots = a_m = 0_{\mathbb{F}}$, proving that $\varphi_1, \dots, \varphi_m$ is linearly independent.
$$\textbf{Q.E.D.}$$