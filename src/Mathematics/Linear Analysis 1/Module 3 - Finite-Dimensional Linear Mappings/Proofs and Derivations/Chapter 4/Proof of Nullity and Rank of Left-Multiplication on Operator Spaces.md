---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $S \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and define $\mathcal{A} : \mathcal{L}(V) \to \mathcal{L}(V)$ by $\mathcal{A}(T) := ST$ for every $T \in \mathcal{L}(V)$. Taking [[Proof of Algebraic Properties of Fn|the coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with $S(x_1, x_2) := (x_1, 0_{\mathbb{F}})$—where $\dim \operatorname{null} S = 1$, $\dim \operatorname{range} S = 1$, $\dim \operatorname{null} \mathcal{A} = 2 \cdot 1 = 2$, and $\dim \operatorname{range} \mathcal{A} = 2 \cdot 1 = 2$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
### Linearity of $\mathcal{A}$ and Boundary Case ($\dim V = 0$)
$\mathcal{L}(V)$ is a [[Proof of Vector Space Structure of the Space of Linear Maps|vector space]] over $\mathbb{F}$ and is [[Proof of Dimension of the Space of Linear Maps|finite-dimensional]] with $\dim \mathcal{L}(V) = (\dim V)^2$. By [[Proof of Algebraic Properties of Products of Linear Maps|closure of products of linear maps]], $\mathcal{A}(T) = ST \in \mathcal{L}(V)$ for every $T \in \mathcal{L}(V)$. For arbitrary $T_1, T_2 \in \mathcal{L}(V)$ and $\lambda \in \mathbb{F}$, [[Proof of Algebraic Properties of Products of Linear Maps|distributivity and homogeneity of operator products]] yield:
$$
\begin{gather}
\mathcal{A}(T_1 + T_2) = S(T_1 + T_2) = ST_1 + ST_2 = \mathcal{A}(T_1) + \mathcal{A}(T_2), \qquad \mathcal{A}(\lambda T_1) = S(\lambda T_1) = \lambda(ST_1) = \lambda \mathcal{A}(T_1) \tag{1}
\end{gather}
$$
Step 1 certifies that $\mathcal{A} \in \mathcal{L}(\mathcal{L}(V))$ as a [[Chapter 1 - Vector Space of Linear Maps|linear map]].

If $\dim V = 0$, then $\dim \mathcal{L}(V) = 0^2 = 0$, so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]]. Consequently, $\operatorname{null} \mathcal{A} = \{0_{\mathcal{L}(V)}\}$ and $\operatorname{range} \mathcal{A} = \{0_{\mathcal{L}(V)}\}$ both have dimension $0$, matching $(\dim V)(\dim \operatorname{null} S) = 0$ and $(\dim V)(\dim \operatorname{range} S) = 0$. Assume henceforth that $\dim V \ge 1$.

---
# Proposition 1
Both $\operatorname{null} S \subseteq V$ and $\operatorname{null} \mathcal{A} \subseteq \mathcal{L}(V)$ are [[Proof that the Null Space Is a Subspace|subspaces]], and hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]] because $V$ and $\mathcal{L}(V)$ are finite-dimensional. Consequently, $\mathcal{L}(V, \operatorname{null} S)$ is finite-dimensional with [[Proof of Dimension of the Space of Linear Maps|dimension]]:
$$
\begin{gather}
\dim \mathcal{L}(V, \operatorname{null} S) = (\dim V)(\dim \operatorname{null} S) \tag{2}
\end{gather}
$$
For any $T \in \mathcal{L}(V)$, $T \in \operatorname{null} \mathcal{A}$ if and only if $(ST)v = S(Tv) = 0_V$ for all $v \in V$, which holds if and only if $\operatorname{range} T \subseteq \operatorname{null} S$.

Let $\iota : \operatorname{null} S \to V$ denote the inclusion map $\iota(x) := x$ for every $x \in \operatorname{null} S$, which belongs to $\mathcal{L}(\operatorname{null} S, V)$ because addition and scalar multiplication on $\operatorname{null} S$ are [[Proof of the Subspace Criterion|restrictions]] of those on $V$. Define $\Psi : \mathcal{L}(V, \operatorname{null} S) \to \operatorname{null} \mathcal{A}$ by $\Psi(R) := \iota \circ R$. For any $R \in \mathcal{L}(V, \operatorname{null} S)$, [[Proof of Algebraic Properties of Products of Linear Maps|closure of products of linear maps]] gives $\iota \circ R \in \mathcal{L}(V)$, and for every $v \in V$, $(\iota \circ R)(v) = R(v) \in \operatorname{null} S$, so $S((\iota \circ R)(v)) = 0_V$ and $\Psi(R) \in \operatorname{null} \mathcal{A}$.

1. **Linearity:** For all $R_1, R_2 \in \mathcal{L}(V, \operatorname{null} S)$ and $\lambda \in \mathbb{F}$, [[Proof of Algebraic Properties of Products of Linear Maps|distributivity and homogeneity of operator products]] yield:
$$
\begin{gather}
\Psi(R_1 + R_2) = \iota \circ (R_1 + R_2) = \iota \circ R_1 + \iota \circ R_2 = \Psi(R_1) + \Psi(R_2), \qquad \Psi(\lambda R_1) = \iota \circ (\lambda R_1) = \lambda(\iota \circ R_1) = \lambda \Psi(R_1) \tag{3}
\end{gather}
$$
   Thus $\Psi \in \mathcal{L}(\mathcal{L}(V, \operatorname{null} S), \operatorname{null} \mathcal{A})$.
2. **Injectivity:** If $R \in \operatorname{null} \Psi$, then $\iota(R(v)) = R(v) = 0_V$ for every $v \in V$, so $R = 0_{\mathcal{L}(V, \operatorname{null} S)}$ by [[Chapter 4 - Functions and Cardinality|function equality]]. Thus $\operatorname{null} \Psi = \{0_{\mathcal{L}(V, \operatorname{null} S)}\}$, and the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] shows $\Psi$ is injective.
3. **Surjectivity:** Given any $T \in \operatorname{null} \mathcal{A}$, every $v \in V$ satisfies $Tv \in \operatorname{null} S$. Defining $R : V \to \operatorname{null} S$ by $R(v) := Tv$ yields $R \in \mathcal{L}(V, \operatorname{null} S)$ (since operations on $\operatorname{null} S$ are restrictions from $V$) satisfying $(\iota \circ R)(v) = Tv$ for all $v \in V$, whence $\Psi(R) = T$.

By the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]], $\Psi$ is an isomorphism from $\mathcal{L}(V, \operatorname{null} S)$ onto $\operatorname{null} \mathcal{A}$. Applying [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces|dimensional classification of finite-dimensional vector spaces]] and step 2 yields:
$$
\begin{gather}
\dim \operatorname{null} \mathcal{A} = \dim \mathcal{L}(V, \operatorname{null} S) = (\dim V)(\dim \operatorname{null} S) \tag{4}
\end{gather}
$$

---
# Proposition 2
Both $\operatorname{range} S \subseteq V$ and $\operatorname{range} \mathcal{A} \subseteq \mathcal{L}(V)$ are [[Proof that the Range Is a Subspace|subspaces]], and hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]] because $V$ and $\mathcal{L}(V)$ are finite-dimensional. Consequently, $\mathcal{L}(V, \operatorname{range} S)$ is finite-dimensional with [[Proof of Dimension of the Space of Linear Maps|dimension]]:
$$
\begin{gather}
\dim \mathcal{L}(V, \operatorname{range} S) = (\dim V)(\dim \operatorname{range} S) \tag{5}
\end{gather}
$$
Because $V$ is finite-dimensional, the [[Proof of Factorization Criteria via Null-Space and Range Inclusions|range-inclusion factorization criterion]] applies to any $Q \in \mathcal{L}(V)$ and $S \in \mathcal{L}(V)$, stating that there exists $T \in \mathcal{L}(V)$ with $Q = ST$ if and only if $\operatorname{range} Q \subseteq \operatorname{range} S$. Therefore:
$$
\begin{gather}
\operatorname{range} \mathcal{A} = \{Q \in \mathcal{L}(V) : \operatorname{range} Q \subseteq \operatorname{range} S\} \tag{6}
\end{gather}
$$
Let $\iota_{\mathrm{r}} : \operatorname{range} S \to V$ denote the inclusion map $\iota_{\mathrm{r}}(y) := y$ for every $y \in \operatorname{range} S$, which belongs to $\mathcal{L}(\operatorname{range} S, V)$. Define $\Xi : \mathcal{L}(V, \operatorname{range} S) \to \operatorname{range} \mathcal{A}$ by $\Xi(R) := \iota_{\mathrm{r}} \circ R$. For every $R \in \mathcal{L}(V, \operatorname{range} S)$, [[Proof of Algebraic Properties of Products of Linear Maps|closure of products of linear maps]] gives $\iota_{\mathrm{r}} \circ R \in \mathcal{L}(V)$ with $\operatorname{range}(\iota_{\mathrm{r}} \circ R) \subseteq \operatorname{range} S$, placing $\Xi(R) \in \operatorname{range} \mathcal{A}$ by step 6.

1. **Linearity:** By [[Proof of Algebraic Properties of Products of Linear Maps|distributivity and homogeneity of operator products]], $\Xi(R_1 + R_2) = \iota_{\mathrm{r}} \circ (R_1 + R_2) = \Xi(R_1) + \Xi(R_2)$ and $\Xi(\lambda R_1) = \iota_{\mathrm{r}} \circ (\lambda R_1) = \lambda \Xi(R_1)$ for all $R_1, R_2 \in \mathcal{L}(V, \operatorname{range} S)$ and $\lambda \in \mathbb{F}$, so $\Xi \in \mathcal{L}(\mathcal{L}(V, \operatorname{range} S), \operatorname{range} \mathcal{A})$.
2. **Injectivity:** If $R \in \operatorname{null} \Xi$, then $\iota_{\mathrm{r}}(R(v)) = R(v) = 0_V$ for all $v \in V$, forcing $R = 0_{\mathcal{L}(V, \operatorname{range} S)}$ and hence $\operatorname{null} \Xi = \{0_{\mathcal{L}(V, \operatorname{range} S)}\}$; thus $\Xi$ is injective by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]].
3. **Surjectivity:** Given any $Q \in \operatorname{range} \mathcal{A}$, step 6 ensures $Qv \in \operatorname{range} S$ for all $v \in V$. Defining $R \in \mathcal{L}(V, \operatorname{range} S)$ by $R(v) := Qv$ satisfies $\Xi(R) = \iota_{\mathrm{r}} \circ R = Q$.

By the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]], $\Xi$ is an isomorphism from $\mathcal{L}(V, \operatorname{range} S)$ onto $\operatorname{range} \mathcal{A}$. Applying [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces|dimensional classification of finite-dimensional vector spaces]] and step 5 yields:
$$
\begin{gather}
\dim \operatorname{range} \mathcal{A} = \dim \mathcal{L}(V, \operatorname{range} S) = (\dim V)(\dim \operatorname{range} S) \tag{7}
\end{gather}
$$
Step 4 and step 7 complete the proof.
$$\textbf{Q.E.D.}$$