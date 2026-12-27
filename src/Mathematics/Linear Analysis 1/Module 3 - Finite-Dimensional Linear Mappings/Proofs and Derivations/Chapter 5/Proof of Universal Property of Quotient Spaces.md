---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, let $U$ be a subspace of $V$, let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]], and let $\pi \in \mathcal{L}(V, V/U)$ denote the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient map]] $\pi(v) := v + U$ (which is [[Proof of Dimension of a Quotient Space|linear]]), where $V/U$ has [[Proof of Vector Space Structure of the Quotient Space|additive identity]] $0_{V/U} = 0_V + U$. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ as [[Proof of Algebraic Properties of Fn|coordinate spaces]] over $\mathbb{F}$ with $U = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$ and $T(x_1, x_2) := x_1$—where $U = \operatorname{null} T$ and $S((x_1, x_2) + U) := x_1$ is the unique map in $\mathcal{L}(V/U, W)$ satisfying $T = S \circ \pi$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($U = \{0_V\}$, $U = V$, and $T = 0_{\mathcal{L}(V, W)}$)
1. **Zero Subspace ($U = \{0_V\}$):** Because $0_V \in \operatorname{null} T$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], the inclusion $\{0_V\} \subseteq \operatorname{null} T$ always holds; simultaneously, $\pi(v) = \{v\}$ is bijective and hence [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertible]] with linear inverse $\pi^{-1}(\{v\}) = v$, so $S := T \circ \pi^{-1} \in \mathcal{L}(V/\{0_V\}, W)$ (given by $S(\{v\}) = Tv$) uniquely satisfies $S \circ \pi = T$.
2. **Full Ambient Subspace ($U = V$):** Here $V \subseteq \operatorname{null} T$ holds if and only if $T = 0_{\mathcal{L}(V, W)}$. Meanwhile, $V/V = \{V\} = \{0_{V/V}\}$, so any $S \in \mathcal{L}(V/V, W)$ satisfies $S(V) = 0_W$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]], forcing $(S \circ \pi)(v) = 0_W$ for all $v \in V$; thus a map $S \in \mathcal{L}(V/V, W)$ satisfying $T = S \circ \pi$ exists if and only if $T = 0_{\mathcal{L}(V, W)}$, in which case the zero map $S(V) := 0_W$ is the unique such map.
3. **Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** Here $\operatorname{null} T = V$, so $U \subseteq \operatorname{null} T$ always holds, and the zero map $S = 0_{\mathcal{L}(V/U, W)}$ uniquely satisfies $S \circ \pi = T$ because $\pi$ is surjective.

---
### Forward Direction ($\exists S \in \mathcal{L}(V/U, W)$ with $T = S \circ \pi \implies U \subseteq \operatorname{null} T$)
Assume that there exists a linear map $S \in \mathcal{L}(V/U, W)$ such that $T = S \circ \pi$. Let $u \in U$ be arbitrary. Because $u - 0_V = u \in U$, the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]] yields:
$$
\begin{gather}
\pi(u) = u + U = 0_V + U = 0_{V/U} \tag{1}
\end{gather}
$$
Evaluating $T = S \circ \pi$ at $u$, applying step 1, and invoking [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] for the linear map $S$ gives:
$$
\begin{gather}
Tu = (S \circ \pi)(u) = S(\pi(u)) = S(0_{V/U}) = 0_W \tag{2}
\end{gather}
$$
Step 2 places $u \in \operatorname{null} T$ for every $u \in U$, proving $U \subseteq \operatorname{null} T$.

---
### Converse Direction ($U \subseteq \operatorname{null} T \implies$ Existence and Uniqueness of $S$)
Assume conversely that $U \subseteq \operatorname{null} T$. Notice that no finite-dimensionality assumption on $V$, $U$, or $W$ is required.

1. **Well-Definedness of $S$:** Define $S : V/U \to W$ by:
$$
\begin{gather}
S(v + U) := Tv \qquad \text{for every } v \in V \tag{3}
\end{gather}
$$
   To verify that step 3 is [[Chapter 4 - Functions and Cardinality|well-defined]]—depending only on the translate and not on the representative $v$—suppose $v_1, v_2 \in V$ satisfy $v_1 + U = v_2 + U$. By the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], $v_1 - v_2 \in U$. Because $U \subseteq \operatorname{null} T$, this gives $v_1 - v_2 \in \operatorname{null} T$, so $T(v_1 - v_2) = 0_W$. By additivity of $T$ and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]]:
$$
\begin{gather}
T v_1 - T v_2 = T(v_1 - v_2) = 0_W \tag{4}
\end{gather}
$$
   Adding $T v_2$ to both sides of step 4 yields $T v_1 = T v_2$. Thus $S : V/U \to W$ is well-defined.
2. **Linearity of $S$ and Factorization $T = S \circ \pi$:** For arbitrary $v + U, w + U \in V/U$ ($v, w \in V$) and $\lambda \in \mathbb{F}$, the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient-space operations]] and linearity of $T$ give:
$$
\begin{gather}
S\big((v + U) + (w + U)\big) = S\big((v + w) + U\big) = T(v + w) = Tv + Tw = S(v + U) + S(w + U) \tag{5} \\[2mm]
S\big(\lambda(v + U)\big) = S\big((\lambda v) + U\big) = T(\lambda v) = \lambda(Tv) = \lambda S(v + U) \tag{6}
\end{gather}
$$
   Step 5 and step 6 confirm that $S \in \mathcal{L}(V/U, W)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Moreover, for every $v \in V$:
$$
\begin{gather}
(S \circ \pi)(v) = S(\pi(v)) = S(v + U) = Tv \tag{7}
\end{gather}
$$
   By [[Chapter 4 - Functions and Cardinality|function equality]], step 7 yields $S \circ \pi = T$.
3. **Uniqueness of $S$:** Suppose that $S_1, S_2 \in \mathcal{L}(V/U, W)$ both satisfy $S_1 \circ \pi = T$ and $S_2 \circ \pi = T$. Let $x \in V/U$ be arbitrary. By definition of [[Chapter 5 - Products and Quotients of Vector Spaces|the quotient space]] $V/U$, $x = v + U = \pi(v)$ for some $v \in V$. Evaluating $S_1$ and $S_2$ at $x$ gives:
$$
\begin{gather}
S_1(x) = S_1(\pi(v)) = (S_1 \circ \pi)(v) = Tv = (S_2 \circ \pi)(v) = S_2(\pi(v)) = S_2(x) \tag{8}
\end{gather}
$$
   Because step 8 holds for every $x \in V/U$, [[Chapter 4 - Functions and Cardinality|function equality]] forces $S_1 = S_2$, proving that $S$ is unique.
$$\textbf{Q.E.D.}$$
