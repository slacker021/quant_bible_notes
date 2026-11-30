---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $U$ be a subspace of $V$, let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\pi \in \mathcal{L}(V, V/U)$ denote the quotient map $\pi(v) := v + U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]], verified linear in [[Proof of Dimension of a Quotient Space]]), where $V/U$ has additive identity $0_{V/U} = 0_V + U$ ([[Proof of Vector Space Structure of the Quotient Space]]). Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $U = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$ and $T(x_1, x_2) := x_1$—where $U = \operatorname{null} T$ and $S((x_1, x_2) + U) := x_1$ is the unique map in $\mathcal{L}(V/U, W)$ satisfying $T = S \circ \pi$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($U = \{0_V\}$, $U = V$, and $T = 0_{\mathcal{L}(V, W)}$)
1. **Zero Subspace ($U = \{0_V\}$):** Because $0_V \in \operatorname{null} T$ by Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], the inclusion $\{0_V\} \subseteq \operatorname{null} T$ always holds; simultaneously, $\pi(v) = \{v\}$ is invertible with inverse $\{v\} \mapsto v$, so $S(\{v\}) := Tv$ uniquely satisfies $S \circ \pi = T$.
2. **Full Ambient Subspace ($U = V$):** Here $V \subseteq \operatorname{null} T$ holds if and only if $T = 0_{\mathcal{L}(V, W)}$. Meanwhile, $V/V = \{V\} = \{0_{V/V}\}$, so any $S \in \mathcal{L}(V/V, W)$ satisfies $S(V) = 0_W$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), forcing $(S \circ \pi)(v) = 0_W$ for all $v \in V$; thus $T = S \circ \pi$ exists if and only if $T = 0_{\mathcal{L}(V, W)}$, in which case $S(V) := 0_W$ is unique.
3. **Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** Here $\operatorname{null} T = V$, so $U \subseteq \operatorname{null} T$ always holds, and the zero map $S = 0_{\mathcal{L}(V/U, W)}$ uniquely satisfies $S \circ \pi = T$ because $\pi$ is surjective.

---
### Forward Direction ($\exists S \in \mathcal{L}(V/U, W)$ with $T = S \circ \pi \implies U \subseteq \operatorname{null} T$)
Assume that there exists a linear map $S \in \mathcal{L}(V/U, W)$ such that $T = S \circ \pi$. Let $u \in U$ be arbitrary. Because $u - 0_V = u \in U$, [[Proof of Equality and Disjointness Criterion for Translates]] yields:
$$
\begin{gather}
\pi(u) = u + U = 0_V + U = 0_{V/U} \tag{1}
\end{gather}
$$
Evaluating $T = S \circ \pi$ at $u$, applying step 1, and invoking Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] for the linear map $S$ gives:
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
   To verify that step 3 depends only on the translate and not on the representative $v$ ([[Chapter 4 - Functions and Cardinality]]), suppose $v_1, v_2 \in V$ satisfy $v_1 + U = v_2 + U$. By [[Proof of Equality and Disjointness Criterion for Translates]], $v_1 - v_2 \in U$. Because $U \subseteq \operatorname{null} T$, this gives $v_1 - v_2 \in \operatorname{null} T$, so $T(v_1 - v_2) = 0_W$. By additivity of $T$ and Proposition 2 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]:
$$
\begin{gather}
T v_1 - T v_2 = T(v_1 - v_2) = 0_W \tag{4}
\end{gather}
$$
   Adding $T v_2$ to both sides of step 4 yields $T v_1 = T v_2$. Thus $S : V/U \to W$ is well-defined.
2. **Linearity of $S$ and Factorization $T = S \circ \pi$:** For arbitrary $v + U, w + U \in V/U$ ($v, w \in V$) and $\lambda \in \mathbb{F}$, the quotient-space operations ([[Chapter 5 - Products and Quotients of Vector Spaces]]) and linearity of $T$ give:
$$
\begin{gather}
S\big((v + U) + (w + U)\big) = S\big((v + w) + U\big) = T(v + w) = Tv + Tw = S(v + U) + S(w + U) \tag{5} \\[2mm]
S\big(\lambda(v + U)\big) = S\big((\lambda v) + U\big) = T(\lambda v) = \lambda(Tv) = \lambda S(v + U) \tag{6}
\end{gather}
$$
   Step 5 and step 6 confirm $S \in \mathcal{L}(V/U, W)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Moreover, for every $v \in V$:
$$
\begin{gather}
(S \circ \pi)(v) = S(\pi(v)) = S(v + U) = Tv \tag{7}
\end{gather}
$$
   By function equality ([[Chapter 4 - Functions and Cardinality]]), step 7 yields $S \circ \pi = T$.
3. **Uniqueness of $S$:** Suppose that $S_1, S_2 \in \mathcal{L}(V/U, W)$ both satisfy $S_1 \circ \pi = T$ and $S_2 \circ \pi = T$. Let $x \in V/U$ be arbitrary. By definition of $V/U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]), $x = v + U = \pi(v)$ for some $v \in V$. Evaluating $S_1$ and $S_2$ at $x$ gives:
$$
\begin{gather}
S_1(x) = S_1(\pi(v)) = (S_1 \circ \pi)(v) = Tv = (S_2 \circ \pi)(v) = S_2(\pi(v)) = S_2(x) \tag{8}
\end{gather}
$$
   Because step 8 holds for every $x \in V/U$, function equality ([[Chapter 4 - Functions and Cardinality]]) forces $S_1 = S_2$, proving that $S$ is unique.
$$\textbf{Q.E.D.}$$
