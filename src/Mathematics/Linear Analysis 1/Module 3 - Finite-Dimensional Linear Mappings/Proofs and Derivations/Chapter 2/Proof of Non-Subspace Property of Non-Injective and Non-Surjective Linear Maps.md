---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$. By [[Proof of Vector Space Structure of the Space of Linear Maps|the vector space structure of linear maps]], $\mathcal{L}(V, W)$ is a vector space over $\mathbb{F}$ under [[Chapter 1 - Vector Space of Linear Maps|pointwise operations]]. Taking $V = W = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $S(x_1, x_2) := (x_1, 0_{\mathbb{F}})$ and $T(x_1, x_2) := (0_{\mathbb{F}}, x_2)$—both of which are neither injective nor surjective, whereas $S + T = I_{\mathbb{F}^2}$ is both injective and surjective—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
Assume that $2 \le \dim V \le \dim W$, and let $\mathcal{N}_{\text{inj}} := \{T \in \mathcal{L}(V, W) : T \text{ is not injective}\}$ as defined in [[Chapter 2 - Null Spaces and Ranges]]. Put $n := \dim V$ and $m := \dim W$, so $2 \le n \le m$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis]] and [[Proof of Invariance of Basis Length|the invariance of basis length]], select a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_m$ of $W$.

Applying [[Proof of the Linear Map Lemma|the linear map lemma]] to $v_1, \dots, v_n$, define $S, T \in \mathcal{L}(V, W)$ by:
$$
\begin{gather}
Sv_1 := w_1, \qquad Sv_2 := 0_W, \qquad Sv_k := w_k \quad (3 \le k \le n) \tag{1} \\[2mm]
Tv_1 := 0_W, \qquad Tv_2 := w_2, \qquad Tv_k := 0_W \quad (3 \le k \le n) \tag{2}
\end{gather}
$$
(where the third clause in step 1 and step 2 is vacuous in the boundary case $n = 2$).

1. **Non-Injectivity of $S$ and $T$:** Because $v_1, \dots, v_n$ is linearly independent, [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]] (Proposition 3 and Proposition 2) ensure $v_1 \neq 0_V$ and $v_2 \neq 0_V$. By step 1 and step 2, $Sv_2 = 0_W$ and $Tv_1 = 0_W$, so $v_2 \in \operatorname{null} S \setminus \{0_V\}$ and $v_1 \in \operatorname{null} T \setminus \{0_V\}$. By [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]], neither $S$ nor $T$ is injective; hence $S, T \in \mathcal{N}_{\text{inj}}$.
2. **Injectivity of $S + T$:** By [[Proof of Vector Space Structure of the Space of Linear Maps|the vector space structure of linear maps]], $S + T \in \mathcal{L}(V, W)$. Evaluating $S + T$ on each basis vector via [[Chapter 1 - Vector Space of Linear Maps|pointwise addition]], step 1, step 2, and commutativity and the additive identity axiom in $W$ yield:
$$
\begin{gather}
(S + T)v_k = Sv_k + Tv_k = w_k \qquad \text{for every } k \in \{1, \dots, n\} \tag{3}
\end{gather}
$$
Let $v \in \operatorname{null}(S + T)$ be arbitrary, and write $v = \sum_{k=1}^n c_k v_k$ for [[Proof of the Unique Representation Criterion for a Basis|unique scalars]] $c_1, \dots, c_n \in \mathbb{F}$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] (Proposition 3) and step 3 yields:
$$
\begin{gather}
0_W = (S + T)v = \sum_{k=1}^n c_k (S + T)v_k = \sum_{k=1}^n c_k w_k \tag{4}
\end{gather}
$$
Because $w_1, \dots, w_n$ is a sublist of the basis $w_1, \dots, w_m$ of $W$, [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]] (Proposition 3) implies that $w_1, \dots, w_n$ is linearly independent, so step 4 forces $c_1 = \cdots = c_n = 0_{\mathbb{F}}$ and hence $v = 0_V$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] (Proposition 1). Together with $(S + T)(0_V) = 0_W$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] (Proposition 1), this yields $\operatorname{null}(S + T) = \{0_V\}$, so [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]] guarantees that $S + T$ is injective, meaning $S + T \notin \mathcal{N}_{\text{inj}}$.

Because $S, T \in \mathcal{N}_{\text{inj}}$ while $S + T \notin \mathcal{N}_{\text{inj}}$, $\mathcal{N}_{\text{inj}}$ is not closed under addition and therefore [[Proof of the Subspace Criterion|is not a subspace]] of $\mathcal{L}(V, W)$.

---
# Proposition 2
Assume that $\dim V \ge \dim W \ge 2$, and let $\mathcal{N}_{\text{sur}} := \{T \in \mathcal{L}(V, W) : T \text{ is not surjective}\}$ as defined in [[Chapter 2 - Null Spaces and Ranges]]. Put $n := \dim V$ and $m := \dim W$, so $n \ge m \ge 2$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis]] and [[Proof of Invariance of Basis Length|the invariance of basis length]], select a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_m$ of $W$.

Applying [[Proof of the Linear Map Lemma|the linear map lemma]] to $v_1, \dots, v_n$, define $S, T \in \mathcal{L}(V, W)$ by:
$$
\begin{gather}
Sv_1 := w_1, \qquad Sv_k := 0_W \quad (2 \le k \le n) \tag{5} \\[2mm]
Tv_1 := 0_W, \qquad Tv_k := w_k \quad (2 \le k \le m), \qquad Tv_k := 0_W \quad (m + 1 \le k \le n) \tag{6}
\end{gather}
$$
(where the third clause in step 6 is vacuous in the boundary case $n = m$).

1. **Non-Surjectivity of $S$ and $T$:** Let $v \in V$ be arbitrary, and write $v = \sum_{k=1}^n c_k v_k$ for [[Proof of the Unique Representation Criterion for a Basis|unique scalars]] $c_1, \dots, c_n \in \mathbb{F}$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] (Proposition 3), [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] (Proposition 2), step 5, and step 6 gives:
$$
\begin{gather}
Sv = c_1 w_1 \in \operatorname{span}(w_1), \qquad Tv = \sum_{k=2}^m c_k w_k \in \operatorname{span}(w_2, \dots, w_m) \tag{7}
\end{gather}
$$
Step 7 establishes $\operatorname{range} S \subseteq \operatorname{span}(w_1)$ and $\operatorname{range} T \subseteq \operatorname{span}(w_2, \dots, w_m)$. If $w_2 \in \operatorname{range} S$, there would exist $c_1 \in \mathbb{F}$ with $w_2 = c_1 w_1$, contradicting [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]] (Proposition 5) applied to the linearly independent sublists $w_1$ and $w_1, w_2$ (Proposition 3). Similarly, if $w_1 \in \operatorname{range} T$, there would exist $c_2, \dots, c_m \in \mathbb{F}$ with $w_1 = \sum_{k=2}^m c_k w_k$, giving $(-1_{\mathbb{F}})w_1 + \sum_{k=2}^m c_k w_k = 0_W$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] (Proposition 3) with $-1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting linear independence of $w_1, \dots, w_m$. Hence $w_2 \notin \operatorname{range} S$ and $w_1 \notin \operatorname{range} T$, so neither $S$ nor $T$ is surjective; thus $S, T \in \mathcal{N}_{\text{sur}}$.
2. **Surjectivity of $S + T$:** By [[Proof of Vector Space Structure of the Space of Linear Maps|the vector space structure of linear maps]], $S + T \in \mathcal{L}(V, W)$. Evaluating $S + T$ on $v_1, \dots, v_m$ via step 5 and step 6 yields:
$$
\begin{gather}
(S + T)v_k = Sv_k + Tv_k = w_k \qquad \text{for every } k \in \{1, \dots, m\} \tag{8}
\end{gather}
$$
By step 8, $w_1, \dots, w_m \in \operatorname{range}(S + T)$. Because $\operatorname{range}(S + T)$ is [[Proof that the Range Is a Subspace|a subspace]] of $W$ containing the spanning list $w_1, \dots, w_m$ of $W$, [[Proof that Span is the Smallest Containing Subspace|the smallest containing subspace property of span]] yields $W = \operatorname{span}(w_1, \dots, w_m) \subseteq \operatorname{range}(S + T) \subseteq W$, forcing $\operatorname{range}(S + T) = W$. Thus $S + T$ is [[Chapter 2 - Null Spaces and Ranges|surjective]], meaning $S + T \notin \mathcal{N}_{\text{sur}}$.

Because $S, T \in \mathcal{N}_{\text{sur}}$ while $S + T \notin \mathcal{N}_{\text{sur}}$, $\mathcal{N}_{\text{sur}}$ is not closed under addition and therefore [[Proof of the Subspace Criterion|is not a subspace]] of $\mathcal{L}(V, W)$.
$$\textbf{Q.E.D.}$$