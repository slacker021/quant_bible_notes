---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, assume that $V$ is finite-dimensional, let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]], and let $U$ be a subspace of $W$. Define the preimage set:
$$
\begin{gather}
T^{-1}(U) := \{v \in V : Tv \in U\} \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ as [[Proof of Algebraic Properties of Fn|standard coordinate spaces]] over $\mathbb{F}$ with $T(x_1, x_2, x_3) := (x_1, x_2)$ and $U = \{(y_1, 0_{\mathbb{F}}) : y_1 \in \mathbb{F}\}$—where $T^{-1}(U) = \{(x_1, 0_{\mathbb{F}}, x_3) : x_1, x_3 \in \mathbb{F}\}$ has dimension $2 = 1 + 1 = \dim \operatorname{null} T + \dim(U \cap \operatorname{range} T)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Verification that $T^{-1}(U)$ Is a Subspace of $V$
By the [[Proof of the Subspace Criterion|subspace criterion]], it suffices to verify three conditions for $T^{-1}(U) \subseteq V$:

1. **Additive Identity:** Because $U$ is a subspace of $W$, the [[Proof of the Subspace Criterion|subspace criterion]] places $0_W \in U$. Since linear maps [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preserve zero]], $T(0_V) = 0_W \in U$, so $0_V \in T^{-1}(U)$ by step 1.
2. **Closure under Addition:** Let $v_1, v_2 \in T^{-1}(U)$ be arbitrary, so $Tv_1 \in U$ and $Tv_2 \in U$. Because $T$ is [[Chapter 1 - Vector Space of Linear Maps|additive]] and $U$ is [[Proof of the Subspace Criterion|closed under addition]] in $W$, $T(v_1 + v_2) = Tv_1 + Tv_2 \in U$, placing $v_1 + v_2 \in T^{-1}(U)$.
3. **Closure under Scalar Multiplication:** Let $v \in T^{-1}(U)$ and $\lambda \in \mathbb{F}$ be arbitrary, so $Tv \in U$. Because $T$ is [[Chapter 1 - Vector Space of Linear Maps|homogeneous]] and $U$ is [[Proof of the Subspace Criterion|closed under scalar multiplication]] in $W$, $T(\lambda v) = \lambda(Tv) \in U$, placing $\lambda v \in T^{-1}(U)$.

Thus $T^{-1}(U)$ is a subspace of $V$. Because $V$ is finite-dimensional, $T^{-1}(U)$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. Furthermore, $\operatorname{null} T$ is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$ (and hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]), and $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $W$, so $U \cap \operatorname{range} T$ is a subspace of $W$ as an [[Proof of Arbitrary Intersections of Subspaces|intersection of subspaces]].

---
### Boundary Cases ($V = \{0_V\}$, $U = \{0_W\}$, and $T = 0_{\mathcal{L}(V, W)}$)
1. **Zero Domain ($V = \{0_V\}$):** Here $T^{-1}(U) = \operatorname{null} T = \{0_V\}$ and $U \cap \operatorname{range} T = \{0_W\}$, so $\dim T^{-1}(U) = 0 = 0 + 0 = \dim \operatorname{null} T + \dim(U \cap \operatorname{range} T)$ by the [[Proof of Uniqueness of Basis Classification|dimension of the zero space]].
2. **Zero Subspace ($U = \{0_W\}$):** By step 1, $T^{-1}(\{0_W\}) = \{v \in V : Tv = 0_W\} = \operatorname{null} T$, while $\{0_W\} \cap \operatorname{range} T = \{0_W\}$. The [[Proof of Uniqueness of Basis Classification|zero space has dimension]] $0$, so $\dim(\{0_W\} \cap \operatorname{range} T) = 0$, giving $\dim T^{-1}(\{0_W\}) = \dim \operatorname{null} T + 0 = \dim \operatorname{null} T + \dim(\{0_W\} \cap \operatorname{range} T)$.
3. **Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** Here $T^{-1}(U) = \operatorname{null} T = V$ and $U \cap \operatorname{range} T = \{0_W\}$, so $\dim T^{-1}(U) = \dim V = \dim \operatorname{null} T + 0 = \dim \operatorname{null} T + \dim(U \cap \operatorname{range} T)$.

---
### Dimension Formula via Restricted Map
In full generality, define the restriction $S : T^{-1}(U) \to W$ by:
$$
\begin{gather}
Sv := Tv \qquad \text{for all } v \in T^{-1}(U) \tag{2}
\end{gather}
$$
Because $T^{-1}(U)$ is a subspace of $V$ (so its addition and scalar multiplication coincide with those of $V$) and $T \in \mathcal{L}(V, W)$, all $v_1, v_2 \in T^{-1}(U)$ and $\lambda \in \mathbb{F}$ satisfy $S(v_1 + v_2) = T(v_1 + v_2) = Tv_1 + Tv_2 = Sv_1 + Sv_2$ and $S(\lambda v_1) = T(\lambda v_1) = \lambda(Tv_1) = \lambda(Sv_1)$; hence $S \in \mathcal{L}(T^{-1}(U), W)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]].

1. **Identification of $\operatorname{null} S$:** If $v \in \operatorname{null} S$, then $v \in T^{-1}(U) \subseteq V$ and $Tv = Sv = 0_W$, so $v \in \operatorname{null} T$. Conversely, if $v \in \operatorname{null} T$, then $Tv = 0_W \in U$ (because $U$ is a subspace of $W$), placing $v \in T^{-1}(U)$ by step 1 and giving $Sv = Tv = 0_W$ by step 2; hence $v \in \operatorname{null} S$. Therefore:
$$
\begin{gather}
\operatorname{null} S = \operatorname{null} T \tag{3}
\end{gather}
$$
2. **Identification of $\operatorname{range} S$:** If $w \in \operatorname{range} S$, then $w = Sv = Tv$ for some $v \in T^{-1}(U)$. By step 1, $w = Tv \in U$, and because $v \in V$, $w = Tv \in \operatorname{range} T$; thus $\operatorname{range} S \subseteq U \cap \operatorname{range} T$. Conversely, let $w \in U \cap \operatorname{range} T$ be arbitrary. Because $w \in \operatorname{range} T$, there exists $v \in V$ such that $Tv = w$. Because $Tv = w \in U$, step 1 places $v \in T^{-1}(U)$, whence step 2 gives $w = Tv = Sv \in \operatorname{range} S$. Therefore:
$$
\begin{gather}
\operatorname{range} S = U \cap \operatorname{range} T \tag{4}
\end{gather}
$$

Because $T^{-1}(U)$ is finite-dimensional and $S \in \mathcal{L}(T^{-1}(U), W)$, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] guarantees that $\operatorname{range} S$ is finite-dimensional and satisfies:
$$
\begin{gather}
\dim T^{-1}(U) = \dim \operatorname{null} S + \dim \operatorname{range} S \tag{5}
\end{gather}
$$
Substituting step 3 and step 4 into step 5 establishes:
$$
\begin{gather}
\dim T^{-1}(U) = \dim \operatorname{null} T + \dim(U \cap \operatorname{range} T) \tag{6}
\end{gather}
$$
Step 6 completes the proof.
$$\textbf{Q.E.D.}$$