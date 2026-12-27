---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, where $V$ is finite-dimensional. Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $U = X = \{(0_{\mathbb{F}}, 0_{\mathbb{F}}, x_3) : x_3 \in \mathbb{F}\}$ ($\dim U = 1 \ge 3 - 2 = \dim V - \dim W$), $Y = \mathbb{F}^2$ ($\dim X + \dim Y = 1 + 2 = 3 = \dim V$), and $T(x_1, x_2, x_3) := (x_1, x_2)$—which satisfies $T \in \mathcal{L}(\mathbb{F}^3, \mathbb{F}^2)$, $\operatorname{null} T = U = X$, and $\operatorname{range} T = Y$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
Assume further that $W$ is finite-dimensional, and let $U$ be a subspace of $V$. Because [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], $U$ is finite-dimensional, so $\dim U$, $\dim V$, and $\dim W$ are well-defined nonnegative integers by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis]] and [[Proof of Invariance of Basis Length|the invariance of basis length]]. It must be shown that there exists $T \in \mathcal{L}(V, W)$ with $\operatorname{null} T = U$ if and only if $\dim U \ge \dim V - \dim W$.

##### Forward Direction
Assume that there exists $T \in \mathcal{L}(V, W)$ such that $\operatorname{null} T = U$. By [[Proof of the Fundamental Theorem of Linear Maps|the Fundamental Theorem of Linear Maps]], $\operatorname{range} T$ is finite-dimensional and satisfies:
$$
\begin{gather}
\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T = \dim U + \dim \operatorname{range} T \tag{1}
\end{gather}
$$
Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional space $W$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives $\dim \operatorname{range} T \le \dim W$. Rearranging step 1 yields:
$$
\begin{gather}
\dim U = \dim V - \dim \operatorname{range} T \ge \dim V - \dim W \tag{2}
\end{gather}
$$

##### Converse Direction
Assume conversely that $\dim U \ge \dim V - \dim W$.

- **Boundary Case ($U = V$, including $V = \{0_V\}$ and $W = \{0_W\}$):** If $U = V$, set $T := 0_{\mathcal{L}(V, W)} \in \mathcal{L}(V, W)$ in [[Chapter 1 - Vector Space of Linear Maps|the vector space of linear maps]]. Then $Tv = 0_W$ for every $v \in V$, so $\operatorname{null} T = V = U$. Notice also that if $W = \{0_W\}$, then $\dim W = 0$ by [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]], forcing $\dim U \ge \dim V$; combined with $\dim U \le \dim V$ from [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], $\dim U = \dim V$, so [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], forcing $U = V$ and reducing to this boundary case.
- **General Case ($U \subsetneq V$ and $W \neq \{0_W\}$):** Because $U$ is finite-dimensional, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|it admits]] a basis $u_1, \dots, u_m$ of length $m := \dim U \ge 0$ (where $m = 0$ when $U = \{0_V\}$). Because $U$ is a subspace of $V$, $u_1, \dots, u_m$ is linearly independent in $V$, and [[Proof that Every Linearly Independent List Extends to a Basis|extends]] to a basis $u_1, \dots, u_m, v_1, \dots, v_n$ of $V$. Because $\operatorname{span}(u_1, \dots, u_m) = U \neq V$ (by definition of a basis, and [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] when $m = 0$), at least one vector is adjoined, so $n \ge 1$. By [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim V = m + n$, whence:
$$
\begin{gather}
n = \dim V - \dim U \le \dim W =: p \tag{3}
\end{gather}
$$
Because $W$ is finite-dimensional with $p \ge n \ge 1$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] provide a basis $w_1, \dots, w_p$ of $W$. Applying [[Proof of the Linear Map Lemma|the Linear Map Lemma]] to the basis $u_1, \dots, u_m, v_1, \dots, v_n$ of $V$ defines a unique linear map $T \in \mathcal{L}(V, W)$ satisfying:
$$
\begin{gather}
Tu_j := 0_W \quad (1 \le j \le m), \qquad Tv_k := w_k \quad (1 \le k \le n) \tag{4}
\end{gather}
$$
(where the first clause is vacuous when $m = 0$). Verify $\operatorname{null} T = U$:
1. For any $u \in U$, writing $u = \sum_{j=1}^m a_j u_j$ (or $u = 0_V$ when $m = 0$) and applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations by linear maps]] with step 4 gives $Tu = 0_W$, so $U \subseteq \operatorname{null} T$.
2. Conversely, let $v \in \operatorname{null} T$ be arbitrary, and write $v = \sum_{j=1}^m a_j u_j + \sum_{k=1}^n b_k v_k$ (with the first sum empty when $m = 0$) for [[Proof of the Unique Representation Criterion for a Basis|unique scalars]] $a_j, b_k \in \mathbb{F}$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]], [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], and step 4 gives:
$$
\begin{gather}
0_W = Tv = \sum_{j=1}^m a_j (Tu_j) + \sum_{k=1}^n b_k (Tv_k) = \sum_{k=1}^n b_k w_k \tag{5}
\end{gather}
$$
Because $w_1, \dots, w_n$ is a sublist of the basis $w_1, \dots, w_p$ of $W$, [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]] ensure that $w_1, \dots, w_n$ is linearly independent. Step 5 forces $b_1 = \cdots = b_n = 0_{\mathbb{F}}$, leaving $v = \sum_{j=1}^m a_j u_j \in U$ (or $v = 0_V \in U$ when $m = 0$). Hence $\operatorname{null} T = U$.

---
# Proposition 2
Let $X$ be a subspace of $V$, and let $Y$ be a finite-dimensional subspace of $W$ (without assuming $W$ itself is finite-dimensional). Because [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], $X$ is finite-dimensional. It must be shown that there exists $T \in \mathcal{L}(V, W)$ with $\operatorname{null} T = X$ and $\operatorname{range} T = Y$ if and only if $\dim X + \dim Y = \dim V$.

##### Forward Direction
Assume that there exists $T \in \mathcal{L}(V, W)$ such that $\operatorname{null} T = X$ and $\operatorname{range} T = Y$. By [[Proof of the Fundamental Theorem of Linear Maps|the Fundamental Theorem of Linear Maps]]:
$$
\begin{gather}
\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T = \dim X + \dim Y \tag{6}
\end{gather}
$$

##### Converse Direction
Assume conversely that $\dim X + \dim Y = \dim V$.

- **Boundary Case ($X = V$, or equivalently $Y = \{0_W\}$, including $V = \{0_V\}$):** If $X = V$, then $\dim X = \dim V$, so $\dim Y = 0$; by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], the empty list $()$ is a basis of $Y$, forcing $Y = \operatorname{span}(()) = \{0_W\}$ by [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]]. Conversely, if $Y = \{0_W\}$, then $\dim Y = 0$ by [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]], forcing $\dim X = \dim V$, so [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], giving $X = V$. In either equivalent case, setting $T := 0_{\mathcal{L}(V, W)} \in \mathcal{L}(V, W)$ yields $\operatorname{null} T = V = X$ and $\operatorname{range} T = \{0_W\} = Y$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]].
- **General Case ($X \subsetneq V$ and $Y \neq \{0_W\}$):** Because $X \subsetneq V$, [[Proof that a Subspace of Full Dimension Equals the Ambient Space|the full-dimension subspace criterion]] and [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] give $\dim X < \dim V$, whence $n := \dim Y = \dim V - \dim X \ge 1$. Let $u_1, \dots, u_m$ be a basis of $X$ ($m := \dim X \ge 0$, empty when $X = \{0_V\}$), and [[Proof that Every Linearly Independent List Extends to a Basis|extend it]] to a basis $u_1, \dots, u_m, v_1, \dots, v_n$ of $V$, which has exactly $n = \dim V - m \ge 1$ adjoined vectors by [[Proof of Invariance of Basis Length|invariance of basis length]]. Because $Y$ is finite-dimensional of dimension $n \ge 1$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] provide a basis $y_1, \dots, y_n$ of $Y$. Applying [[Proof of the Linear Map Lemma|the Linear Map Lemma]] defines a unique linear map $T \in \mathcal{L}(V, W)$ satisfying:
$$
\begin{gather}
Tu_j := 0_W \quad (1 \le j \le m), \qquad Tv_k := y_k \quad (1 \le k \le n) \tag{7}
\end{gather}
$$
Verify both $\operatorname{null} T = X$ and $\operatorname{range} T = Y$:
1. **Null Space:** As in Proposition 1, $X = \operatorname{span}(u_1, \dots, u_m) \subseteq \operatorname{null} T$ by step 7. Conversely, if $v = \sum_{j=1}^m a_j u_j + \sum_{k=1}^n b_k v_k \in \operatorname{null} T$, then $0_W = Tv = \sum_{k=1}^n b_k y_k$. Because $y_1, \dots, y_n$ is a basis of the subspace $Y \subseteq W$, it is linearly independent in $W$, forcing $b_1 = \cdots = b_n = 0_{\mathbb{F}}$ and placing $v \in \operatorname{span}(u_1, \dots, u_m) = X$. Thus $\operatorname{null} T = X$.
2. **Range:** For any $v = \sum_{j=1}^m a_j u_j + \sum_{k=1}^n b_k v_k \in V$, step 7 yields $Tv = \sum_{k=1}^n b_k y_k \in \operatorname{span}(y_1, \dots, y_n) = Y$, so $\operatorname{range} T \subseteq Y$. Conversely, because $y_k = Tv_k \in \operatorname{range} T$ for every $k \in \{1, \dots, n\}$ and $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $W$, [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], guaranteeing $Y = \operatorname{span}(y_1, \dots, y_n) \subseteq \operatorname{range} T$. Hence $\operatorname{range} T = Y$.
$$\textbf{Q.E.D.}$$