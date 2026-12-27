---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, assume that $V$ is finite-dimensional, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ over $\mathbb{F}$ (vector spaces by [[Proof of Algebraic Properties of Fn|the algebraic properties of coordinate spaces]]) with $T(x_1, x_2, x_3) := (x_1, x_2)$—for which $\dim \mathbb{F}^3 = 3$, $\operatorname{null} T = \{(0_{\mathbb{F}}, 0_{\mathbb{F}}, x_3) : x_3 \in \mathbb{F}\}$ has dimension $1$, and $\operatorname{range} T = \mathbb{F}^2$ has dimension $2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Preliminary Subspace Structure
The null space $\operatorname{null} T$ is a subspace of $V$ (since [[Proof that the Null Space Is a Subspace|the null space is a subspace]]). Because $V$ is finite-dimensional, every subspace of a finite-dimensional vector space—and hence $\operatorname{null} T$—is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]; thus $\dim V$ and $\dim \operatorname{null} T$ are well-defined nonnegative integers, as every finite-dimensional vector space [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|has a basis]] of [[Proof of Invariance of Basis Length|invariant length]]. Furthermore, $\operatorname{range} T$ is a subspace of $W$ (since [[Proof that the Range Is a Subspace|the range is a subspace]]).

---
### Boundary Cases ($V = \{0_V\}$, $\operatorname{null} T = V$, and $\operatorname{null} T = \{0_V\}$)
1. **Zero Domain ($V = \{0_V\}$):** The zero space has dimension $0$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], so $\dim V = 0$. Because $\operatorname{null} T$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $0_V \in \operatorname{null} T \subseteq \{0_V\}$, so $\operatorname{null} T = \{0_V\}$ and $\dim \operatorname{null} T = 0$. Meanwhile, since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], $\operatorname{range} T = \{T(0_V)\} = \{0_W\}$, which is again finite-dimensional with $\dim \operatorname{range} T = 0$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]]. Therefore $\dim V = 0 = 0 + 0 = \dim \operatorname{null} T + \dim \operatorname{range} T$.
2. **Full Null Space ($\operatorname{null} T = V$, with $V \neq \{0_V\}$):** Because every $v \in V$ lies in $\operatorname{null} T$, $Tv = 0_W$ for all $v \in V$, so $\operatorname{range} T = \{0_W\}$. Thus $\operatorname{range} T$ is finite-dimensional with $\dim \operatorname{range} T = 0$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], while $\dim \operatorname{null} T = \dim V$. Hence $\dim V = \dim \operatorname{null} T + 0 = \dim \operatorname{null} T + \dim \operatorname{range} T$.
3. **Zero Null Space ($\operatorname{null} T = \{0_V\}$, with $V \neq \{0_V\}$):** Here $\dim \operatorname{null} T = 0$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], and by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $T$ is injective. Let $v_1, \dots, v_n$ be a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] of $V$, where $n := \dim V \ge 1$ because $\operatorname{span}(()) = \{0_V\} \neq V$ by [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]]. Because [[Proof of Image Preservation of Linear Independence and Spanning Lists|injective linear maps preserve linear independence and carry spanning lists onto spanning lists of the range]], $Tv_1, \dots, Tv_n$ is linearly independent in $W$ (hence also in the subspace $\operatorname{range} T$) and spans $\operatorname{range} T$. Thus $Tv_1, \dots, Tv_n$ is a basis of $\operatorname{range} T$, proving that $\operatorname{range} T$ is finite-dimensional with $\dim \operatorname{range} T = n = \dim V$ by [[Proof of Invariance of Basis Length|invariance of basis length]]. Consequently, $\dim V = 0 + \dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$.

---
### General Case ($\{0_V\} \subsetneq \operatorname{null} T \subsetneq V$)
Assume henceforth that $\{0_V\} \subsetneq \operatorname{null} T \subsetneq V$. Because $\operatorname{null} T$ is finite-dimensional and $\operatorname{null} T \neq \{0_V\}$ (so the empty list cannot span $\operatorname{null} T$, as $\operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]]), it admits a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $u_1, \dots, u_m$ of length $m := \dim \operatorname{null} T \ge 1$.

Because $\operatorname{null} T$ is a subspace of $V$, its operations and additive identity $0_V$ coincide with the restrictions from $V$, so $u_1, \dots, u_m$ is linearly independent in $V$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending this linearly independent list]] yields a basis of $V$:
$$
\begin{gather}
u_1, \dots, u_m, v_1, \dots, v_n \tag{1}
\end{gather}
$$
Because $\operatorname{span}(u_1, \dots, u_m) = \operatorname{null} T \neq V$, at least one vector must be adjoined, so $n \ge 1$. By [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim V = m + n$. It remains to prove that $\operatorname{range} T$ is finite-dimensional and that the list $Tv_1, \dots, Tv_n$ is a basis of $\operatorname{range} T$, which will yield $\dim \operatorname{range} T = n$:

1. **Spanning Property and Finite-Dimensionality of $\operatorname{range} T$:** Because each $Tv_k$ ($1 \le k \le n$) lies in $\operatorname{range} T$ and $\operatorname{range} T$ is a subspace of $W$ (since [[Proof that the Range Is a Subspace|the range is a subspace]]), the [[Proof that Span is the Smallest Containing Subspace|smallest-containing-subspace property of span]] yields $\operatorname{span}(Tv_1, \dots, Tv_n) \subseteq \operatorname{range} T$. Conversely, let $w \in \operatorname{range} T$ be arbitrary, so $w = Tv$ for some $v \in V$. Because step 1 spans $V$, there exist scalars $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$ such that:
$$
\begin{gather}
v = a_1 u_1 + \cdots + a_m u_m + b_1 v_1 + \cdots + b_n v_n \tag{2}
\end{gather}
$$
Applying $T$ to step 2 using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity on linear combinations]], substituting $Tu_j = 0_W$ for each $j \in \{1, \dots, m\}$ (because $u_j \in \operatorname{null} T$), and simplifying via $a_j 0_W = 0_W$ (by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]]) produces:
$$
\begin{gather}
w = Tv = \sum_{j=1}^m a_j (Tu_j) + \sum_{k=1}^n b_k (Tv_k) = \sum_{k=1}^n b_k (Tv_k) \in \operatorname{span}(Tv_1, \dots, Tv_n) \tag{3}
\end{gather}
$$
Step 3 establishes $\operatorname{range} T = \operatorname{span}(Tv_1, \dots, Tv_n)$. Because $\operatorname{range} T$ is spanned by the finite list $Tv_1, \dots, Tv_n$, $\operatorname{range} T$ is finite-dimensional by definition.
2. **Linear Independence of $Tv_1, \dots, Tv_n$:** Suppose scalars $c_1, \dots, c_n \in \mathbb{F}$ satisfy:
$$
\begin{gather}
c_1 (Tv_1) + \cdots + c_n (Tv_n) = 0_W \tag{4}
\end{gather}
$$
By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity on linear combinations]], step 4 gives $T(c_1 v_1 + \cdots + c_n v_n) = 0_W$, placing $c_1 v_1 + \cdots + c_n v_n \in \operatorname{null} T$. Because $u_1, \dots, u_m$ spans $\operatorname{null} T$, there exist scalars $d_1, \dots, d_m \in \mathbb{F}$ such that $c_1 v_1 + \cdots + c_n v_n = d_1 u_1 + \cdots + d_m u_m$. Adding $-(d_1 u_1 + \cdots + d_m u_m) = (-1_{\mathbb{F}})(d_1 u_1 + \cdots + d_m u_m) = (-d_1)u_1 + \cdots + (-d_m)u_m$ (by [[Proof of Elementary Arithmetic Properties of Vector Spaces|the scalar-negation identity]], vector distributivity, scalar associativity, and $(-1_{\mathbb{F}})d_j = -d_j$ in $\mathbb{F}$) and reordering terms via commutativity of vector addition yields:
$$
\begin{gather}
(-d_1)u_1 + \cdots + (-d_m)u_m + c_1 v_1 + \cdots + c_n v_n = 0_V \tag{5}
\end{gather}
$$
Because the basis in step 1 is linearly independent in $V$, step 5 forces $c_1 = \cdots = c_n = 0_{\mathbb{F}}$ (as well as $-d_1 = \cdots = -d_m = 0_{\mathbb{F}}$). Because the subspace operations on $\operatorname{range} T$ agree with those on $W$, $Tv_1, \dots, Tv_n$ is linearly independent in $\operatorname{range} T$.

Therefore $Tv_1, \dots, Tv_n$ is a basis of $\operatorname{range} T$, so [[Proof of Invariance of Basis Length|invariance of basis length]] gives $\dim \operatorname{range} T = n$. Combining this with $\dim V = m + n$ and $\dim \operatorname{null} T = m$ yields:
$$
\begin{gather}
\dim V = m + n = \dim \operatorname{null} T + \dim \operatorname{range} T \tag{6}
\end{gather}
$$
Step 6 completes the proof in all cases.
$$\textbf{Q.E.D.}$$