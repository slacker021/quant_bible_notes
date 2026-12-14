---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]], and let $v_1, \dots, v_n$ be a finite list of length $n \ge 0$ in $V$ (where $n = 0$ denotes the empty list $()$). Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ (a vector space by the [[Proof of Algebraic Properties of Fn|algebraic properties of $\mathbb{F}^n$]]) with the identity operator $T = I_{\mathbb{F}^2}$ and the standard basis $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—which is linearly independent, spans $\mathbb{F}^2$, and maps to itself under $I_{\mathbb{F}^2}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
Assume that $T$ is [[Chapter 2 - Null Spaces and Ranges|injective]] and that $v_1, \dots, v_n$ is linearly independent in $V$.

- **Boundary Case ($n = 0$):** When $n = 0$, the list $v_1, \dots, v_n$ is the empty list $()$, and its image list $Tv_1, \dots, Tv_n$ is likewise the empty list $()$ in $W$. By definition, the empty list $()$ is linearly independent in $W$.
- **General Case ($n \ge 1$):** Assume that $n \ge 1$, and suppose scalars $c_1, \dots, c_n \in \mathbb{F}$ satisfy:
$$
\begin{gather}
c_1 (Tv_1) + \cdots + c_n (Tv_n) = 0_W \tag{1}
\end{gather}
$$
Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] to step 1 yields:
$$
\begin{gather}
T(c_1 v_1 + \cdots + c_n v_n) = c_1 (Tv_1) + \cdots + c_n (Tv_n) = 0_W \tag{2}
\end{gather}
$$
Step 2 places $c_1 v_1 + \cdots + c_n v_n \in \operatorname{null} T$. Because $T$ is injective, the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] forces $\operatorname{null} T = \{0_V\}$, whence:
$$
\begin{gather}
c_1 v_1 + \cdots + c_n v_n = 0_V \tag{3}
\end{gather}
$$
Because $v_1, \dots, v_n$ is linearly independent in $V$, step 3 forces $c_1 = \cdots = c_n = 0_{\mathbb{F}}$. Consequently, $Tv_1, \dots, Tv_n$ is linearly independent in $W$.

---
# Proposition 2
Assume that $v_1, \dots, v_n$ spans $V$, so $V = \operatorname{span}(v_1, \dots, v_n)$.

- **Boundary Case ($n = 0$):** When $n = 0$, since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $V = \operatorname{span}(()) = \{0_V\}$, and the image list $Tv_1, \dots, Tv_n$ is the empty list $()$ in $W$. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], $\operatorname{range} T = \{T(0_V)\} = \{0_W\}$. Meanwhile, [[Proof that Span is the Smallest Containing Subspace|the same property]] gives $\operatorname{span}(()) = \{0_W\}$, so $Tv_1, \dots, Tv_n$ spans $\operatorname{range} T$.
- **General Case ($n \ge 1$):** Assume that $n \ge 1$. Because each $Tv_k$ ($1 \le k \le n$) belongs to [[Chapter 2 - Null Spaces and Ranges|$\operatorname{range} T$]] and $\operatorname{range} T$ is a subspace of $W$ because [[Proof that the Range Is a Subspace|the range is a subspace]], the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] guarantees that:
$$
\begin{gather}
\operatorname{span}(Tv_1, \dots, Tv_n) \subseteq \operatorname{range} T \tag{4}
\end{gather}
$$
For the reverse inclusion, let $w \in \operatorname{range} T$ be arbitrary. By definition of the [[Chapter 2 - Null Spaces and Ranges|range]], there exists $v \in V$ such that $Tv = w$. Because $v_1, \dots, v_n$ spans $V$, there exist scalars $c_1, \dots, c_n \in \mathbb{F}$ such that $v = c_1 v_1 + \cdots + c_n v_n$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] yields:
$$
\begin{gather}
w = Tv = T(c_1 v_1 + \cdots + c_n v_n) = c_1 (Tv_1) + \cdots + c_n (Tv_n) \in \operatorname{span}(Tv_1, \dots, Tv_n) \tag{5}
\end{gather}
$$
Step 5 establishes $\operatorname{range} T \subseteq \operatorname{span}(Tv_1, \dots, Tv_n)$, which combined with step 4 gives $\operatorname{span}(Tv_1, \dots, Tv_n) = \operatorname{range} T$. Thus $Tv_1, \dots, Tv_n$ spans $\operatorname{range} T$.
$$\textbf{Q.E.D.}$$