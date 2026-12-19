---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $S, T \in \mathcal{L}(V, W)$ be [[Chapter 1 - Vector Space of Linear Maps|linear maps]]. Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ using its [[Proof of Algebraic Properties of Fn|standard vector space properties]] with $S(x_1, x_2) := ((1_{\mathbb{F}} + 1_{\mathbb{F}})x_1, 0_{\mathbb{F}})$ and $T(x_1, x_2) := (x_1, 0_{\mathbb{F}})$—where $\operatorname{null} S = \operatorname{null} T = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$, $\operatorname{range} S = \operatorname{range} T = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$, $\dim \operatorname{null} S = \dim \operatorname{null} T = 1$, and $S = E_2 T E_1$ holds with the invertible operators $E_1 := I_{\mathbb{F}^2}$ and $E_2(y_1, y_2) := ((1_{\mathbb{F}} + 1_{\mathbb{F}})y_1, y_2)$—supplies an explicit non-degenerate witness satisfying the hypotheses and conclusions of all three propositions simultaneously.

---
# Proposition 1
Assume that $W$ is finite-dimensional (without assuming $V$ is finite-dimensional). Then $\operatorname{null} S = \operatorname{null} T$ if and only if there exists an invertible operator $E \in \mathcal{L}(W)$ such that $S = ET$.

##### Converse Direction ($S = ET$ with $E$ Invertible $\implies \operatorname{null} S = \operatorname{null} T$)
Assume that $S = ET$ for some [[Chapter 4 - Invertibility and Isomorphisms|invertible]] $E \in \mathcal{L}(W)$, and let $E^{-1} \in \mathcal{L}(W)$ be its [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]]. By [[Proof of Algebraic Properties of Products of Linear Maps|associativity and identity laws for linear map products]]:
$$
\begin{gather}
E^{-1} S = E^{-1}(ET) = (E^{-1} E)T = I_W T = T \tag{1}
\end{gather}
$$
If $v \in \operatorname{null} T$, then $Tv = 0_W$, so $Sv = E(Tv) = E(0_W) = 0_W$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], placing $v \in \operatorname{null} S$. Conversely, if $v \in \operatorname{null} S$, then $Sv = 0_W$, so step 1 yields $Tv = (E^{-1} S)v = E^{-1}(Sv) = E^{-1}(0_W) = 0_W$, placing $v \in \operatorname{null} T$. Hence $\operatorname{null} S = \operatorname{null} T$.

##### Forward Direction ($\operatorname{null} S = \operatorname{null} T \implies S = ET$ for Invertible $E \in \mathcal{L}(W)$)
Assume that $\operatorname{null} S = \operatorname{null} T$.

- **Boundary Case ($T = 0_{\mathcal{L}(V, W)}$, including $V = \{0_V\}$ or $W = \{0_W\}$):** Here $\operatorname{null} S = \operatorname{null} T = V$, forcing $S = 0_{\mathcal{L}(V, W)}$. Taking $E := I_W \in \mathcal{L}(W)$ (invertible with inverse $I_W$) satisfies $(ET)v = I_W(0_W) = 0_W = Sv$ for all $v \in V$, whence $S = ET$.
- **General Case ($T \neq 0_{\mathcal{L}(V, W)}$, so $V \neq \{0_V\}$ and $W \neq \{0_W\}$):** Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional space $W$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional space is finite-dimensional]], so $\operatorname{range} T$ is finite-dimensional. Because $T \neq 0_{\mathcal{L}(V, W)}$, $\operatorname{range} T \neq \{0_W\}$, so $\operatorname{range} T$ admits a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $w_1, \dots, w_m$ with $m \ge 1$, which [[Proof that Span is the Smallest Containing Subspace|spans]] $\operatorname{range} T$. For each $k \in \{1, \dots, m\}$, choose $v_k \in V$ such that $Tv_k = w_k$.

  To see that $Sv_1, \dots, Sv_m$ is linearly independent in $W$, suppose scalars $c_1, \dots, c_m \in \mathbb{F}$ satisfy $\sum_{k=1}^m c_k (Sv_k) = 0_W$. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity on linear combinations]], $S\!\left(\sum_{k=1}^m c_k v_k\right) = 0_W$, placing $\sum_{k=1}^m c_k v_k \in \operatorname{null} S = \operatorname{null} T$. Applying $T$ gives:
$$
\begin{gather}
0_W = T\!\left(\sum_{k=1}^m c_k v_k\right) = \sum_{k=1}^m c_k (Tv_k) = \sum_{k=1}^m c_k w_k \tag{2}
\end{gather}
$$
  Because $w_1, \dots, w_m$ is linearly independent, step 2 forces $c_1 = \dots = c_m = 0_{\mathbb{F}}$, proving linear independence of $Sv_1, \dots, Sv_m$ in $W$.

  Because $W$ is finite-dimensional, we can [[Proof that Every Linearly Independent List Extends to a Basis|extend]] $w_1, \dots, w_m$ to a basis $w_1, \dots, w_m, y_1, \dots, y_r$ ($r \ge 0$) of $W$, and extend $Sv_1, \dots, Sv_m$ to a basis $Sv_1, \dots, Sv_m, z_1, \dots, z_s$ ($s \ge 0$) of $W$. By [[Proof of Invariance of Basis Length|invariance of basis length]], $m + r = \dim W = m + s$, forcing $r = s$. By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], define $E \in \mathcal{L}(W)$ uniquely by:
$$
\begin{gather}
Ew_k := Sv_k \quad (1 \le k \le m), \qquad Ey_j := z_j \quad (1 \le j \le r \text{ when } r \ge 1) \tag{3}
\end{gather}
$$
  Because $E$ maps a basis of $W$ onto a basis of $W$, the [[Proof of Basis-Mapping Characterization of Invertible Operators|basis-mapping characterization of invertibility]] certifies that $E$ is invertible. Finally, let $v \in V$ be arbitrary. Because $Tv \in \operatorname{range} T = \operatorname{span}(w_1, \dots, w_m)$, there exist scalars $a_1, \dots, a_m \in \mathbb{F}$ such that $Tv = \sum_{k=1}^m a_k w_k = T\!\left(\sum_{k=1}^m a_k v_k\right)$, whence $v - \sum_{k=1}^m a_k v_k \in \operatorname{null} T = \operatorname{null} S$. Applying $S$ and step 3 yields:
$$
\begin{gather}
0_W = S\!\left(v - \sum_{k=1}^m a_k v_k\right) = Sv - \sum_{k=1}^m a_k (Sv_k) = Sv - \sum_{k=1}^m a_k (Ew_k) = Sv - E(Tv) \tag{4}
\end{gather}
$$
  Step 4 proves $Sv = (ET)v$ for every $v \in V$, giving $S = ET$ by [[Chapter 4 - Functions and Cardinality|function equality]].

---
# Proposition 2
Assume that $V$ is finite-dimensional (without assuming $W$ is finite-dimensional). Then $\operatorname{range} S = \operatorname{range} T$ if and only if there exists an invertible operator $E \in \mathcal{L}(V)$ such that $S = TE$.

##### Converse Direction ($S = TE$ with $E$ Invertible $\implies \operatorname{range} S = \operatorname{range} T$)
Assume that $S = TE$ for some invertible $E \in \mathcal{L}(V)$, with [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]] $E^{-1} \in \mathcal{L}(V)$. Then $SE^{-1} = (TE)E^{-1} = T$ by [[Proof of Algebraic Properties of Products of Linear Maps|associativity and identity laws for linear map products]]. For any $w \in \operatorname{range} S$, writing $w = Sv = T(Ev)$ with $Ev \in V$ places $w \in \operatorname{range} T$; conversely, for any $w \in \operatorname{range} T$, writing $w = Tv = S(E^{-1} v)$ with $E^{-1} v \in V$ places $w \in \operatorname{range} S$. Thus $\operatorname{range} S = \operatorname{range} T$.

##### Forward Direction ($\operatorname{range} S = \operatorname{range} T \implies S = TE$ for Invertible $E \in \mathcal{L}(V)$)
Assume that $\operatorname{range} S = \operatorname{range} T$.

- **Boundary Case ($V = \{0_V\}$ or $\operatorname{range} S = \operatorname{range} T = \{0_W\}$):** In either case, $S = 0_{\mathcal{L}(V, W)} = T$. Setting $E := I_V \in \mathcal{L}(V)$ (invertible with inverse $I_V$) satisfies $S = TE$.
- **General Case ($V \neq \{0_V\}$ and $\operatorname{range} S = \operatorname{range} T \neq \{0_W\}$):** Because $V$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] guarantees that $\operatorname{range} T = \operatorname{range} S$ is finite-dimensional of dimension $r := \dim \operatorname{range} T = \dim \operatorname{range} S \ge 1$, and that $\operatorname{null} S$ and $\operatorname{null} T$ are finite-dimensional with:
$$
\begin{gather}
\dim \operatorname{null} S = \dim V - \dim \operatorname{range} S = \dim V - \dim \operatorname{range} T = \dim \operatorname{null} T \tag{5}
\end{gather}
$$
  Set $m := \dim \operatorname{null} S = \dim \operatorname{null} T \ge 0$, so $\dim V = r + m$. Select a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $w_1, \dots, w_r$ of $\operatorname{range} T = \operatorname{range} S$ (of length $r$ by [[Proof of Invariance of Basis Length|invariance of basis length]]), and for each $k \in \{1, \dots, r\}$, choose $u_k, v_k \in V$ such that $Tu_k = w_k$ and $Sv_k = w_k$.

  If $m = 0$, then $\operatorname{null} T = \{0_V\} = \operatorname{null} S$, and both $u_1, \dots, u_r$ and $v_1, \dots, v_r$ are linearly independent lists in $V$ of length $r = \dim V$: indeed, $\sum_{k=1}^r a_k u_k = 0_V$ gives $\sum_{k=1}^r a_k w_k = T(0_V) = 0_W$ and hence $a_1 = \dots = a_r = 0_{\mathbb{F}}$, and analogously for $v_1, \dots, v_r$. Since each is a [[Proof that a Linearly Independent List of Full Dimension is a Basis|linearly independent list of full dimension]], both $u_1, \dots, u_r$ and $v_1, \dots, v_r$ are bases of $V$.

  If $m \ge 1$, choose a basis $x_1, \dots, x_m$ of $\operatorname{null} T$ and a basis $y_1, \dots, y_m$ of $\operatorname{null} S$. If scalars $a_1, \dots, a_r, b_1, \dots, b_m \in \mathbb{F}$ satisfy $\sum_{k=1}^r a_k u_k + \sum_{j=1}^m b_j x_j = 0_V$, applying $T$ yields $\sum_{k=1}^r a_k w_k = 0_W$, forcing $a_1 = \dots = a_r = 0_{\mathbb{F}}$, which reduces the relation to $\sum_{j=1}^m b_j x_j = 0_V$ and hence forces $b_1 = \dots = b_m = 0_{\mathbb{F}}$. Thus $u_1, \dots, u_r, x_1, \dots, x_m$ is linearly independent of length $r + m = \dim V$, so [[Proof that a Linearly Independent List of Full Dimension is a Basis|it is a basis]] of $V$; identically, $v_1, \dots, v_r, y_1, \dots, y_m$ is a basis of $V$.

  In both cases ($m = 0$ and $m \ge 1$), the [[Proof of the Linear Map Lemma|Linear Map Lemma]] defines a unique operator $E \in \mathcal{L}(V)$ by:
$$
\begin{gather}
Ev_k := u_k \quad (1 \le k \le r), \qquad Ey_j := x_j \quad (1 \le j \le m \text{ when } m \ge 1) \tag{6}
\end{gather}
$$
  Because $E$ maps a basis of $V$ onto a basis of $V$, the [[Proof of Basis-Mapping Characterization of Invertible Operators|basis-mapping characterization of invertibility]] ensures that $E$ is invertible. On this basis of $V$, step 6 yields $(TE)v_k = Tu_k = w_k = Sv_k$ ($1 \le k \le r$) and $(TE)y_j = Tx_j = 0_W = Sy_j$ ($1 \le j \le m$ when $m \ge 1$). By the uniqueness clause of the [[Proof of the Linear Map Lemma|Linear Map Lemma]], $S = TE$.

---
# Proposition 3
Assume that both $V$ and $W$ are finite-dimensional. Then there exist invertible operators $E_1 \in \mathcal{L}(V)$ and $E_2 \in \mathcal{L}(W)$ such that $S = E_2 T E_1$ if and only if $\dim \operatorname{null} S = \dim \operatorname{null} T$.

##### Forward Direction ($S = E_2 T E_1$ with $E_1, E_2$ Invertible $\implies \dim \operatorname{null} S = \dim \operatorname{null} T$)
Assume that $S = E_2 T E_1$ with invertible $E_1 \in \mathcal{L}(V)$ and $E_2 \in \mathcal{L}(W)$. Since [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertible linear maps are bijective]], $E_1$ and $E_2$ are injective and surjective, with [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverses]] $E_1^{-1} \in \mathcal{L}(V)$ and $E_2^{-1} \in \mathcal{L}(W)$. For any $v \in V$:
$$
\begin{gather}
Sv = 0_W \iff E_2(T(E_1 v)) = 0_W \iff T(E_1 v) = E_2^{-1}(0_W) = 0_W \tag{7}
\end{gather}
$$
where the last equivalence uses [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] and $E_2^{-1} E_2 = I_W$. Thus $v \in \operatorname{null} S$ if and only if $E_1 v \in \operatorname{null} T$.

Because $\operatorname{null} S$ and $\operatorname{null} T$ are [[Proof that the Null Space Is a Subspace|subspaces]] of the finite-dimensional space $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|they are finite-dimensional]]. If $\operatorname{null} S = \{0_V\}$, then step 7 forces $\operatorname{null} T = \{E_1(0_V)\} = \{0_V\}$, so $\dim \operatorname{null} S = 0 = \dim \operatorname{null} T$. Otherwise, choose a basis $u_1, \dots, u_m$ of $\operatorname{null} S$ ($m \ge 1$). By step 7, $E_1 u_1, \dots, E_1 u_m \in \operatorname{null} T$. Because $E_1$ is injective, [[Proof of Image Preservation of Linear Independence and Spanning Lists|injectivity preserves linear independence]], so $E_1 u_1, \dots, E_1 u_m$ is linearly independent in $V$ (and hence in $\operatorname{null} T$). Moreover, for any $z \in \operatorname{null} T$, step 7 applied to $v := E_1^{-1} z$ gives $S(E_1^{-1} z) = E_2(Tz) = 0_W$, so $E_1^{-1} z \in \operatorname{null} S = \operatorname{span}(u_1, \dots, u_m)$; writing $E_1^{-1} z = \sum_{k=1}^m c_k u_k$ and applying $E_1$ yields $z = \sum_{k=1}^m c_k (E_1 u_k)$. Thus $E_1 u_1, \dots, E_1 u_m$ is a basis of $\operatorname{null} T$, giving $\dim \operatorname{null} T = m = \dim \operatorname{null} S$ by [[Proof of Invariance of Basis Length|invariance of basis length]].

##### Converse Direction ($\dim \operatorname{null} S = \dim \operatorname{null} T \implies S = E_2 T E_1$ for Invertible $E_1, E_2$)
Assume that $\dim \operatorname{null} S = \dim \operatorname{null} T$. By the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]]:
$$
\begin{gather}
\dim \operatorname{range} S = \dim V - \dim \operatorname{null} S = \dim V - \dim \operatorname{null} T = \dim \operatorname{range} T \tag{8}
\end{gather}
$$
Set $m := \dim \operatorname{null} S = \dim \operatorname{null} T \ge 0$ and $r := \dim \operatorname{range} S = \dim \operatorname{range} T \ge 0$, so $\dim V = m + r$.

- **Boundary Case ($V = \{0_V\}$, $W = \{0_W\}$, or $r = 0$):** If $V = \{0_V\}$ or $W = \{0_W\}$, or if $r = 0$ (meaning $\operatorname{range} S = \{0_W\} = \operatorname{range} T$), then $S = 0_{\mathcal{L}(V, W)} = T$. Taking $E_1 := I_V \in \mathcal{L}(V)$ and $E_2 := I_W \in \mathcal{L}(W)$ (both invertible) yields $E_2 T E_1 = S$.
- **General Case ($r \ge 1$, hence $V \neq \{0_V\}$ and $W \neq \{0_W\}$):**
  - If $m = 0$, then $\operatorname{null} S = \{0_V\} = \operatorname{null} T$, so $r = \dim V \ge 1$; let $v_1, \dots, v_r$ and $y_1, \dots, y_r$ both be a basis of $V$ (e.g., the same [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] of $V$).
  - If $m \ge 1$, choose bases $u_1, \dots, u_m$ of $\operatorname{null} S$ and $x_1, \dots, x_m$ of $\operatorname{null} T$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending]] each yields bases $u_1, \dots, u_m, v_1, \dots, v_r$ and $x_1, \dots, x_m, y_1, \dots, y_r$ of $V$, where each extension has length $\dim V - m = r$ by [[Proof of Invariance of Basis Length|invariance of basis length]].

  By the basis construction in the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]], $Sv_1, \dots, Sv_r$ is a basis of $\operatorname{range} S$ and $Ty_1, \dots, Ty_r$ is a basis of $\operatorname{range} T$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending]] these lists in $W$ yields bases $Sv_1, \dots, Sv_r, w_1, \dots, w_s$ and $Ty_1, \dots, Ty_r, z_1, \dots, z_s$ of $W$ (both extensions have length $s := \dim W - r \ge 0$ by [[Proof of Invariance of Basis Length|invariance of basis length]]).

  By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], define $E_1 \in \mathcal{L}(V)$ and $E_2 \in \mathcal{L}(W)$ uniquely by:
$$
\begin{align}
E_1 u_j &:= x_j \quad (1 \le j \le m \text{ when } m \ge 1), \qquad E_1 v_k := y_k \quad (1 \le k \le r), \\[2mm]
E_2(Ty_k) &:= Sv_k \quad (1 \le k \le r), \qquad E_2 z_l := w_l \quad (1 \le l \le s \text{ when } s \ge 1) \tag{9}
\end{align}
$$
  Because $E_1$ maps a basis of $V$ onto a basis of $V$ and $E_2$ maps a basis of $W$ onto a basis of $W$, the [[Proof of Basis-Mapping Characterization of Invertible Operators|basis-mapping characterization of invertibility]] certifies that both $E_1$ and $E_2$ are invertible. Evaluating $E_2 T E_1$ on the basis of $V$ using step 9 yields $(E_2 T E_1)u_j = E_2(T x_j) = E_2(0_W) = 0_W = S u_j$ ($1 \le j \le m$ when $m \ge 1$) and $(E_2 T E_1)v_k = E_2(T y_k) = Sv_k$ ($1 \le k \le r$). By the uniqueness clause of the [[Proof of the Linear Map Lemma|Linear Map Lemma]], $S = E_2 T E_1$.
$$\textbf{Q.E.D.}$$