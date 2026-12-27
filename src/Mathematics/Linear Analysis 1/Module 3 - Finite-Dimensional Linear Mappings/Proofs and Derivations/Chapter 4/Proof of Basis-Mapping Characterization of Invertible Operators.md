---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (a [[Proof of Algebraic Properties of Fn|vector space]]) with $T(x_1, x_2) := (x_1 + x_2, x_2)$—which is invertible and maps the standard basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$ onto the basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (1_{\mathbb{F}}, 1_{\mathbb{F}})$ of $\mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all three equivalent conditions simultaneously.

---
### Boundary Case ($n = 0$)
Suppose that $n = \dim V = 0$. Because $V$ is finite-dimensional, it [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses a basis]] of [[Proof of Invariance of Basis Length|length]] $n = 0$, namely the empty list $()$; hence $V = \operatorname{span}(()) = \{0_V\}$, and by [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]], $()$ is the unique basis of $V$. Because $T(0_V) = 0_V$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], $T = I_{\{0_V\}}$ is invertible with inverse $I_{\{0_V\}}$, giving (a). Moreover, the image of the empty basis $()$ under $T$ is the empty list $()$, which is the basis of $\{0_V\}$, so both (b) and (c) hold as well. Thus (a), (b), and (c) all hold simultaneously when $n = 0$.

---
### Equivalence Chain ($n \ge 1$)
Assume henceforth that $n := \dim V \ge 1$.

1. **Proof that (a) Implies (b):** Assume that $T$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]], and let $v_1, \dots, v_n$ be an arbitrary basis of $V$ (which [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|exists]] and has [[Proof of Invariance of Basis Length|length]] $n$). Since [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertibility is equivalent to bijectivity]], $T$ is both injective and surjective.
   - Because $T$ is injective and $v_1, \dots, v_n$ is linearly independent in $V$, [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of linear independence]] guarantees that $Tv_1, \dots, Tv_n$ is linearly independent in $V$.
   - Because $v_1, \dots, v_n$ spans $V$, [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of spanning lists]] guarantees that $Tv_1, \dots, Tv_n$ spans $\operatorname{range} T$. Because $T$ is surjective, $\operatorname{range} T = V$, so $Tv_1, \dots, Tv_n$ spans $V$.

   Therefore $Tv_1, \dots, Tv_n$ is both linearly independent and spans $V$, proving that $Tv_1, \dots, Tv_n$ is a [[Chapter 2 - Bases|basis]] of $V$.
2. **Proof that (b) Implies (c):** Assume that $Tv_1, \dots, Tv_n$ is a basis of $V$ for every basis $v_1, \dots, v_n$ of $V$. Because $V$ is finite-dimensional, $V$ [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses at least one basis]] $v_1, \dots, v_n$ (of [[Proof of Invariance of Basis Length|length]] $n$). Applying (b) to this basis shows that $Tv_1, \dots, Tv_n$ is a basis of $V$, establishing (c).
3. **Proof that (c) Implies (a):** Assume that there exists a basis $v_1, \dots, v_n$ of $V$ such that $Tv_1, \dots, Tv_n$ is a basis of $V$. Because $v_1, \dots, v_n$ spans $V$, [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of spanning lists]] implies that $Tv_1, \dots, Tv_n$ spans $\operatorname{range} T$, meaning:
$$
\begin{gather}
\operatorname{range} T = \operatorname{span}(Tv_1, \dots, Tv_n) \tag{1}
\end{gather}
$$
   Because $Tv_1, \dots, Tv_n$ is a basis of $V$, $\operatorname{span}(Tv_1, \dots, Tv_n) = V$, so step 1 forces $\operatorname{range} T = V$. Thus $T$ is [[Chapter 2 - Null Spaces and Ranges|surjective]]. Because $V$ is finite-dimensional and $T \in \mathcal{L}(V, V)$ maps between spaces of equal dimension $\dim V = n$, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|the equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] certifies that $T$ is invertible, establishing (a).

Combining (a) $\implies$ (b) $\implies$ (c) $\implies$ (a) establishes the equivalence of all three statements.
$$\textbf{Q.E.D.}$$