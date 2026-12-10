---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]], and let $S \in \mathcal{L}(V)$ be an [[Chapter 4 - Invertibility and Isomorphisms|invertible operator]] with [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]] $S^{-1} \in \mathcal{L}(V)$ satisfying $S^{-1} S = S S^{-1} = I_V$. Because $\mathcal{L}(V)$ is [[Proof of Algebraic Properties of Products of Linear Maps|closed under composition]], $S^{-1} T S \in \mathcal{L}(V)$. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with $T(x_1, x_2) := (x_1, 2x_2)$ and $S(x_1, x_2) := (x_1 + x_2, x_2)$—where $S^{-1}(x_1, x_2) = (x_1 - x_2, x_2)$, $(S^{-1} T S)(x_1, x_2) = (x_1 - x_2, 2x_2)$, and $\sigma(S^{-1} T S) = \{1_{\mathbb{F}}, 2\} = \sigma(T)$—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 2 First (Bijective Eigenvector Correspondence)
Let $\lambda \in \mathbb{F}$ and $v \in V$ be arbitrary, and set $w := S^{-1} v \in V$, so that $v = S(S^{-1}v) = Sw$.

First, observe the zero-preservation equivalence: because $S^{-1} \in \mathcal{L}(V)$ and $S \in \mathcal{L}(V)$ are both linear and invertible (hence [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|bijective]]), [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|zero-preservation of linear maps]] gives $S^{-1}(0_V) = 0_V$ and $S(0_V) = 0_V$, whence:
$$
\begin{gather}
v \neq 0_V \iff S^{-1} v \neq 0_V \quad \text{(equivalently, } w \neq 0_V \iff Sw \neq 0_V\text{)}. \tag{1}
\end{gather}
$$
Next, using [[Proof of Algebraic Properties of Products of Linear Maps|associativity of operator composition]], $S^{-1} S = I_V$, and [[Chapter 1 - Vector Space of Linear Maps|homogeneity]] of $S^{-1}$ and $S$:
- If $Tv = \lambda v$, then applying $S^{-1}$ gives:
$$
\begin{gather}
(S^{-1} T S)(S^{-1} v) = S^{-1} T (S S^{-1} v) = S^{-1}(Tv) = S^{-1}(\lambda v) = \lambda (S^{-1} v). \tag{2}
\end{gather}
$$
- Conversely, if $(S^{-1} T S)(S^{-1} v) = \lambda (S^{-1} v)$, then applying $S$ and using $S S^{-1} = I_V$ gives:
$$
\begin{gather}
Tv = (S S^{-1}) T (S S^{-1}) v = S\big((S^{-1} T S)(S^{-1} v)\big) = S\big(\lambda(S^{-1} v)\big) = \lambda S(S^{-1} v) = \lambda v. \tag{3}
\end{gather}
$$
Combining step 1, step 2, and step 3 establishes that for every $\lambda \in \mathbb{F}$ and $v \in V$:
$$
\begin{gather}
(v \neq 0_V \text{ and } Tv = \lambda v) \iff (S^{-1} v \neq 0_V \text{ and } (S^{-1} T S)(S^{-1} v) = \lambda (S^{-1} v)). \tag{4}
\end{gather}
$$
Step 4 directly proves the first equivalence of part 2; substituting $v = Sw$ (so $S^{-1}v = w$) yields the parenthetical equivalence simultaneously.

---
### Part 1 (Equality of Eigenvalue Sets $\sigma(S^{-1}TS) = \sigma(T)$)
Let $\lambda \in \mathbb{F}$ be arbitrary.
- If $\lambda \in \sigma(T)$, then there exists an eigenvector $v \in V \setminus \{0_V\}$ of $T$ corresponding to $\lambda$; by step 4, $S^{-1} v$ is an eigenvector of $S^{-1} T S$ corresponding to $\lambda$, placing $\lambda \in \sigma(S^{-1} T S)$.
- Conversely, if $\lambda \in \sigma(S^{-1} T S)$, then there exists an eigenvector $w \in V \setminus \{0_V\}$ of $S^{-1} T S$ corresponding to $\lambda$; setting $v := Sw$ in step 4 shows that $v$ is an eigenvector of $T$ corresponding to $\lambda$, placing $\lambda \in \sigma(T)$.

Thus $\sigma(S^{-1} T S) = \sigma(T)$.
$$\textbf{Q.E.D.}$$