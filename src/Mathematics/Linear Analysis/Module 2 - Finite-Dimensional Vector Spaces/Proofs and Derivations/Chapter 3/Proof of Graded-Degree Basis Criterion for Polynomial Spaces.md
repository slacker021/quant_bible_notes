---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \ge 0$ be a nonnegative integer, and let $p_0, p_1, \dots, p_m \in \mathcal{P}_m(\mathbb{F})$ be polynomials satisfying $\deg p_k = k$ for every $k \in \{0, 1, \dots, m\}$. By Proposition 1 and Proposition 3 of [[Proof of Structure and Dimensionality of Polynomial Spaces]], $\mathcal{P}_m(\mathbb{F}) = \operatorname{span}(1, z, \dots, z^m)$ is a finite-dimensional vector space over $\mathbb{F}$ with additive identity the zero polynomial $0_{\mathcal{P}_m(\mathbb{F})}$ ([[Proof of Uniqueness of Additive Identity and Inverses]]). Furthermore, Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]] guarantees that $a_0 + a_1 z + \cdots + a_m z^m = 0_{\mathcal{P}_m(\mathbb{F})}$ forces $a_0 = \cdots = a_m = 0_{\mathbb{F}}$, so the standard monomial list $1, z, \dots, z^m$ of length $m + 1$ is linearly independent and spans $\mathcal{P}_m(\mathbb{F})$, making it a basis of $\mathcal{P}_m(\mathbb{F})$; hence [[Proof of Invariance of Basis Length]] gives $\dim \mathcal{P}_m(\mathbb{F}) = m + 1$. Taking $m = 2$ over $\mathbb{F}$ with $p_0(z) = 1_{\mathbb{F}}$, $p_1(z) = z + 1_{\mathbb{F}}$, and $p_2(z) = z^2 + z + 1_{\mathbb{F}}$ (having degrees $0$, $1$, and $2$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($m = 0$)
When $m = 0$, $\dim \mathcal{P}_0(\mathbb{F}) = 1$, and the list consists of the single polynomial $p_0 \in \mathcal{P}_0(\mathbb{F})$ satisfying $\deg p_0 = 0$. Because the zero polynomial has degree $-\infty \neq 0$ by Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]], $p_0 \neq 0_{\mathcal{P}_0(\mathbb{F})}$. By Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]], the length-$1$ list $p_0$ is linearly independent in $\mathcal{P}_0(\mathbb{F})$. Because its length $1$ equals $\dim \mathcal{P}_0(\mathbb{F}) = 1$, [[Proof that a Linearly Independent List of Full Dimension is a Basis]] guarantees that $p_0$ is a basis of $\mathcal{P}_0(\mathbb{F})$.

---
### General Case ($m \ge 1$)
Assume henceforth that $m \ge 1$. For each $k \in \{0, 1, \dots, m\}$, because $\deg p_k = k$, Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]] ensures that $p_k$ admits a unique coefficient expansion:
$$
\begin{gather}
p_k(z) = \sum_{j=0}^k a_{k,j} z^j \quad \forall z \in \mathbb{F}, \quad \text{with } a_{k,k} \in \mathbb{F} \setminus \{0_{\mathbb{F}}\} \tag{1}
\end{gather}
$$
To verify linear independence of $p_0, p_1, \dots, p_m$ in $\mathcal{P}_m(\mathbb{F})$, suppose scalars $c_0, c_1, \dots, c_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
c_0 p_0 + c_1 p_1 + \cdots + c_m p_m = 0_{\mathcal{P}_m(\mathbb{F})} \tag{2}
\end{gather}
$$
Assume for contradiction that the index set $S := \{k \in \{0, 1, \dots, m\} : c_k \neq 0_{\mathbb{F}}\}$ is non-empty. Then $\{m + 1 - k : k \in S\}$ is a non-empty subset of $\mathbb{N}$, which possesses a least element by Proposition 7 of [[Proof of the Properties of Natural Numbers]]; hence $S$ possesses a largest element $d := \max S \in \{0, 1, \dots, m\}$, satisfying $c_d \neq 0_{\mathbb{F}}$ and $c_k = 0_{\mathbb{F}}$ for all $k > d$.

Applying Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]] ($0_{\mathbb{F}} p_k = 0_{\mathcal{P}_m(\mathbb{F})}$) eliminates all terms with $k > d$ in step 2. Padding $a_{k,j} := 0_{\mathbb{F}}$ for $k < j \le d$ and substituting step 1 for $0 \le k \le d$ gives for every $z \in \mathbb{F}$:
$$
\begin{gather}
0_{\mathbb{F}} = \sum_{k=0}^d c_k p_k(z) = \sum_{k=0}^d c_k \sum_{j=0}^d a_{k,j} z^j = \sum_{j=0}^{d-1} \left(\sum_{k=j}^d c_k a_{k,j}\right) z^j + (c_d a_{d,d}) z^d \tag{3}
\end{gather}
$$
(where the sum $\sum_{j=0}^{d-1}$ is empty when $d = 0$, reducing step 3 to $c_0 a_{0,0} = 0_{\mathbb{F}}$). Applying coefficient uniqueness for the zero polynomial from Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]] to step 3 forces the coefficient of $z^d$ to vanish:
$$
\begin{gather}
c_d a_{d,d} = 0_{\mathbb{F}} \tag{4}
\end{gather}
$$
Because $a_{d,d} \neq 0_{\mathbb{F}}$ by step 1, multiplying step 4 by $a_{d,d}^{-1} \in \mathbb{F}$ forces $c_d = 0_{\mathbb{F}}$, contradicting $c_d \neq 0_{\mathbb{F}}$.

Consequently, $S = \emptyset$, so $c_0 = c_1 = \cdots = c_m = 0_{\mathbb{F}}$, proving that $p_0, p_1, \dots, p_m$ is linearly independent in $\mathcal{P}_m(\mathbb{F})$. Because $p_0, p_1, \dots, p_m$ has length $m + 1 = \dim \mathcal{P}_m(\mathbb{F})$, [[Proof that a Linearly Independent List of Full Dimension is a Basis]] establishes that $p_0, p_1, \dots, p_m$ is a basis of $\mathcal{P}_m(\mathbb{F})$.
$$\textbf{Q.E.D.}$$