---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $U$ be a subspace of $V$, and let $V/U$ be the quotient space equipped with its vector space structure over $\mathbb{F}$ ([[Chapter 5 - Products and Quotients of Vector Spaces]], [[Proof of Vector Space Structure of the Quotient Space]]), whose additive identity is $0_{V/U} = 0_V + U$. Let $\pi : V \to V/U$ denote the quotient map $\pi(v) := v + U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]). Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $U = \{(x_1, x_2, 0_{\mathbb{F}}) : x_1, x_2 \in \mathbb{F}\}$—where $\dim V = 3$, $\dim U = 2$, and $\dim(V/U) = 3 - 2 = 1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $U = \{0_V\}$, and $U = V$)
1. **Zero Ambient Space ($V = \{0_V\}$):** Here $U = \{0_V\}$ and $V/U = \{0_V + U\}$, so $\dim V = \dim U = \dim(V/U) = 0$ and $\dim(V/U) = 0 = 0 - 0 = \dim V - \dim U$.
2. **Zero Subspace ($U = \{0_V\}$, with $V \neq \{0_V\}$):** Here $\dim U = 0$, while $\pi(v) = \{v\}$ has $\operatorname{null} \pi = \{0_V\}$ and $\operatorname{range} \pi = V/\{0_V\}$; the general argument below yields $\dim(V/\{0_V\}) = \dim V - 0 = \dim V$.
3. **Full Subspace ($U = V$, with $V \neq \{0_V\}$):** Here $\dim U = \dim V$, while $V/V = \{V\} = \{0_{V/V}\}$ has basis the empty list $()$ of length $0$, giving $\dim(V/V) = 0 = \dim V - \dim V$.

---
### Linearity, Surjectivity, and Null Space of the Quotient Map $\pi$
1. **Linearity of $\pi$:** Let $v, w \in V$ and $\lambda \in \mathbb{F}$ be arbitrary. By the definitions of addition and scalar multiplication on $V/U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]):
$$
\begin{gather}
\pi(v + w) = (v + w) + U = (v + U) + (w + U) = \pi(v) + \pi(w) \tag{1} \\[2mm]
\pi(\lambda v) = (\lambda v) + U = \lambda(v + U) = \lambda \pi(v) \tag{2}
\end{gather}
$$
   Step 1 and step 2 verify additivity and homogeneity of $\pi$, proving $\pi \in \mathcal{L}(V, V/U)$ ([[Chapter 1 - Vector Space of Linear Maps]]).
2. **Surjectivity of $\pi$:** By definition of the quotient space $V/U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]), every element of $V/U$ has the form $v + U = \pi(v)$ for some $v \in V$. Hence $\operatorname{range} \pi = V/U$ ([[Chapter 2 - Null Spaces and Ranges]]).
3. **Null Space of $\pi$:** Let $v \in V$ be arbitrary. Because $0_{V/U} = 0_V + U$ ([[Proof of Vector Space Structure of the Quotient Space]]) and $v - 0_V = v$:
$$
\begin{gather}
v \in \operatorname{null} \pi \iff \pi(v) = 0_{V/U} \iff v + U = 0_V + U \iff v - 0_V \in U \iff v \in U \tag{3}
\end{gather}
$$
   where the third equivalence holds by [[Proof of Equality and Disjointness Criterion for Translates]]. Step 3 establishes $\operatorname{null} \pi = U$.

---
### Application of the Fundamental Theorem of Linear Maps
Because the domain $V$ of $\pi \in \mathcal{L}(V, V/U)$ is finite-dimensional, [[Proof of the Fundamental Theorem of Linear Maps]] guarantees that both $\operatorname{null} \pi$ and $\operatorname{range} \pi$ are finite-dimensional and satisfy:
$$
\begin{gather}
\dim V = \dim \operatorname{null} \pi + \dim \operatorname{range} \pi \tag{4}
\end{gather}
$$
Substituting $\operatorname{null} \pi = U$ from step 3 and $\operatorname{range} \pi = V/U$ into step 4 confirms that $V/U$ is finite-dimensional and satisfies:
$$
\begin{gather}
\dim V = \dim U + \dim(V/U) \tag{5}
\end{gather}
$$
Subtracting the finite integer $\dim U$ from both sides of step 5 yields $\dim(V/U) = \dim V - \dim U$.
$$\textbf{Q.E.D.}$$
