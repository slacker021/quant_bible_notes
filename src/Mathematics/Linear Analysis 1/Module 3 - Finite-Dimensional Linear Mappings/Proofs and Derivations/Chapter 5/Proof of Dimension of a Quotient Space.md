---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $U$ be a subspace of $V$, and let $V/U$ be the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient space]] equipped with its [[Proof of Vector Space Structure of the Quotient Space|vector space structure]] over $\mathbb{F}$, whose additive identity is $0_{V/U} = 0_V + U$. Let $\pi : V \to V/U$ denote the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient map]] $\pi(v) := v + U$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ (a vector space by [[Proof of Algebraic Properties of Fn|the algebraic properties of coordinate spaces]]) with $U = \{(x_1, x_2, 0_{\mathbb{F}}) : x_1, x_2 \in \mathbb{F}\}$—a finite-dimensional space with proper nonzero subspace $U$ and nonzero coset $(0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}) + U \neq 0_{V/U}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously (including finite-dimensionality for the second assertion).

---
### Linearity, Surjectivity, and Null Space of the Quotient Map $\pi$
1. **Linearity of $\pi$:** Let $v, w \in V$ and $\lambda \in \mathbb{F}$ be arbitrary. By the [[Chapter 5 - Products and Quotients of Vector Spaces|definitions of addition and scalar multiplication]] on $V/U$:
$$
\begin{gather}
\pi(v + w) = (v + w) + U = (v + U) + (w + U) = \pi(v) + \pi(w) \tag{1} \\[2mm]
\pi(\lambda v) = (\lambda v) + U = \lambda(v + U) = \lambda \pi(v) \tag{2}
\end{gather}
$$
   Step 1 and step 2 verify additivity and homogeneity of $\pi$, proving $\pi \in \mathcal{L}(V, V/U)$ as a [[Chapter 1 - Vector Space of Linear Maps|linear map]].
2. **Surjectivity of $\pi$:** By definition of the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient space]] $V/U$, every element of $V/U$ has the form $v + U = \pi(v)$ for some $v \in V$. Hence $\pi$ is surjective, and the [[Chapter 2 - Null Spaces and Ranges|range]] of $\pi$ satisfies $\operatorname{range} \pi = V/U$.
3. **Null Space of $\pi$:** Let $v \in V$ be arbitrary. Because the [[Proof of Vector Space Structure of the Quotient Space|additive identity]] of $V/U$ is $0_{V/U} = 0_V + U$ and $v - 0_V = v$:
$$
\begin{gather}
v \in \operatorname{null} \pi \iff \pi(v) = 0_{V/U} \iff v + U = 0_V + U \iff v - 0_V \in U \iff v \in U \tag{3}
\end{gather}
$$
   where the third equivalence holds by the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]]. Step 3 establishes $\operatorname{null} \pi = U$.

This completes the proof of the first assertion without assuming finite-dimensionality of $V$.

---
### Boundary Cases ($V = \{0_V\}$, $U = \{0_V\}$, and $U = V$)
Assume henceforth that $V$ is finite-dimensional.
1. **Zero Ambient Space ($V = \{0_V\}$):** Here $U = \{0_V\}$ and $V/U = \{0_V + U\} = \{0_{V/U}\}$, so each is a zero space with empty basis $()$. Thus $V/U$ is finite-dimensional with $\dim V = \dim U = \dim(V/U) = 0$, and $\dim(V/U) = 0 = 0 - 0 = \dim V - \dim U$.
2. **Zero Subspace ($U = \{0_V\}$, with $V \neq \{0_V\}$):** Here $\dim U = 0$, while $\pi(v) = \{v\}$ has $\operatorname{null} \pi = \{0_V\}$ and $\operatorname{range} \pi = V/\{0_V\}$; the general argument below confirms that $V/\{0_V\}$ is finite-dimensional and yields $\dim(V/\{0_V\}) = \dim V - 0 = \dim V$.
3. **Full Subspace ($U = V$, with $V \neq \{0_V\}$):** Here $\dim U = \dim V$, while $V/V = \{V\} = \{0_{V/V}\}$ (since $v - 0_V = v \in V$ implies $v + V = 0_V + V = V$ for every $v \in V$ by the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]]) has basis the empty list $()$ of length $0$, establishing that $V/V$ is finite-dimensional with $\dim(V/V) = 0 = \dim V - \dim V$.

---
### Application of the Fundamental Theorem of Linear Maps
Because the domain $V$ of $\pi \in \mathcal{L}(V, V/U)$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] guarantees that both $\operatorname{null} \pi$ and $\operatorname{range} \pi$ are finite-dimensional and satisfy:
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
