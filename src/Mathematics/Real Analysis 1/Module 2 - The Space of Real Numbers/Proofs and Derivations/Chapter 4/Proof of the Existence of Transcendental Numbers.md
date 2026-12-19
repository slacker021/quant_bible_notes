---
dg-publish: true
---
Let $\mathbb{A} \subset \mathbb{R}$ denote the set of all real algebraic numbers, and let $\mathbb{T} := \mathbb{R} \setminus \mathbb{A}$ denote the set of real transcendental numbers. By definition, $\mathbb{A}$ and $\mathbb{T}$ form a disjoint union:
$$
\begin{gather}
\mathbb{R} = \mathbb{A} \cup \mathbb{T}, \qquad \mathbb{A} \cap \mathbb{T} = \emptyset \tag{1}
\end{gather}
$$
By the [[Proof of the Countability of the Algebraic Numbers|Proposition on the Countability of the Algebraic Numbers]], the set $\mathbb{A}$ is countable. If $\mathbb{T}$ were at most countable, then (1) would express $\mathbb{R}$ as the union of two at most countable sets, forcing $\mathbb{R}$ to be at most countable (and hence countable, since $\mathbb{A} \subset \mathbb{R}$ is infinite) by the [[Proof of the Union of Countable Sets|Proposition on the Union of Countable Sets]]. This directly contradicts the [[Proof of the Uncountability of the Real Numbers|Theorem on the Uncountability of the Real Numbers]]. Thus, $\mathbb{T}$ is uncountable (and in particular non-empty).

Furthermore, fix any transcendental number $t_0 \in \mathbb{T}$ and define $S := \{ t_n := t_0 + n \mid n \in \mathbb{N} \}$. The elements $t_n$ are pairwise distinct ($t_0 + m = t_0 + n \implies m = n$) and satisfy $t_n \in \mathbb{T}$ for every $n \in \mathbb{N}$: if $P(t_0 + n) = 0$ for a non-constant polynomial $P \in \mathbb{Z}[x]$ of degree $d \ge 1$, then $Q(x) := P(x + n) \in \mathbb{Z}[x]$ has the same non-zero leading coefficient $a_d$ and satisfies $Q(t_0) = 0$, contradicting $t_0 \in \mathbb{T}$. Enumerating the countable set of algebraic numbers as a sequence of pairwise distinct elements $\mathbb{A} = \{a_1, a_2, a_3, \dots\}$ via a bijection $\mathbb{N} \to \mathbb{A}$ allows the construction of a mapping $h: \mathbb{R} \to \mathbb{T}$ defined by:
$$
\begin{gather}
h(x) := \begin{cases}
t_{2n - 1} & \text{if } x = a_n \in \mathbb{A} \ \ (n \in \mathbb{N}) \\[2mm]
t_{2n} & \text{if } x = t_n \in S \ \ (n \in \mathbb{N}) \\[2mm]
x & \text{if } x \in \mathbb{T} \setminus S
\end{cases} \tag{2}
\end{gather}
$$
Because $\mathbb{A}$, $S$, and $\mathbb{T} \setminus S$ form a partition of $\mathbb{R}$, and their images $\{t_{2n-1} \mid n \in \mathbb{N}\}$, $\{t_{2n} \mid n \in \mathbb{N}\}$, and $\mathbb{T} \setminus S$ form a partition of $\mathbb{T}$ onto which each branch of (2) is bijective, $h: \mathbb{R} \to \mathbb{T}$ is a bijection. Therefore, the set of real transcendental numbers $\mathbb{T}$ has the cardinality of the continuum $\mathfrak{c}$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
