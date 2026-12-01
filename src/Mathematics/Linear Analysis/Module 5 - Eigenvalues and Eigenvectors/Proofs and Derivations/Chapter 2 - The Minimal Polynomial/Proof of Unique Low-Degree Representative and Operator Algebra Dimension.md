---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ of degree $m := \deg p_T \ge 0$ ([[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]), and define $\mathcal{E}_T := \{q(T) : q \in \mathcal{P}(\mathbb{F})\} \subseteq \mathcal{L}(V)$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (0_{\mathbb{F}}, x_1)$ and $q(z) := z^3 + 3z + 1_{\mathbb{F}}$—where $p_T(z) = z^2$ ($m = 2$), $r(z) = 3z + 1_{\mathbb{F}}$ is the unique representative with $\deg r < 2$, and $I_V, T$ is a basis of $\mathcal{E}_T$ of dimension $2$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Part 1 (Unique Low-Degree Representative)
Let $q \in \mathcal{P}(\mathbb{F})$ be arbitrary.

**Existence:**
Because $p_T$ is monic, $p_T \neq 0_{\mathcal{P}(\mathbb{F})}$. By [[Proof of the Division Algorithm for Polynomials]], there exist polynomials $s, r \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
q = p_T s + r \qquad \text{and} \qquad \deg r < \deg p_T = m. \tag{1}
\end{gather}
Evaluating step 1 at $T$ via parts 1 and 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and using $p_T(T) = 0_{\mathcal{L}(V)}$ yields:
$$
\begin{gather}
q(T) = p_T(T)s(T) + r(T) = 0_{\mathcal{L}(V)} s(T) + r(T) = r(T). \tag{2}
\end{gather}
Step 1 and step 2 establish existence of $r$.

**Uniqueness:**
Suppose $r_1, r_2 \in \mathcal{P}(\mathbb{F})$ both satisfy $r_1(T) = q(T) = r_2(T)$ with $\deg r_1 < m$ and $\deg r_2 < m$. By part 1 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]:
$$
\begin{gather}
(r_1 - r_2)(T) = r_1(T) - r_2(T) = q(T) - q(T) = 0_{\mathcal{L}(V)}. \tag{3}
\end{gather}
By [[Proof of Divisibility Characterization of Annihilating Polynomials]] applied to step 3, $p_T$ divides $r_1 - r_2$, so $r_1 - r_2 = p_T h$ for some $h \in \mathcal{P}(\mathbb{F})$. If $r_1 - r_2 \neq 0_{\mathcal{P}(\mathbb{F})}$, then $h \neq 0_{\mathcal{P}(\mathbb{F})}$, so [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]] gives:
$$
\begin{gather}
\deg(r_1 - r_2) = \deg p_T + \deg h \ge m. \tag{4}
\end{gather}
On the other hand, because $\deg r_1 < m$ and $\deg r_2 < m$, every nonzero coefficient of $r_1 - r_2$ has index strictly less than $m$, giving $\deg(r_1 - r_2) \le \max\{\deg r_1, \deg r_2\} < m$, which contradicts step 4. Therefore $r_1 - r_2 = 0_{\mathcal{P}(\mathbb{F})}$, proving $r_1 = r_2$.

---
### Part 2 (Subspace Structure and Dimension of $\mathcal{E}_T$)
By part 1 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], the map $\Phi_T : \mathcal{P}(\mathbb{F}) \to \mathcal{L}(V)$ defined by $\Phi_T(q) := q(T)$ is linear. Because $\mathcal{E}_T = \operatorname{range} \Phi_T$, [[Proof that the Range Is a Subspace]] guarantees that $\mathcal{E}_T$ is a subspace of $\mathcal{L}(V)$.

**Boundary Case ($m = 0$):**
If $m = \deg p_T = 0$, then $p_T = 1_{\mathbb{F}}$, so $I_V = p_T(T) = 0_{\mathcal{L}(V)}$. For any $q \in \mathcal{P}(\mathbb{F})$, Part 1 (or $q(T) = I_V q(T) = 0_{\mathcal{L}(V)} q(T) = 0_{\mathcal{L}(V)}$) gives $q(T) = 0_{\mathcal{L}(V)}$. Hence $\mathcal{E}_T = \{0_{\mathcal{L}(V)}\}$, whose dimension is $0 = m = \deg p_T$ ([[Chapter 3 - Dimension]]).

**Main Case ($m \ge 1$):**
Consider the list $\mathcal{B} := (I_V, T, T^2, \dots, T^{m-1})$ of length $m$ in $\mathcal{E}_T$ (each $T^k = (z^k)(T)$ belongs to $\mathcal{E}_T$).

1. **Spanning:** Let $A \in \mathcal{E}_T$ be arbitrary, so $A = q(T)$ for some $q \in \mathcal{P}(\mathbb{F})$. By Part 1, there exists $r \in \mathcal{P}(\mathbb{F})$ with $q(T) = r(T)$ and $\deg r < m$. Writing $r(z) = \sum_{k=0}^{m-1} a_k z^k$ ($a_k \in \mathbb{F}$, where $r = 0_{\mathcal{P}(\mathbb{F})}$ corresponds to $a_0 = \cdots = a_{m-1} = 0_{\mathbb{F}}$) gives:
$$
\begin{gather}
A = q(T) = r(T) = \sum_{k=0}^{m-1} a_k T^k \in \operatorname{span}(I_V, T, \dots, T^{m-1}). \tag{5}
\end{gather}
   Step 5 shows that $\mathcal{B}$ spans $\mathcal{E}_T$.
2. **Linear Independence:** Suppose scalars $c_0, c_1, \dots, c_{m-1} \in \mathbb{F}$ satisfy:
$$
\begin{gather}
c_0 I_V + c_1 T + \cdots + c_{m-1} T^{m-1} = 0_{\mathcal{L}(V)}. \tag{6}
\end{gather}
   Define $r(z) := \sum_{k=0}^{m-1} c_k z^k \in \mathcal{P}(\mathbb{F})$. Then step 6 reads $r(T) = 0_{\mathcal{L}(V)}$ and $\deg r < m$. Because the zero polynomial $0_{\mathcal{P}(\mathbb{F})}$ also satisfies $0_{\mathcal{P}(\mathbb{F})}(T) = 0_{\mathcal{L}(V)}$ and $\deg 0_{\mathcal{P}(\mathbb{F})} = -\infty < m$, uniqueness in Part 1 (applied to $q = 0_{\mathcal{P}(\mathbb{F})}$) forces $r = 0_{\mathcal{P}(\mathbb{F})}$. By [[Proof of Structure and Dimensionality of Polynomial Spaces]], $c_0 = c_1 = \cdots = c_{m-1} = 0_{\mathbb{F}}$, proving linear independence of $\mathcal{B}$.

Thus $\mathcal{B} = (I_V, T, \dots, T^{m-1})$ is a basis of $\mathcal{E}_T$, whence $\dim \mathcal{E}_T = m = \deg p_T$ ([[Chapter 3 - Dimension]]).
$$\textbf{Q.E.D.}$$
