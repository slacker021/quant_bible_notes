---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $m$ be a positive integer. Denote by $V^m := V \times \cdots \times V$ the $m$-fold Cartesian product of $V$, and let $V^{(m)}$ denote the set of all $m$-linear forms on $V$, namely functions $\beta : V^m \to \mathbb{F}$ such that for every $k \in \{1, \dots, m\}$ and every fixed choice of $u_1, \dots, u_m \in V$, the single-slot map
$$
v \longmapsto \beta(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m)
$$
is a linear functional on $V$ (an element of $V'$, [[Chapter 6 - Duality]]). Equip $\mathbb{F}^{V^m}$, the set of all functions from $V^m$ to $\mathbb{F}$, with the usual pointwise vector space operations ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]): for $f, g \in \mathbb{F}^{V^m}$, $\lambda \in \mathbb{F}$, and $(v_1, \dots, v_m) \in V^m$,
$$
(f + g)(v_1, \dots, v_m) := f(v_1, \dots, v_m) + g(v_1, \dots, v_m), \qquad (\lambda f)(v_1, \dots, v_m) := \lambda f(v_1, \dots, v_m).
$$

Taking $V = \mathbb{F}^2$ (so $n = 2$), $m = 2$, and $\beta : (\mathbb{F}^2)^2 \to \mathbb{F}$ defined by $\beta\bigl((x_1, x_2), (y_1, y_2)\bigr) := x_1 y_2$ supplies an explicit **Non-Vacuity Witness**: $\beta$ is a nonzero element of $(\mathbb{F}^2)^{(2)}$ since $\beta\bigl((1, 0), (0, 1)\bigr) = 1$, and $\dim (\mathbb{F}^2)^{(2)} = 2^2 = 4$.

---
### Subspace Structure of $V^{(m)}$
Because $V^{(m)} \subseteq \mathbb{F}^{V^m}$ and $\mathbb{F}^{V^m}$ is a vector space over $\mathbb{F}$ under pointwise addition and scalar multiplication ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]), by the subspace criterion ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]) it suffices to verify that $V^{(m)}$ contains the zero function and is closed under addition and scalar multiplication.

1. **Zero element.** Let $0 : V^m \to \mathbb{F}$ denote the zero function, $0(v_1, \dots, v_m) := 0$ for all $(v_1, \dots, v_m) \in V^m$. For every $k \in \{1, \dots, m\}$ and all $u_1, \dots, u_m \in V$, the map $v \mapsto 0(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) = 0$ is the zero linear functional on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Hence $0 \in V^{(m)}$.

2. **Closure under addition.** Let $\alpha, \beta \in V^{(m)}$, fix $k \in \{1, \dots, m\}$, and fix $u_1, \dots, u_m \in V$. For all $v, w \in V$ and $\lambda \in \mathbb{F}$, linearity of $\alpha$ and $\beta$ in the $k$-th slot yields
   $$
   \begin{aligned}
   (\alpha + \beta)(u_1, \dots, u_{k-1}, v + \lambda w, u_{k+1}, \dots, u_m)
   &= \alpha(u_1, \dots, u_{k-1}, v + \lambda w, u_{k+1}, \dots, u_m) \\
   &\quad + \beta(u_1, \dots, u_{k-1}, v + \lambda w, u_{k+1}, \dots, u_m) \\
   &= \alpha(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) + \lambda \alpha(u_1, \dots, u_{k-1}, w, u_{k+1}, \dots, u_m) \\
   &\quad + \beta(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) + \lambda \beta(u_1, \dots, u_{k-1}, w, u_{k+1}, \dots, u_m) \\
   &= (\alpha + \beta)(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) \\
   &\quad + \lambda (\alpha + \beta)(u_1, \dots, u_{k-1}, w, u_{k+1}, \dots, u_m).
   \end{aligned}
   $$
   Hence $v \mapsto (\alpha + \beta)(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m)$ is a linear functional on $V$ for every $k \in \{1, \dots, m\}$, so $\alpha + \beta \in V^{(m)}$.

3. **Closure under scalar multiplication.** Let $\beta \in V^{(m)}$, $\lambda \in \mathbb{F}$, fix $k \in \{1, \dots, m\}$, and fix $u_1, \dots, u_m \in V$. For all $v, w \in V$ and $\mu \in \mathbb{F}$, linearity of $\beta$ in the $k$-th slot yields
   $$
   \begin{aligned}
   (\lambda \beta)(u_1, \dots, u_{k-1}, v + \mu w, u_{k+1}, \dots, u_m)
   &= \lambda \beta(u_1, \dots, u_{k-1}, v + \mu w, u_{k+1}, \dots, u_m) \\
   &= \lambda \bigl(\beta(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) + \mu \beta(u_1, \dots, u_{k-1}, w, u_{k+1}, \dots, u_m)\bigr) \\
   &= (\lambda \beta)(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) \\
   &\quad + \mu (\lambda \beta)(u_1, \dots, u_{k-1}, w, u_{k+1}, \dots, u_m).
   \end{aligned}
   $$
   Hence $v \mapsto (\lambda \beta)(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m)$ is a linear functional on $V$ for every $k \in \{1, \dots, m\}$, so $\lambda \beta \in V^{(m)}$.

Therefore $V^{(m)}$ is a subspace of $\mathbb{F}^{V^m}$, and hence is a vector space over $\mathbb{F}$ under pointwise addition and scalar multiplication.

---
### Explicit Isomorphism $V^{(m)} \cong \mathbb{F}^{\{1, \dots, n\}^m}$ and Dimension
Let $(e_1, \dots, e_n)$ be a basis of $V$ ([[Chapter 2 - Bases]]), and let $I := \{1, \dots, n\}^m$ be the finite set of $m$-tuples $\mathbf{j} = (j_1, \dots, j_m)$ with $j_1, \dots, j_m \in \{1, \dots, n\}$. The cardinality of $I$ is $|I| = n^m$. Equip $\mathbb{F}^I$, the set of all functions $c : I \to \mathbb{F}$, with pointwise addition and scalar multiplication ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]). For each $\mathbf{j} \in I$, define the indicator function $\mathbf{1}_{\{\mathbf{j}\}} \in \mathbb{F}^I$ by $\mathbf{1}_{\{\mathbf{j}\}}(\mathbf{k}) := 1$ if $\mathbf{k} = \mathbf{j}$ and $0$ otherwise. Every $c \in \mathbb{F}^I$ satisfies $c = \sum_{\mathbf{j} \in I} c(\mathbf{j}) \mathbf{1}_{\{\mathbf{j}\}}$, and if $\sum_{\mathbf{j} \in I} a_{\mathbf{j}} \mathbf{1}_{\{\mathbf{j}\}} = 0$, evaluating at each $\mathbf{k} \in I$ gives $a_{\mathbf{k}} = 0$. Thus $(\mathbf{1}_{\{\mathbf{j}\}})_{\mathbf{j} \in I}$ is a basis of $\mathbb{F}^I$ of length $n^m$, so $\dim \mathbb{F}^I = n^m$ ([[Chapter 3 - Dimension]]).

Define $\Phi : V^{(m)} \to \mathbb{F}^I$ by
$$
\Phi(\beta)(j_1, \dots, j_m) := \beta(e_{j_1}, \dots, e_{j_m}) \qquad \text{for all } \beta \in V^{(m)} \text{ and } (j_1, \dots, j_m) \in I.
$$
Conversely, given $c \in \mathbb{F}^I$ and any $(v_1, \dots, v_m) \in V^m$, each vector $v_r$ has a unique coordinate representation $v_r = \sum_{j_r = 1}^n x_{j_r, r} e_{j_r}$ with $x_{j_r, r} \in \mathbb{F}$ for $r \in \{1, \dots, m\}$ ([[Chapter 2 - Bases]]). Define $\beta_c : V^m \to \mathbb{F}$ by
$$
\beta_c(v_1, \dots, v_m) := \sum_{j_1 = 1}^n \cdots \sum_{j_m = 1}^n c(j_1, \dots, j_m) x_{j_1, 1} \cdots x_{j_m, m}.
$$
Uniqueness of coordinate representations ensures $\beta_c$ is well-defined.

First, verify that $\beta_c \in V^{(m)}$ for every $c \in \mathbb{F}^I$. Fix $k \in \{1, \dots, m\}$ and fix $u_r = \sum_{j_r = 1}^n x_{j_r, r} e_{j_r} \in V$ for $r \in \{1, \dots, m\} \setminus \{k\}$. Let $v = \sum_{j_k = 1}^n y_{j_k} e_{j_k} \in V$, $w = \sum_{j_k = 1}^n z_{j_k} e_{j_k} \in V$, and $\lambda \in \mathbb{F}$. Because $v + \lambda w = \sum_{j_k = 1}^n (y_{j_k} + \lambda z_{j_k}) e_{j_k}$,
$$
\begin{aligned}
\beta_c(u_1, \dots, u_{k-1}, v + \lambda w, u_{k+1}, \dots, u_m)
&= \sum_{j_1 = 1}^n \cdots \sum_{j_m = 1}^n c(j_1, \dots, j_m) x_{j_1, 1} \cdots (y_{j_k} + \lambda z_{j_k}) \cdots x_{j_m, m} \\
&= \sum_{j_1 = 1}^n \cdots \sum_{j_m = 1}^n c(j_1, \dots, j_m) x_{j_1, 1} \cdots y_{j_k} \cdots x_{j_m, m} \\
&\quad + \lambda \sum_{j_1 = 1}^n \cdots \sum_{j_m = 1}^n c(j_1, \dots, j_m) x_{j_1, 1} \cdots z_{j_k} \cdots x_{j_m, m} \\
&= \beta_c(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) + \lambda \beta_c(u_1, \dots, u_{k-1}, w, u_{k+1}, \dots, u_m).
\end{aligned}
$$
Thus $\beta_c \in V^{(m)}$, so the map $\Psi : \mathbb{F}^I \to V^{(m)}$ given by $\Psi(c) := \beta_c$ is well-defined.

Next, verify that $\Phi$ and $\Psi$ are linear maps:
- For $\alpha, \beta \in V^{(m)}$, $\lambda \in \mathbb{F}$, and $(j_1, \dots, j_m) \in I$,
  $$
  \Phi(\alpha + \lambda \beta)(j_1, \dots, j_m) = (\alpha + \lambda \beta)(e_{j_1}, \dots, e_{j_m}) = \alpha(e_{j_1}, \dots, e_{j_m}) + \lambda \beta(e_{j_1}, \dots, e_{j_m}) = \bigl(\Phi(\alpha) + \lambda \Phi(\beta)\bigr)(j_1, \dots, j_m),
  $$
  so $\Phi(\alpha + \lambda \beta) = \Phi(\alpha) + \lambda \Phi(\beta)$.
- For $c, d \in \mathbb{F}^I$, $\lambda \in \mathbb{F}$, and $v_r = \sum_{j_r = 1}^n x_{j_r, r} e_{j_r} \in V$ ($r = 1, \dots, m$),
  $$
  \beta_{c + \lambda d}(v_1, \dots, v_m) = \sum_{j_1 = 1}^n \cdots \sum_{j_m = 1}^n \bigl(c(j_1, \dots, j_m) + \lambda d(j_1, \dots, j_m)\bigr) x_{j_1, 1} \cdots x_{j_m, m} = \beta_c(v_1, \dots, v_m) + \lambda \beta_d(v_1, \dots, v_m),
  $$
  so $\Psi(c + \lambda d) = \Psi(c) + \lambda \Psi(d)$.

Finally, verify that $\Phi \circ \Psi = I_{\mathbb{F}^I}$ and $\Psi \circ \Phi = I_{V^{(m)}}$:
1. Let $c \in \mathbb{F}^I$ and $(k_1, \dots, k_m) \in I$. Writing $e_{k_r} = \sum_{j_r = 1}^n \delta_{j_r, k_r} e_{j_r}$ for each $r \in \{1, \dots, m\}$ (where $\delta_{j, k} = 1$ if $j = k$ and $0$ otherwise),
   $$
   \bigl(\Phi(\Psi(c))\bigr)(k_1, \dots, k_m) = \beta_c(e_{k_1}, \dots, e_{k_m}) = \sum_{j_1 = 1}^n \cdots \sum_{j_m = 1}^n c(j_1, \dots, j_m) \delta_{j_1, k_1} \cdots \delta_{j_m, k_m} = c(k_1, \dots, k_m).
   $$
   Hence $\Phi(\Psi(c)) = c$, so $\Phi \circ \Psi = I_{\mathbb{F}^I}$.

2. Let $\beta \in V^{(m)}$ and let $v_r = \sum_{j_r = 1}^n x_{j_r, r} e_{j_r} \in V$ for $r \in \{1, \dots, m\}$. Prove by induction on $s \in \{0, 1, \dots, m\}$ that
   $$
   \begin{gather}
   \beta(v_1, \dots, v_m) = \sum_{j_1 = 1}^n \cdots \sum_{j_s = 1}^n x_{j_1, 1} \cdots x_{j_s, s} \beta(e_{j_1}, \dots, e_{j_s}, v_{s+1}, \dots, v_m). \tag{1}
   \end{gather}
   $$
   For $s = 0$, the empty sum and empty product leave $\beta(v_1, \dots, v_m) = \beta(v_1, \dots, v_m)$. Assuming step 1 holds for $s \in \{0, \dots, m-1\}$, substituting $v_{s+1} = \sum_{j_{s+1} = 1}^n x_{j_{s+1}, s+1} e_{j_{s+1}}$ and applying linearity of $\beta$ in slot $s + 1$ gives
   $$
   \beta(e_{j_1}, \dots, e_{j_s}, v_{s+1}, v_{s+2}, \dots, v_m) = \sum_{j_{s+1} = 1}^n x_{j_{s+1}, s+1} \beta(e_{j_1}, \dots, e_{j_s}, e_{j_{s+1}}, v_{s+2}, \dots, v_m),
   $$
   which advances step 1 to $s + 1$. Setting $s = m$ in step 1 yields
   $$
   \beta(v_1, \dots, v_m) = \sum_{j_1 = 1}^n \cdots \sum_{j_m = 1}^n \Phi(\beta)(j_1, \dots, j_m) x_{j_1, 1} \cdots x_{j_m, m} = \beta_{\Phi(\beta)}(v_1, \dots, v_m) = \bigl(\Psi(\Phi(\beta))\bigr)(v_1, \dots, v_m).
   $$
   Hence $\Psi(\Phi(\beta)) = \beta$, so $\Psi \circ \Phi = I_{V^{(m)}}$.

Because $\Phi$ and $\Psi$ are linear maps that are mutual inverses, $\Phi : V^{(m)} \to \mathbb{F}^I$ is an isomorphism ([[Chapter 4 - Invertibility and Isomorphisms]]). Since isomorphic finite-dimensional vector spaces have equal dimension ([[Chapter 4 - Invertibility and Isomorphisms]]),
$$
\dim V^{(m)} = \dim \mathbb{F}^{\{1, \dots, n\}^m} = n^m = (\dim V)^m.
$$
$$
\textbf{Q.E.D.}
$$