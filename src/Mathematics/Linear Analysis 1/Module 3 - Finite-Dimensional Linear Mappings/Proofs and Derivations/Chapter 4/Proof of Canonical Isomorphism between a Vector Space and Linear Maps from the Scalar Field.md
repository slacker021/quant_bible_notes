---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|coordinate space]] over $\mathbb{F}$—where $\Psi(x_1, x_2) \in \mathcal{L}(\mathbb{F}, \mathbb{F}^2)$ is given by $\Psi(x_1, x_2)(a) = (a x_1, a x_2)$ and its inverse $\Phi(T) = T(1_{\mathbb{F}})$ recovers $(x_1, x_2)$ from $\Psi(x_1, x_2)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. Note that in the boundary case $V = \{0_V\}$, both $V$ and $\mathcal{L}(\mathbb{F}, \{0_V\})$ are one-element trivial vector spaces, and $\Psi(0_V) = 0_{\mathcal{L}(\mathbb{F}, \{0_V\})}$ with $\Phi(0_{\mathcal{L}(\mathbb{F}, \{0_V\})}) = 0_V$ gives the isomorphism.

---
### Construction and Linearity of $\Psi$ and $\Phi$
For each $v \in V$, define a function $\Psi(v) : \mathbb{F} \to V$ by:
$$
\begin{gather}
\Psi(v)(a) := a v \qquad \text{for every } a \in \mathbb{F} \tag{1}
\end{gather}
$$
For arbitrary $a, b, \lambda \in \mathbb{F}$, [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|scalar distributivity and scalar associativity]] in $V$ yield:
$$
\begin{gather}
\Psi(v)(a + b) = (a + b)v = a v + b v = \Psi(v)(a) + \Psi(v)(b), \qquad \Psi(v)(\lambda a) = (\lambda a)v = \lambda (a v) = \lambda (\Psi(v)(a)) \tag{2}
\end{gather}
$$
Step 2 places $\Psi(v) \in \mathcal{L}(\mathbb{F}, V)$ for every $v \in V$, defining a function $\Psi : V \to \mathcal{L}(\mathbb{F}, V)$. By the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of linear maps]], $\mathcal{L}(\mathbb{F}, V)$ is a vector space over $\mathbb{F}$ under pointwise operations. For arbitrary $u, v \in V$, $\lambda \in \mathbb{F}$, and $a \in \mathbb{F}$, vector distributivity and scalar associativity in $V$ together with field commutativity ($\lambda a = a \lambda$) give:
$$
\begin{align}
\Psi(u + v)(a) &= a(u + v) = a u + a v = \Psi(u)(a) + \Psi(v)(a) = (\Psi(u) + \Psi(v))(a) \tag{3} \\[2mm]
\Psi(\lambda v)(a) &= a(\lambda v) = (a \lambda)v = (\lambda a)v = \lambda(a v) = \lambda(\Psi(v)(a)) = (\lambda \Psi(v))(a) \tag{4}
\end{align}
$$
Because step 3 and step 4 hold for every $a \in \mathbb{F}$, [[Chapter 4 - Functions and Cardinality|function equality]] gives $\Psi(u + v) = \Psi(u) + \Psi(v)$ and $\Psi(\lambda v) = \lambda \Psi(v)$, establishing that $\Psi$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] in $\mathcal{L}(V, \mathcal{L}(\mathbb{F}, V))$.

Next, define $\Phi : \mathcal{L}(\mathbb{F}, V) \to V$ by evaluating at the multiplicative identity $1_{\mathbb{F}} \in \mathbb{F}$:
$$
\begin{gather}
\Phi(T) := T(1_{\mathbb{F}}) \qquad \text{for every } T \in \mathcal{L}(\mathbb{F}, V) \tag{5}
\end{gather}
$$
For arbitrary $S, T \in \mathcal{L}(\mathbb{F}, V)$ and $\lambda \in \mathbb{F}$, pointwise operations in $\mathcal{L}(\mathbb{F}, V)$ yield:
$$
\begin{gather}
\Phi(S + T) = (S + T)(1_{\mathbb{F}}) = S(1_{\mathbb{F}}) + T(1_{\mathbb{F}}) = \Phi(S) + \Phi(T), \qquad \Phi(\lambda T) = (\lambda T)(1_{\mathbb{F}}) = \lambda (T(1_{\mathbb{F}})) = \lambda \Phi(T) \tag{6}
\end{gather}
$$
Step 6 verifies that $\Phi \in \mathcal{L}(\mathcal{L}(\mathbb{F}, V), V)$.

---
### Verification of Mutual Inverses
1. **Composition $\Phi \circ \Psi = I_V$:** For any $v \in V$, step 1, step 5, and the multiplicative identity axiom in $V$ give:
$$
\begin{gather}
(\Phi \circ \Psi)(v) = \Phi(\Psi(v)) = \Psi(v)(1_{\mathbb{F}}) = 1_{\mathbb{F}} v = v = I_V(v) \tag{7}
\end{gather}
$$
   By [[Chapter 4 - Functions and Cardinality|function equality]], step 7 yields $\Phi \Psi = I_V$.
2. **Composition $\Psi \circ \Phi = I_{\mathcal{L}(\mathbb{F}, V)}$:** For any $T \in \mathcal{L}(\mathbb{F}, V)$ and any scalar $a \in \mathbb{F}$, homogeneity of $T$, the multiplicative identity axiom in $\mathbb{F}$, and step 1 and step 5 give:
$$
\begin{gather}
((\Psi \circ \Phi)(T))(a) = \Psi(\Phi(T))(a) = \Psi(T(1_{\mathbb{F}}))(a) = a (T(1_{\mathbb{F}})) = T(a \cdot 1_{\mathbb{F}}) = T(a) \tag{8}
\end{gather}
$$
   Because step 8 holds for every $a \in \mathbb{F}$, function equality forces $(\Psi \circ \Phi)(T) = T = I_{\mathcal{L}(\mathbb{F}, V)}(T)$ for every $T \in \mathcal{L}(\mathbb{F}, V)$, whence $\Psi \Phi = I_{\mathcal{L}(\mathbb{F}, V)}$.

Because $\Psi \in \mathcal{L}(V, \mathcal{L}(\mathbb{F}, V))$ and $\Phi \in \mathcal{L}(\mathcal{L}(\mathbb{F}, V), V)$ satisfy $\Phi \Psi = I_V$ and $\Psi \Phi = I_{\mathcal{L}(\mathbb{F}, V)}$, and neither map depends on any choice of basis, $\Psi$ is a canonical [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] between $V$ and $\mathcal{L}(\mathbb{F}, V)$ with inverse $\Psi^{-1} = \Phi$ given by $\Psi^{-1}(T) = T(1_{\mathbb{F}})$ for all $T \in \mathcal{L}(\mathbb{F}, V)$.
$$\textbf{Q.E.D.}$$