---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]]—where $\Phi(x_1, x_2) \in \mathcal{L}(\mathbb{F}, \mathbb{F}^2)$ is given by $\Phi(x_1, x_2)(a) = (a x_1, a x_2)$ and its inverse $\Psi(T) = T(1_{\mathbb{F}})$ recovers $(x_1, x_2)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. Note that in the boundary case $V = \{0_V\}$, both $V$ and $\mathcal{L}(\mathbb{F}, \{0_V\})$ are zero-element vector spaces, and $\Phi(0_V) = 0_{\mathcal{L}(\mathbb{F}, \{0_V\})}$ with $\Psi(0_{\mathcal{L}(\mathbb{F}, \{0_V\})}) = 0_V$ gives the isomorphism.

---
### Construction and Linearity of $\Phi$ and $\Psi$
For each $v \in V$, define a function $\Phi(v) : \mathbb{F} \to V$ by:
$$
\begin{gather}
\Phi(v)(a) := a v \qquad \text{for every } a \in \mathbb{F} \tag{1}
\end{gather}
$$
For arbitrary $a, b, \lambda \in \mathbb{F}$, [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|scalar distributivity and scalar associativity]] in $V$ yield:
$$
\begin{gather}
\Phi(v)(a + b) = (a + b)v = a v + b v = \Phi(v)(a) + \Phi(v)(b), \qquad \Phi(v)(\lambda a) = (\lambda a)v = \lambda (a v) = \lambda (\Phi(v)(a)) \tag{2}
\end{gather}
$$
Step 2 places $\Phi(v) \in \mathcal{L}(\mathbb{F}, V)$ for every $v \in V$, defining a function $\Phi : V \to \mathcal{L}(\mathbb{F}, V)$. By the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of linear maps]], $\mathcal{L}(\mathbb{F}, V)$ is a vector space over $\mathbb{F}$ under pointwise operations. For arbitrary $u, v \in V$, $\lambda \in \mathbb{F}$, and $a \in \mathbb{F}$, vector distributivity and scalar associativity in $V$ together with field commutativity ($\lambda a = a \lambda$) give:
$$
\begin{align}
\Phi(u + v)(a) &= a(u + v) = a u + a v = \Phi(u)(a) + \Phi(v)(a) = (\Phi(u) + \Phi(v))(a) \tag{3} \\[2mm]
\Phi(\lambda v)(a) &= a(\lambda v) = (a \lambda)v = (\lambda a)v = \lambda(a v) = \lambda(\Phi(v)(a)) = (\lambda \Phi(v))(a) \tag{4}
\end{align}
$$
Because step 3 and step 4 hold for every $a \in \mathbb{F}$, [[Chapter 4 - Functions and Cardinality|function equality]] gives $\Phi(u + v) = \Phi(u) + \Phi(v)$ and $\Phi(\lambda v) = \lambda \Phi(v)$, establishing that $\Phi$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] in $\mathcal{L}(V, \mathcal{L}(\mathbb{F}, V))$.

Next, define $\Psi : \mathcal{L}(\mathbb{F}, V) \to V$ by evaluating at the multiplicative identity $1_{\mathbb{F}} \in \mathbb{F}$:
$$
\begin{gather}
\Psi(T) := T(1_{\mathbb{F}}) \qquad \text{for every } T \in \mathcal{L}(\mathbb{F}, V) \tag{5}
\end{gather}
$$
For arbitrary $S, T \in \mathcal{L}(\mathbb{F}, V)$ and $\lambda \in \mathbb{F}$, pointwise operations in $\mathcal{L}(\mathbb{F}, V)$ yield:
$$
\begin{gather}
\Psi(S + T) = (S + T)(1_{\mathbb{F}}) = S(1_{\mathbb{F}}) + T(1_{\mathbb{F}}) = \Psi(S) + \Psi(T), \qquad \Psi(\lambda T) = (\lambda T)(1_{\mathbb{F}}) = \lambda (T(1_{\mathbb{F}})) = \lambda \Psi(T) \tag{6}
\end{gather}
$$
Step 6 verifies that $\Psi \in \mathcal{L}(\mathcal{L}(\mathbb{F}, V), V)$.

---
### Verification of Mutual Inverses
1. **Composition $\Psi \circ \Phi = I_V$:** For any $v \in V$, step 1, step 5, and the multiplicative identity axiom in $V$ give:
$$
\begin{gather}
(\Psi \circ \Phi)(v) = \Psi(\Phi(v)) = \Phi(v)(1_{\mathbb{F}}) = 1_{\mathbb{F}} v = v = I_V(v) \tag{7}
\end{gather}
$$
   By [[Chapter 4 - Functions and Cardinality|function equality]], step 7 yields $\Psi \Phi = I_V$.
2. **Composition $\Phi \circ \Psi = I_{\mathcal{L}(\mathbb{F}, V)}$:** For any $T \in \mathcal{L}(\mathbb{F}, V)$ and any scalar $a \in \mathbb{F}$, homogeneity of $T$ together with step 1 and step 5 gives:
$$
\begin{gather}
((\Phi \circ \Psi)(T))(a) = \Phi(\Psi(T))(a) = \Phi(T(1_{\mathbb{F}}))(a) = a (T(1_{\mathbb{F}})) = T(a \cdot 1_{\mathbb{F}}) = T(a) \tag{8}
\end{gather}
$$
   Because step 8 holds for every $a \in \mathbb{F}$, function equality forces $(\Phi \circ \Psi)(T) = T = I_{\mathcal{L}(\mathbb{F}, V)}(T)$ for every $T \in \mathcal{L}(\mathbb{F}, V)$, whence $\Phi \Psi = I_{\mathcal{L}(\mathbb{F}, V)}$.

Because $\Phi \in \mathcal{L}(V, \mathcal{L}(\mathbb{F}, V))$ and $\Psi \in \mathcal{L}(\mathcal{L}(\mathbb{F}, V), V)$ satisfy $\Psi \Phi = I_V$ and $\Phi \Psi = I_{\mathcal{L}(\mathbb{F}, V)}$, $\Phi$ is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] between $V$ and $\mathcal{L}(\mathbb{F}, V)$, proving that $V$ and $\mathcal{L}(\mathbb{F}, V)$ are isomorphic.
$$\textbf{Q.E.D.}$$