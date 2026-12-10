---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$, and let $\mathcal{U}(V) := \{S \in \mathcal{L}(V) : S \text{ is unitary}\}$ denote the set of unitary [[Chapter 1 - Vector Space of Linear Maps|linear operators]] on $V$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $I_{\mathbb{R}^2} \in \mathcal{U}(\mathbb{R}^2)$, and $S(x_1, x_2) := (-x_2, x_1) \in \mathcal{U}(\mathbb{R}^2)$—which satisfies $S^2 = -I_{\mathbb{R}^2} \in \mathcal{U}(\mathbb{R}^2)$ and $S^{-1}(x_1, x_2) = (x_2, -x_1) \in \mathcal{U}(\mathbb{R}^2)$—supplies an explicit **Non-Vacuity Witness** demonstrating that $\mathcal{U}(V)$ is nonempty and closed under composition and inversion.

---
### 1. Existence of the Identity Element
By [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]], the identity operator $I_V \in \mathcal{L}(V)$ satisfies $I_V^* = I_V$. Therefore:
$$
I_V^* I_V = I_V I_V = I_V \qquad \text{and} \qquad I_V I_V^* = I_V I_V = I_V.
$$
By [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]], $I_V \in \mathcal{U}(V)$. Moreover, $S I_V = I_V S = S$ for every $S \in \mathcal{U}(V)$.

---
### 2. Closure Under Composition
Let $S, T \in \mathcal{U}(V)$ be arbitrary unitary operators. By [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]],
$$
\begin{gather}
S^* S = S S^* = I_V \qquad \text{and} \qquad T^* T = T T^* = I_V. \tag{1}
\end{gather}
$$
By [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]], $(ST)^* = T^* S^*$. Using associativity of operator composition and step 1 yields:
$$
\begin{align}
(ST)^*(ST) &= (T^* S^*)(ST) = T^*(S^* S)T = T^* I_V T = T^* T = I_V, \\[2mm]
(ST)(ST)^* &= (ST)(T^* S^*) = S(T T^*)S^* = S I_V S^* = S S^* = I_V.
\end{align}
$$
By [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]], $ST \in \mathcal{U}(V)$.

---
### 3. Associativity
Because composition of [[Chapter 1 - Vector Space of Linear Maps|linear operators]] in $\mathcal{L}(V)$ is associative and $\mathcal{U}(V) \subseteq \mathcal{L}(V)$ is closed under composition, $(RS)T = R(ST)$ holds for all $R, S, T \in \mathcal{U}(V)$.

---
### 4. Existence of Inverses
Let $S \in \mathcal{U}(V)$ be an arbitrary unitary operator. By [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]], $S$ is invertible with $S^{-1} = S^*$, and $S^*$ is a unitary operator. Hence $S^{-1} \in \mathcal{U}(V)$, and $S S^{-1} = S^{-1} S = I_V$.

Because $\mathcal{U}(V)$ contains the identity $I_V$, is closed under the associative operation of operator composition, and contains the inverse of each of its elements, $(\mathcal{U}(V), \circ)$ is a group.
$$\textbf{Q.E.D.}$$