---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda \in \mathbb{F}$.

Taking $V = \mathbb{F}^2$ ($n = 2$), $T(x_1, x_2) := (2x_1, 3x_2)$, and $\lambda = 2$ supplies an explicit **Non-Vacuity Witness**: the nonzero vector $(1, 0) \in \mathbb{F}^2$ satisfies $T(1, 0) = 2(1, 0)$, so $2$ is an eigenvalue of $T$, while $(2I_{\mathbb{F}^2} - T)(x_1, x_2) = (0, x_2)$ is non-invertible and $\det(2I_{\mathbb{F}^2} - T) = 0$.

---
### Equivalence via Invertibility
By the definition of an eigenvalue ([[Chapter 1 - Invariant Subspaces]]), $\lambda$ is an eigenvalue of $T$ if and only if there exists a nonzero vector $v \in V$ such that $Tv = \lambda v$, which is equivalent to $(T - \lambda I_V)v = 0$, i.e., $\operatorname{null}(T - \lambda I_V) \neq \{0\}$ ([[Chapter 2 - Null Spaces and Ranges]]). Because $V$ is finite-dimensional, an operator in $\mathcal{L}(V)$ is invertible if and only if it is injective, which holds if and only if its null space equals $\{0\}$ ([[Chapter 4 - Invertibility and Isomorphisms]]). Thus
$$
\lambda \text{ is an eigenvalue of } T \iff T - \lambda I_V \text{ is not invertible.} \tag{1}
$$

Next, observe that $\lambda I_V - T = (-I_V)(T - \lambda I_V) = (T - \lambda I_V)(-I_V)$. Because $-I_V \in \mathcal{L}(V)$ is invertible with inverse $-I_V$, if $R \in \mathcal{L}(V)$ is an inverse of $\lambda I_V - T$, then $-R$ is an inverse of $T - \lambda I_V$, and conversely if $Q \in \mathcal{L}(V)$ is an inverse of $T - \lambda I_V$, then $-Q$ is an inverse of $\lambda I_V - T$. Hence
$$
T - \lambda I_V \text{ is not invertible} \iff \lambda I_V - T \text{ is not invertible.} \tag{2}
$$

By the determinant characterization of invertibility ([[Chapter 3 - Determinants]]), an operator $A \in \mathcal{L}(V)$ is invertible if and only if $\det A \neq 0$. Applying this equivalence to $A = \lambda I_V - T \in \mathcal{L}(V)$ gives
$$
\lambda I_V - T \text{ is not invertible} \iff \det(\lambda I_V - T) = 0. \tag{3}
$$
Combining step 1, step 2, and step 3 establishes that $\lambda$ is an eigenvalue of $T$ if and only if $\det(\lambda I_V - T) = 0$.

$$
\textbf{Q.E.D.}
$$
