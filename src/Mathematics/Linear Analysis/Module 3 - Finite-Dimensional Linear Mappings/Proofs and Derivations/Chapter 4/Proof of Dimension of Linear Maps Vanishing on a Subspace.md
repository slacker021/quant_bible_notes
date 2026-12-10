---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, let $U$ be a subspace of $V$, and let $\mathcal{E} := \{T \in \mathcal{L}(V, W) : U \subseteq \operatorname{null} T\}$. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with [[Proof of the Subspace Criterion|subspace]] $U = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$—for which $\mathcal{E} = \{T \in \mathcal{L}(\mathbb{F}^2) : T(1_{\mathbb{F}}, 0_{\mathbb{F}}) = (0_{\mathbb{F}}, 0_{\mathbb{F}})\}$ is a subspace of dimension $(2 - 1) \cdot 2 = 2$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
The set $\mathcal{E}$ is verified to be a subspace of $\mathcal{L}(V, W)$ (which is a [[Proof of Vector Space Structure of the Space of Linear Maps|vector space over $\mathbb{F}$]]) using the [[Proof of the Subspace Criterion|subspace criterion]]:

1. **Additive Identity:** For the zero map $0_{\mathcal{L}(V, W)} \in \mathcal{L}(V, W)$, every $u \in U$ satisfies $0_{\mathcal{L}(V, W)}(u) = 0_W$, so $U \subseteq V = \operatorname{null} 0_{\mathcal{L}(V, W)}$, placing $0_{\mathcal{L}(V, W)} \in \mathcal{E}$.
2. **Closure under Addition:** Let $S, T \in \mathcal{E}$ be arbitrary, so $Su = 0_W$ and $Tu = 0_W$ for every $u \in U$. By [[Chapter 1 - Vector Space of Linear Maps|pointwise addition]] in $\mathcal{L}(V, W)$, every $u \in U$ satisfies:
$$
\begin{gather}
(S + T)u = Su + Tu = 0_W + 0_W = 0_W \tag{1}
\end{gather}
$$
   Step 1 gives $U \subseteq \operatorname{null}(S + T)$, placing $S + T \in \mathcal{E}$.
3. **Closure under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $T \in \mathcal{E}$ be arbitrary, so $Tu = 0_W$ for every $u \in U$. By pointwise scalar multiplication in $\mathcal{L}(V, W)$ and [[Proof of Elementary Arithmetic Properties of Vector Spaces|scaling the zero vector]], every $u \in U$ satisfies:
$$
\begin{gather}
(\lambda T)u = \lambda (Tu) = \lambda 0_W = 0_W \tag{2}
\end{gather}
$$
   Step 2 gives $U \subseteq \operatorname{null}(\lambda T)$, placing $\lambda T \in \mathcal{E}$.

By the [[Proof of the Subspace Criterion|subspace criterion]], $\mathcal{E}$ is a subspace of $\mathcal{L}(V, W)$.

---
# Proposition 2
Consider first the boundary cases:

- **Boundary Case ($W = \{0_W\}$ or $V = \{0_V\}$):** If $W = \{0_W\}$, then the [[Proof of Dimension of the Space of Linear Maps|dimension of the space of linear maps]] gives $\dim \mathcal{L}(V, W) = (\dim V) \cdot 0 = 0$, so $\mathcal{L}(V, W) = \{0_{\mathcal{L}(V, W)}\} = \mathcal{E}$ has dimension $0 = (\dim V - \dim U)(\dim W)$. If $V = \{0_V\}$, then $U = \{0_V\}$ as well, so $\dim \mathcal{E} = \dim \mathcal{L}(\{0_V\}, W) = 0 = (0 - 0)(\dim W)$.
- **Boundary Case ($U = \{0_V\}$):** For every $T \in \mathcal{L}(V, W)$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $T(0_V) = 0_W$, so $U = \{0_V\} \subseteq \operatorname{null} T$ holds unconditionally. Hence $\mathcal{E} = \mathcal{L}(V, W)$, and the [[Proof of Dimension of the Space of Linear Maps|dimension of $\mathcal{L}(V, W)$]] together with $\dim U = 0$ yields $\dim \mathcal{E} = (\dim V)(\dim W) = (\dim V - \dim U)(\dim W)$.
- **Boundary Case ($U = V$):** Here $\mathcal{E} = \{T \in \mathcal{L}(V, W) : V \subseteq \operatorname{null} T\} = \{0_{\mathcal{L}(V, W)}\}$, which by [[Proof of Uniqueness of Basis Classification|basis classification]] has dimension $0 = (\dim V - \dim V)(\dim W) = (\dim V - \dim U)(\dim W)$.

Assume henceforth that $V, W$ are nonzero (though the general argument below also covers the boundary cases). Because $U$ is a subspace of the finite-dimensional space $V$, $U$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|also finite-dimensional]]. By the [[Proof of Dimension of the Space of Linear Maps|dimension formula for spaces of linear maps]], both $\mathcal{L}(V, W)$ and $\mathcal{L}(U, W)$ are finite-dimensional with:
$$
\begin{gather}
\dim \mathcal{L}(V, W) = (\dim V)(\dim W) \qquad \text{and} \qquad \dim \mathcal{L}(U, W) = (\dim U)(\dim W) \tag{3}
\end{gather}
$$
Define the restriction map $\Phi : \mathcal{L}(V, W) \to \mathcal{L}(U, W)$ by $\Phi(T) := T|_U$, where $T|_U(u) := Tu$ for every $u \in U$. Because addition and scalar multiplication on $U$ are [[Proof of the Subspace Criterion|restrictions of those on $V$]], $T|_U \in \mathcal{L}(U, W)$ for every $T \in \mathcal{L}(V, W)$. For all $S, T \in \mathcal{L}(V, W)$, $\lambda \in \mathbb{F}$, and $u \in U$:
$$
\begin{gather}
\Phi(S + T)(u) = (S + T)u = Su + Tu = (\Phi(S) + \Phi(T))(u), \qquad \Phi(\lambda T)(u) = (\lambda T)u = \lambda (Tu) = (\lambda \Phi(T))(u) \tag{4}
\end{gather}
$$
By [[Chapter 4 - Functions and Cardinality|function equality]], step 4 establishes $\Phi \in \mathcal{L}(\mathcal{L}(V, W), \mathcal{L}(U, W))$.

1. **Identification of $\operatorname{null} \Phi$:** For any $T \in \mathcal{L}(V, W)$, $T \in \operatorname{null} \Phi$ if and only if $T|_U = 0_{\mathcal{L}(U, W)}$, which holds if and only if $Tu = 0_W$ for every $u \in U$, that is, $U \subseteq \operatorname{null} T$. Hence:
$$
\begin{gather}
\operatorname{null} \Phi = \mathcal{E} \tag{5}
\end{gather}
$$
2. **Identification of $\operatorname{range} \Phi$:** Let $S \in \mathcal{L}(U, W)$ be arbitrary. Because $V$ is finite-dimensional and $U$ is a subspace of $V$, [[Proof of Extension of Linear Maps from Subspaces|extending linear maps from subspaces]] furnishes a linear map $T \in \mathcal{L}(V, W)$ such that $Tu = Su$ for every $u \in U$, meaning $\Phi(T) = T|_U = S$. Thus $\operatorname{range} \Phi = \mathcal{L}(U, W)$.

Applying the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $\Phi \in \mathcal{L}(\mathcal{L}(V, W), \mathcal{L}(U, W))$ and substituting step 3, step 5, and $\operatorname{range} \Phi = \mathcal{L}(U, W)$ gives:
$$
\begin{gather}
\dim \mathcal{E} = \dim \operatorname{null} \Phi = \dim \mathcal{L}(V, W) - \dim \operatorname{range} \Phi = (\dim V)(\dim W) - (\dim U)(\dim W) = (\dim V - \dim U)(\dim W) \tag{6}
\end{gather}
$$
Step 6 establishes the formula in all cases.
$$\textbf{Q.E.D.}$$