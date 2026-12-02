---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $U$, $V$, and $W$ be vector spaces over $\mathbb{F}$ with unique additive identities $0_U \in U$, $0_V \in V$, and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) where $U$ and $V$ are finite-dimensional, and let $T \in \mathcal{L}(U, V)$ and $S \in \mathcal{L}(V, W)$ be linear maps ([[Chapter 1 - Vector Space of Linear Maps]]). By Proposition 1 of [[Proof of Algebraic Properties of Products of Linear Maps]], the composite map $ST$ belongs to $\mathcal{L}(U, W)$. Taking $U = V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_1, x_2, 0_{\mathbb{F}})$ and $S(y_1, y_2, y_3) := (y_1, 0_{\mathbb{F}})$—where $(ST)(x_1, x_2, x_3) = (x_1, 0_{\mathbb{F}})$, $\dim \operatorname{null}(ST) = 2 \le 2 + 1 = \dim \operatorname{null} S + \dim \operatorname{null} T$, and $\dim \operatorname{range}(ST) = 1 \le \min\{1, 2\} = \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
### Preliminary Finite-Dimensionality
Because $U$ and $V$ are finite-dimensional, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] and [[Proof that the Null Space Is a Subspace]] ensure that $\operatorname{null}(ST) \subseteq U$, $\operatorname{null} T \subseteq U$, and $\operatorname{null} S \subseteq V$ are finite-dimensional. Likewise, applying [[Proof of the Fundamental Theorem of Linear Maps]] to $T \in \mathcal{L}(U, V)$, $S \in \mathcal{L}(V, W)$, and $ST \in \mathcal{L}(U, W)$ guarantees that $\operatorname{range} T$, $\operatorname{range} S$, and $\operatorname{range}(ST)$ are all finite-dimensional, and yields:
$$
\begin{gather}
\dim U = \dim \operatorname{null} T + \dim \operatorname{range} T \qquad \text{and} \qquad \dim U = \dim \operatorname{null}(ST) + \dim \operatorname{range}(ST) \tag{1}
\end{gather}
$$

---
# Proposition 1
It must be shown that $\dim \operatorname{null}(ST) \le \dim \operatorname{null} S + \dim \operatorname{null} T$.

- **Boundary Cases ($U = \{0_U\}$, $V = \{0_V\}$, $T = 0_{\mathcal{L}(U, V)}$, or $S = 0_{\mathcal{L}(V, W)}$):** If $U = \{0_U\}$, then $\dim \operatorname{null}(ST) = 0 \le 0 + \dim \operatorname{null} S$. If $V = \{0_V\}$ or $T = 0_{\mathcal{L}(U, V)}$, then $ST = 0_{\mathcal{L}(U, W)}$, so $\dim \operatorname{null}(ST) = \dim U = \dim \operatorname{null} T \le \dim \operatorname{null} S + \dim \operatorname{null} T$. If $S = 0_{\mathcal{L}(V, W)}$, then $\operatorname{null} S = V$ and $ST = 0_{\mathcal{L}(U, W)}$, so $\dim \operatorname{null}(ST) = \dim U \le \dim V + \dim \operatorname{null} T = \dim \operatorname{null} S + \dim \operatorname{null} T$ because $\dim U = \dim \operatorname{null} T + \dim \operatorname{range} T \le \dim \operatorname{null} T + \dim V$ ([[Proof of Monotonicity of Subspace Dimension]]).
- **General Argument:** By definition of composition ([[Chapter 1 - Vector Space of Linear Maps]]) and the null space ([[Chapter 2 - Null Spaces and Ranges]]):
$$
\begin{gather}
\operatorname{null}(ST) = \{u \in U : S(Tu) = 0_W\} = \{u \in U : Tu \in \operatorname{null} S\} = T^{-1}(\operatorname{null} S) \tag{2}
\end{gather}
$$
Because $U$ is finite-dimensional, $T \in \mathcal{L}(U, V)$, and $\operatorname{null} S$ is a subspace of $V$ ([[Proof that the Null Space Is a Subspace]]), applying [[Proof of Preimage Subspace and Dimension Formula]] to step 2 yields:
$$
\begin{gather}
\dim \operatorname{null}(ST) = \dim \operatorname{null} T + \dim(\operatorname{null} S \cap \operatorname{range} T) \tag{3}
\end{gather}
$$
Because $\operatorname{null} S \cap \operatorname{range} T$ is a subspace of the finite-dimensional space $\operatorname{null} S$ ([[Proof of Arbitrary Intersections of Subspaces]]), [[Proof of Monotonicity of Subspace Dimension]] gives $\dim(\operatorname{null} S \cap \operatorname{range} T) \le \dim \operatorname{null} S$. Substituting this inequality into step 3 produces:
$$
\begin{gather}
\dim \operatorname{null}(ST) \le \dim \operatorname{null} T + \dim \operatorname{null} S = \dim \operatorname{null} S + \dim \operatorname{null} T \tag{4}
\end{gather}
$$

---
# Proposition 2
It must be shown that $\dim \operatorname{range}(ST) \le \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$.

- **Boundary Cases ($U = \{0_U\}$, $V = \{0_V\}$, $T = 0_{\mathcal{L}(U, V)}$, or $S = 0_{\mathcal{L}(V, W)}$):** In each of these cases, $ST = 0_{\mathcal{L}(U, W)}$ (using Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] when $U = \{0_U\}$ or $V = \{0_V\}$), so $\operatorname{range}(ST) = \{0_W\}$ and $\dim \operatorname{range}(ST) = 0 \le \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$ because dimensions are nonnegative integers.
- **Upper Bound by $\dim \operatorname{range} S$:** For every $w \in \operatorname{range}(ST)$, there exists $u \in U$ such that $w = (ST)u = S(Tu) \in \operatorname{range} S$, whence $\operatorname{range}(ST) \subseteq \operatorname{range} S$. Because both $\operatorname{range}(ST)$ and $\operatorname{range} S$ are subspaces of $W$ ([[Proof that the Range Is a Subspace]]) and $\operatorname{range} S$ is finite-dimensional, $\operatorname{range}(ST)$ is a subspace of $\operatorname{range} S$, so [[Proof of Monotonicity of Subspace Dimension]] gives:
$$
\begin{gather}
\dim \operatorname{range}(ST) \le \dim \operatorname{range} S \tag{5}
\end{gather}
$$
- **Upper Bound by $\dim \operatorname{range} T$:** For every $u \in \operatorname{null} T$, $Tu = 0_V$, so Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields $(ST)u = S(Tu) = S(0_V) = 0_W$, placing $u \in \operatorname{null}(ST)$. Thus $\operatorname{null} T \subseteq \operatorname{null}(ST)$. Because $\operatorname{null} T$ and $\operatorname{null}(ST)$ are subspaces of the finite-dimensional space $U$ ([[Proof that the Null Space Is a Subspace]]), [[Proof of Monotonicity of Subspace Dimension]] gives $\dim \operatorname{null} T \le \dim \operatorname{null}(ST)$. Combining this inequality with step 1 yields:
$$
\begin{gather}
\dim \operatorname{range}(ST) = \dim U - \dim \operatorname{null}(ST) \le \dim U - \dim \operatorname{null} T = \dim \operatorname{range} T \tag{6}
\end{gather}
$$

Combining step 5 and step 6 establishes $\dim \operatorname{range}(ST) \le \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$.
$$\textbf{Q.E.D.}$$