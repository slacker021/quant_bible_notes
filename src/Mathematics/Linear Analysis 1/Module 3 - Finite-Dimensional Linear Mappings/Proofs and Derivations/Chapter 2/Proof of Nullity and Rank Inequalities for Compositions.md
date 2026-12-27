---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $U$, $V$, and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_U \in U$, $0_V \in V$, and $0_W \in W$ where $U$ and $V$ are finite-dimensional, and let $T \in \mathcal{L}(U, V)$ and $S \in \mathcal{L}(V, W)$ be [[Chapter 1 - Vector Space of Linear Maps|linear maps]]. By [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]], the composite map $ST$ belongs to $\mathcal{L}(U, W)$. Taking $U = V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ (which are [[Proof of Algebraic Properties of Fn|vector spaces]] over $\mathbb{F}$) with $T(x_1, x_2, x_3) := (x_1, x_2, 0_{\mathbb{F}})$ and $S(y_1, y_2, y_3) := (y_1, 0_{\mathbb{F}})$—where $(ST)(x_1, x_2, x_3) = (x_1, 0_{\mathbb{F}})$, $\dim \operatorname{null}(ST) = 2 \le 2 + 1 = \dim \operatorname{null} S + \dim \operatorname{null} T$, and $\dim \operatorname{range}(ST) = 1 \le \min\{1, 2\} = \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
### Preliminary Finite-Dimensionality
Because $U$ and $V$ are finite-dimensional, the fact that [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]] and that [[Proof that the Null Space Is a Subspace|the null space is a subspace]] ensures that $\operatorname{null}(ST) \subseteq U$, $\operatorname{null} T \subseteq U$, and $\operatorname{null} S \subseteq V$ are finite-dimensional. Likewise, $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $V$ (and $\operatorname{range} S$ and $\operatorname{range}(ST)$ are subspaces of $W$), and applying the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $T \in \mathcal{L}(U, V)$, $S \in \mathcal{L}(V, W)$, and $ST \in \mathcal{L}(U, W)$ guarantees that $\operatorname{range} T$, $\operatorname{range} S$, and $\operatorname{range}(ST)$ are all finite-dimensional, and yields:
$$
\begin{gather}
\dim U = \dim \operatorname{null} T + \dim \operatorname{range} T \qquad \text{and} \qquad \dim U = \dim \operatorname{null}(ST) + \dim \operatorname{range}(ST) \tag{1}
\end{gather}
$$

---
# Proposition 1
It must be shown that $\dim \operatorname{null}(ST) \le \dim \operatorname{null} S + \dim \operatorname{null} T$.

- **Boundary Cases ($U = \{0_U\}$, $V = \{0_V\}$, $T = 0_{\mathcal{L}(U, V)}$, or $S = 0_{\mathcal{L}(V, W)}$):** If $U = \{0_U\}$, then $\operatorname{null}(ST) = \operatorname{null} T = \{0_U\}$, so $\dim \operatorname{null}(ST) = 0 \le \dim \operatorname{null} S + 0 = \dim \operatorname{null} S + \dim \operatorname{null} T$. If $V = \{0_V\}$ or $T = 0_{\mathcal{L}(U, V)}$, then $ST = 0_{\mathcal{L}(U, W)}$, so $\dim \operatorname{null}(ST) = \dim U = \dim \operatorname{null} T \le \dim \operatorname{null} S + \dim \operatorname{null} T$. If $S = 0_{\mathcal{L}(V, W)}$, then $\operatorname{null} S = V$ and $ST = 0_{\mathcal{L}(U, W)}$, so $\dim \operatorname{null}(ST) = \dim U \le \dim V + \dim \operatorname{null} T = \dim \operatorname{null} S + \dim \operatorname{null} T$ because $\dim U = \dim \operatorname{null} T + \dim \operatorname{range} T \le \dim \operatorname{null} T + \dim V$ by [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]].
- **General Argument:** By the definitions of [[Chapter 1 - Vector Space of Linear Maps|composition]] and the [[Chapter 2 - Null Spaces and Ranges|null space]]:
$$
\begin{gather}
\operatorname{null}(ST) = \{u \in U : S(Tu) = 0_W\} = \{u \in U : Tu \in \operatorname{null} S\} = T^{-1}(\operatorname{null} S) \tag{2}
\end{gather}
$$
Because $U$ is finite-dimensional, $T \in \mathcal{L}(U, V)$, and $\operatorname{null} S$ is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$, applying the [[Proof of Preimage Subspace and Dimension Formula|preimage subspace and dimension formula]] to step 2 yields:
$$
\begin{gather}
\dim \operatorname{null}(ST) = \dim \operatorname{null} T + \dim(\operatorname{null} S \cap \operatorname{range} T) \tag{3}
\end{gather}
$$
Because $\operatorname{null} S \cap \operatorname{range} T$ is a subspace of the finite-dimensional space $\operatorname{null} S$ by [[Proof of Arbitrary Intersections of Subspaces|closure under arbitrary intersections]], [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives $\dim(\operatorname{null} S \cap \operatorname{range} T) \le \dim \operatorname{null} S$. Substituting this inequality into step 3 produces:
$$
\begin{gather}
\dim \operatorname{null}(ST) \le \dim \operatorname{null} T + \dim \operatorname{null} S = \dim \operatorname{null} S + \dim \operatorname{null} T \tag{4}
\end{gather}
$$

---
# Proposition 2
It must be shown that $\dim \operatorname{range}(ST) \le \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$.

- **Boundary Cases ($U = \{0_U\}$, $V = \{0_V\}$, $T = 0_{\mathcal{L}(U, V)}$, or $S = 0_{\mathcal{L}(V, W)}$):** In each of these cases, $ST = 0_{\mathcal{L}(U, W)}$ (since linear maps [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preserve zero]] when $U = \{0_U\}$, $V = \{0_V\}$, or $T = 0_{\mathcal{L}(U, V)}$), so $\operatorname{range}(ST) = \{0_W\}$ and $\dim \operatorname{range}(ST) = 0 \le \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$ because dimensions are nonnegative integers.
- **Upper Bound by $\dim \operatorname{range} S$:** For every $w \in \operatorname{range}(ST)$, there exists $u \in U$ such that $w = (ST)u = S(Tu) \in \operatorname{range} S$, whence $\operatorname{range}(ST) \subseteq \operatorname{range} S$. Because both $\operatorname{range}(ST)$ and $\operatorname{range} S$ are [[Proof that the Range Is a Subspace|subspaces]] of $W$ and $\operatorname{range} S$ is finite-dimensional, $\operatorname{range}(ST)$ is a subspace of $\operatorname{range} S$, so [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives:
$$
\begin{gather}
\dim \operatorname{range}(ST) \le \dim \operatorname{range} S \tag{5}
\end{gather}
$$
- **Upper Bound by $\dim \operatorname{range} T$:** For every $u \in \operatorname{null} T$, $Tu = 0_V$, so [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields $(ST)u = S(Tu) = S(0_V) = 0_W$, placing $u \in \operatorname{null}(ST)$. Thus $\operatorname{null} T \subseteq \operatorname{null}(ST)$. Because $\operatorname{null} T$ and $\operatorname{null}(ST)$ are [[Proof that the Null Space Is a Subspace|subspaces]] of the finite-dimensional space $U$ with $\operatorname{null} T \subseteq \operatorname{null}(ST)$, $\operatorname{null} T$ is a subspace of the finite-dimensional space $\operatorname{null}(ST)$, so [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives $\dim \operatorname{null} T \le \dim \operatorname{null}(ST)$. Combining this inequality with step 1 yields:
$$
\begin{gather}
\dim \operatorname{range}(ST) = \dim U - \dim \operatorname{null}(ST) \le \dim U - \dim \operatorname{null} T = \dim \operatorname{range} T \tag{6}
\end{gather}
$$

Combining step 5 and step 6 establishes $\dim \operatorname{range}(ST) \le \min\{\dim \operatorname{range} S, \dim \operatorname{range} T\}$.
$$\textbf{Q.E.D.}$$