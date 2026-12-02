---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $V_1, V_2, V_3$ be subspaces of $V$ satisfying:
$$
\begin{gather}
\dim V_1 + \dim V_2 + \dim V_3 > 2\dim V \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}^4$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]], $\dim V = 4$) with $V_1 = \{(x_1, x_2, x_3, 0_{\mathbb{F}}) : x_1, x_2, x_3 \in \mathbb{F}\}$, $V_2 = \{(x_1, x_2, 0_{\mathbb{F}}, x_4) : x_1, x_2, x_4 \in \mathbb{F}\}$, and $V_3 = \{(x_1, 0_{\mathbb{F}}, x_3, x_4) : x_1, x_3, x_4 \in \mathbb{F}\}$ (each a $3$-dimensional subspace by [[Proof of the Subspace Criterion]], giving $3 + 3 + 3 = 9 > 8 = 2\dim V$ and $V_1 \cap V_2 \cap V_3 = \{(x_1, 0_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\} \neq \{0_{\mathbb{F}^4}\}$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Preliminary Subspace and Dimension Verification
By [[Proof of Arbitrary Intersections of Subspaces]], $V_1 \cap V_2$ and $V_1 \cap V_2 \cap V_3 = (V_1 \cap V_2) \cap V_3$ are subspaces of $V$. By [[Proof that Sum of Subspaces is the Smallest Containing Subspace]], $V_1 + V_2$ and $(V_1 \cap V_2) + V_3$ are subspaces of $V$. Because $V$ is finite-dimensional, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] ensures that all of these subspaces are finite-dimensional, and [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] together with [[Proof of Invariance of Basis Length]] guarantees that their dimensions are well-defined nonnegative integers. In particular, note that step 1 rules out the boundary case $\dim V = 0$: if $\dim V = 0$, then [[Proof of Monotonicity of Subspace Dimension]] would force $\dim V_1 = \dim V_2 = \dim V_3 = 0$, contradicting $0 > 0$ in step 1; hence $\dim V \ge 1$.

---
### Iterated Dimension-Formula Bounds
Applying [[Proof of the Dimension Formula for the Sum of Two Subspaces]] to the subspaces $V_1$ and $V_2$ of $V$ yields:
$$
\begin{gather}
\dim(V_1 \cap V_2) = \dim V_1 + \dim V_2 - \dim(V_1 + V_2) \tag{2}
\end{gather}
$$
Because $V_1 + V_2$ is a subspace of $V$, [[Proof of Monotonicity of Subspace Dimension]] guarantees $\dim(V_1 + V_2) \le \dim V$. Substituting this inequality into step 2 yields:
$$
\begin{gather}
\dim(V_1 \cap V_2) \ge \dim V_1 + \dim V_2 - \dim V \tag{3}
\end{gather}
$$

Next, applying [[Proof of the Dimension Formula for the Sum of Two Subspaces]] to the subspaces $V_1 \cap V_2$ and $V_3$ of $V$ yields:
$$
\begin{gather}
\dim(V_1 \cap V_2 \cap V_3) = \dim\big((V_1 \cap V_2) \cap V_3\big) = \dim(V_1 \cap V_2) + \dim V_3 - \dim\big((V_1 \cap V_2) + V_3\big) \tag{4}
\end{gather}
$$
Because $(V_1 \cap V_2) + V_3$ is a subspace of $V$, [[Proof of Monotonicity of Subspace Dimension]] guarantees $\dim\big((V_1 \cap V_2) + V_3\big) \le \dim V$. Combining this bound with step 3 and step 4 gives:
$$
\begin{align}
\dim(V_1 \cap V_2 \cap V_3) &\ge (\dim V_1 + \dim V_2 - \dim V) + \dim V_3 - \dim V \\[2mm]
&= \dim V_1 + \dim V_2 + \dim V_3 - 2\dim V \tag{5}
\end{align}
$$

Because $\dim V_1, \dim V_2, \dim V_3, \dim V$ are integers satisfying step 1, their integer difference satisfies $\dim V_1 + \dim V_2 + \dim V_3 - 2\dim V \ge 1$. Consequently, step 5 yields:
$$
\begin{gather}
\dim(V_1 \cap V_2 \cap V_3) \ge \dim V_1 + \dim V_2 + \dim V_3 - 2\dim V \ge 1 \tag{6}
\end{gather}
$$
Because [[Proof of Uniqueness of Basis Classification]] gives $\dim\{0_V\} = 0$ (the empty list $()$ of length $0$ being the unique basis of $\{0_V\}$), step 6 forces $V_1 \cap V_2 \cap V_3 \neq \{0_V\}$, establishing that $V_1 \cap V_2 \cap V_3$ contains at least one nonzero vector.
$$\textbf{Q.E.D.}$$