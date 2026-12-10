---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $V_1, V_2, V_3$ be subspaces of $V$ satisfying:
$$
\begin{gather}
\dim V_1 + \dim V_2 + \dim V_3 > 2\dim V \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}^4$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ ($\dim V = 4$) with $V_1 = \{(x_1, x_2, x_3, 0_{\mathbb{F}}) : x_1, x_2, x_3 \in \mathbb{F}\}$, $V_2 = \{(x_1, x_2, 0_{\mathbb{F}}, x_4) : x_1, x_2, x_4 \in \mathbb{F}\}$, and $V_3 = \{(x_1, 0_{\mathbb{F}}, x_3, x_4) : x_1, x_3, x_4 \in \mathbb{F}\}$ (each a $3$-dimensional subspace by the [[Proof of the Subspace Criterion|subspace criterion]], giving $3 + 3 + 3 = 9 > 8 = 2\dim V$ and $V_1 \cap V_2 \cap V_3 = \{(x_1, 0_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\} \neq \{0_{\mathbb{F}^4}\}$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Preliminary Subspace and Dimension Verification
Since [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces]] are subspaces, $V_1 \cap V_2$ and $V_1 \cap V_2 \cap V_3 = (V_1 \cap V_2) \cap V_3$ are subspaces of $V$. Similarly, since the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sum of subspaces is a subspace]], $V_1 + V_2$ and $(V_1 \cap V_2) + V_3$ are subspaces of $V$. Because $V$ is finite-dimensional, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], and the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] together with [[Proof of Invariance of Basis Length|invariance of basis length]] guarantees that their dimensions are well-defined nonnegative integers. In particular, note that step 1 rules out the boundary case $\dim V = 0$: if $\dim V = 0$, then [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] would force $\dim V_1 = \dim V_2 = \dim V_3 = 0$, contradicting $0 > 0$ in step 1; hence $\dim V \ge 1$.

---
### Iterated Dimension-Formula Bounds
Applying the [[Proof of the Dimension Formula for the Sum of Two Subspaces|dimension formula for the sum of two subspaces]] to $V_1$ and $V_2$ yields:
$$
\begin{gather}
\dim(V_1 \cap V_2) = \dim V_1 + \dim V_2 - \dim(V_1 + V_2) \tag{2}
\end{gather}
$$
Because $V_1 + V_2$ is a subspace of $V$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] guarantees $\dim(V_1 + V_2) \le \dim V$. Substituting this inequality into step 2 yields:
$$
\begin{gather}
\dim(V_1 \cap V_2) \ge \dim V_1 + \dim V_2 - \dim V \tag{3}
\end{gather}
$$

Next, applying the [[Proof of the Dimension Formula for the Sum of Two Subspaces|dimension formula for the sum of two subspaces]] to $V_1 \cap V_2$ and $V_3$ yields:
$$
\begin{gather}
\dim(V_1 \cap V_2 \cap V_3) = \dim\big((V_1 \cap V_2) \cap V_3\big) = \dim(V_1 \cap V_2) + \dim V_3 - \dim\big((V_1 \cap V_2) + V_3\big) \tag{4}
\end{gather}
$$
Because $(V_1 \cap V_2) + V_3$ is a subspace of $V$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] guarantees $\dim\big((V_1 \cap V_2) + V_3\big) \le \dim V$. Combining this bound with step 3 and step 4 gives:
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
Because the [[Proof of Uniqueness of Basis Classification|empty list is the unique basis]] of $\{0_V\}$, giving $\dim\{0_V\} = 0$, step 6 forces $V_1 \cap V_2 \cap V_3 \neq \{0_V\}$, establishing that $V_1 \cap V_2 \cap V_3$ contains at least one nonzero vector.
$$\textbf{Q.E.D.}$$