---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $V_1, V_2, V_3$ be subspaces of $V$. Taking $V = \mathbb{F}^3$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] ($\dim V = 3$) with $V_1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}}))$, $V_2 = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}))$, and $V_3 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}))$ (each of dimension $2$, pairwise intersections of dimension $1$, and $\dim((V_i + V_j) \cap V_k) = 2$, yielding $3 = (2 + 2 + 2) - \frac{1 + 1 + 1}{3} - \frac{2 + 2 + 2}{3}$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Subspace Verification, Finite-Dimensionality, and Symmetric Groupings
Since [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sums of subspaces]] and [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces]] are subspaces, every subspace sum ($V_1 + V_2$, $V_1 + V_3$, $V_2 + V_3$, $V_1 + V_2 + V_3$, $(V_1 + V_2) + V_3$, $(V_1 + V_3) + V_2$, $(V_2 + V_3) + V_1$) and every subspace intersection ($V_1 \cap V_2$, $V_1 \cap V_3$, $V_2 \cap V_3$, $(V_1 + V_2) \cap V_3$, $(V_1 + V_3) \cap V_2$, $(V_2 + V_3) \cap V_1$) is a subspace of the finite-dimensional space $V$. Because [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], all of these subspaces are finite-dimensional, so [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] guarantee that all their dimensions are well-defined nonnegative integers (including the boundary case $V = \{0_V\}$, where every term equals $0$).

By definition of subspace addition and associativity of vector addition in $V$, $(v_1 + v_2) + v_3 = v_1 + v_2 + v_3$ for all $v_1 \in V_1$, $v_2 \in V_2$, and $v_3 \in V_3$, giving $V_1 + V_2 + V_3 = (V_1 + V_2) + V_3$. Applying [[Proof of Algebraic Properties of Subspace Addition|commutativity and associativity of subspace addition]] yields the three symmetric representations:
$$
\begin{align}
V_1 + V_2 + V_3 &= (V_1 + V_2) + V_3 \\[2mm]
&= V_1 + (V_2 + V_3) = V_1 + (V_3 + V_2) = (V_1 + V_3) + V_2 \\[2mm]
&= V_1 + (V_2 + V_3) = (V_2 + V_3) + V_1 \tag{1}
\end{align}
$$

---
### Symmetric Application of the Two-Subspace Dimension Formula
Apply [[Proof of the Dimension Formula for the Sum of Two Subspaces|the dimension formula for the sum of two subspaces]] first to the two subspaces $V_1 + V_2$ and $V_3$, and then to $V_1$ and $V_2$:
$$
\begin{align}
\dim\big((V_1 + V_2) + V_3\big) &= \dim(V_1 + V_2) + \dim V_3 - \dim\big((V_1 + V_2) \cap V_3\big) \\[2mm]
&= \dim V_1 + \dim V_2 + \dim V_3 - \dim(V_1 \cap V_2) - \dim\big((V_1 + V_2) \cap V_3\big) \tag{2}
\end{align}
$$
Repeating the exact same decomposition for the remaining two symmetric groupings in step 1 via [[Proof of the Dimension Formula for the Sum of Two Subspaces|the two-subspace dimension formula]] produces:
$$
\begin{align}
\dim\big((V_1 + V_3) + V_2\big) &= \dim V_1 + \dim V_2 + \dim V_3 - \dim(V_1 \cap V_3) - \dim\big((V_1 + V_3) \cap V_2\big) \tag{3} \\[2mm]
\dim\big((V_2 + V_3) + V_1\big) &= \dim V_1 + \dim V_2 + \dim V_3 - \dim(V_2 \cap V_3) - \dim\big((V_2 + V_3) \cap V_1\big) \tag{4}
\end{align}
$$

By step 1, the left-hand sides of step 2, step 3, and step 4 all equal $\dim(V_1 + V_2 + V_3)$. Adding step 2, step 3, and step 4 together yields:
$$
\begin{align}
3\dim(V_1 + V_2 + V_3) &= 3(\dim V_1 + \dim V_2 + \dim V_3) \\[2mm]
&\quad - \big[\dim(V_1 \cap V_2) + \dim(V_1 \cap V_3) + \dim(V_2 \cap V_3)\big] \\[2mm]
&\quad - \big[\dim\big((V_1 + V_2) \cap V_3\big) + \dim\big((V_1 + V_3) \cap V_2\big) + \dim\big((V_2 + V_3) \cap V_1\big)\big] \tag{5}
\end{align}
$$
Dividing both sides of step 5 by $3$ establishes the symmetric identity:
$$
\begin{align}
\dim(V_1 + V_2 + V_3) &= \dim V_1 + \dim V_2 + \dim V_3 \\[2mm]
&\quad - \frac{\dim(V_1 \cap V_2) + \dim(V_1 \cap V_3) + \dim(V_2 \cap V_3)}{3} \\[2mm]
&\quad - \frac{\dim\big((V_1 + V_2) \cap V_3\big) + \dim\big((V_1 + V_3) \cap V_2\big) + \dim\big((V_2 + V_3) \cap V_1\big)}{3} \tag{6}
\end{align}
$$
Step 6 completes the derivation.
$$\textbf{Q.E.D.}$$