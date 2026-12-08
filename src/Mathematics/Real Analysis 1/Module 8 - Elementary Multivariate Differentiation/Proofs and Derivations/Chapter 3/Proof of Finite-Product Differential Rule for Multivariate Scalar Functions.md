---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a non-empty subset, and let $x \in E \cap E'$ be a limit point of $E$.

---
# Part 1
Let $S \subseteq \mathbb{N}$ denote the set of all positive integers $k \in \mathbb{N}$ such that for every collection of $k$ real-valued functions $f_1, \dots, f_k : E \to \mathbb{R}$ differentiable at $x$ with differentials $L_1(x), \dots, L_k(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$, the finite product $\prod_{r=1}^k f_r : E \to \mathbb{R}$ is differentiable at $x$ with a differential given by:
$$
\begin{gather}
L_{\prod f_r}(x) := \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) L_r(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}). \tag{1}
\end{gather}
$$
Proceed by [[Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects of Operations with Real Numbers|mathematical induction]] on $k \in \mathbb{N}$:

- **Base Case ($k = 1$):** Let $f_1 : E \to \mathbb{R}$ be differentiable at $x$ with differential $L_1(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$. Because the index set $\{s \in \{1\} \mid s \neq 1\}$ is empty, the empty multiplicative product equals the multiplicative identity $1 \in \mathbb{R}$. Consequently, $\prod_{r=1}^1 f_r = f_1$ is differentiable at $x$ with differential
  $$
  \begin{gather}
  L_1(x) = 1 \cdot L_1(x) = \sum_{r=1}^1 \left(\prod_{\substack{s=1 \\ s \neq r}}^1 f_s(x)\right) L_r(x), \tag{2}
  \end{gather}
  $$
  placing $1 \in S$.

- **Inductive Step:** Suppose $k \in S$, and let $f_1, \dots, f_{k+1} : E \to \mathbb{R}$ be real-valued functions differentiable at $x$ with differentials $L_1(x), \dots, L_{k+1}(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$. Define the $k$-fold partial product $P_k := \prod_{r=1}^k f_r : E \to \mathbb{R}$. Because $k \in S$, $P_k$ is differentiable at $x$ with differential:
  $$
  \begin{gather}
  L_{P_k}(x) := \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) L_r(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}). \tag{3}
  \end{gather}
  $$
  Writing $\prod_{r=1}^{k+1} f_r = P_k \cdot f_{k+1}$ and applying the [[Proof of Product and Quotient Rules of Differentiation for Multivariate Scalar Functions|product rule for multivariate scalar functions]] to $P_k$ and $f_{k+1}$ at $x \in E \cap E'$ demonstrates that $\prod_{r=1}^{k+1} f_r$ is differentiable at $x$ with a differential:
  $$
  \begin{gather}
  L_{\prod_{r=1}^{k+1} f_r}(x) := f_{k+1}(x)\,L_{P_k}(x) + P_k(x)\,L_{k+1}(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}). \tag{4}
  \end{gather}
  $$
  Substituting step 3 and the definition of $P_k(x)$ into step 4 and applying the [[Proof of Vector Space Structure of the Space of Linear Maps|vector-space laws]] of $\mathcal{L}(\mathbb{R}^m, \mathbb{R})$ yields:
  $$
  \begin{align}
  L_{\prod_{r=1}^{k+1} f_r}(x) &= f_{k+1}(x) \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) L_r(x) + \left(\prod_{s=1}^k f_s(x)\right) L_{k+1}(x) \nonumber \\[2mm]
  &= \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^{k+1} f_s(x)\right) L_r(x) + \left(\prod_{\substack{s=1 \\ s \neq k+1}}^{k+1} f_s(x)\right) L_{k+1}(x) \nonumber \\[2mm]
  &= \sum_{r=1}^{k+1} \left(\prod_{\substack{s=1 \\ s \neq r}}^{k+1} f_s(x)\right) L_r(x). \tag{5}
  \end{align}
  $$
  Step 5 places $k + 1 \in S$.

By the [[Proof that Induction Works|principle of mathematical induction]] from [[Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects of Operations with Real Numbers|Chapter 2]], $S = \mathbb{N}$, establishing step 1 for every $k \in \mathbb{N}$.

---
# Part 2
Now fix any $k \in \mathbb{N}$ and assume that $x \in \operatorname{int}(E)$ is an interior point of $E$, with $f_1, \dots, f_k : E \to \mathbb{R}$ differentiable at $x$. By the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial-derivative representation of the differential]] and the [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness of the multivariate differential]], each $f_r$ ($r \in \{1, \dots, k\}$) has a uniquely determined differential $df_r(x) \in (T_x\mathbb{R}^m)'$ and finite partial derivatives $\partial_i f_r(x) = df_r(x)e_i$ for every $i \in \{1, \dots, m\}$, where $\{e_1, \dots, e_m\}$ is the [[Chapter 1 - The Linear Structure on R^m|standard basis]] of $T_x\mathbb{R}^m \cong \mathbb{R}^m$.

By Part 1, the finite product $f_1 \cdots f_k : E \to \mathbb{R}$ is differentiable at $x$ with differential $\sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) df_r(x) \in (T_x\mathbb{R}^m)'$. Because $x \in \operatorname{int}(E)$, [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|uniqueness of the differential]] guarantees that all partial derivatives $\partial_i(f_1 \cdots f_k)(x)$ ($i \in \{1, \dots, m\}$) exist in $\mathbb{R}$ and forces:
$$
\begin{gather}
d(f_1 \cdots f_k)(x) = \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) df_r(x). \tag{6}
\end{gather}
$$
Evaluating both sides of step 6 on each standard basis vector $e_i \in T_x\mathbb{R}^m$ ($i \in \{1, \dots, m\}$) via the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial-derivative representation of the differential]] (or applying the [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|coordinate partial-derivative product rule]] recursively) yields:
$$
\begin{gather}
\partial_i(f_1 \cdots f_k)(x) = d(f_1 \cdots f_k)(x)e_i = \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) df_r(x)e_i = \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) \partial_i f_r(x) \qquad \bigl(i \in \{1, \dots, m\}\bigr). \tag{7}
\end{gather}
$$
$$\textbf{Q.E.D.}$$