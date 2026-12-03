---
dg-publish: true
---
Let $(X, \|\cdot\|)$ be a normed vector space over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, so that $X$ satisfies the vector-space axioms ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]) and $\|\cdot\| : X \to [0, \infty)$ satisfies positive definiteness, absolute homogeneity, and the binary triangle inequality (`Definition: Abstract Norm on a Vector Space` in [[Chapter 1 - Inner Products and Norms]]).

# Part 1: Generalized Triangle Inequality for Finite Vector Sums
Define $E \subseteq \mathbb{N}$ to be the set of all positive integers $k \in \mathbb{N}$ such that for every choice of vectors $x_1, \dots, x_k \in X$:
$$
\begin{gather}
\left\| \sum_{i=1}^k x_i \right\| \le \sum_{i=1}^k \|x_i\|. \tag{1}
\end{gather}
$$
The argument proceeds by mathematical induction on $k \in \mathbb{N}$:

- **Base Case ($k = 1$):** For every $x_1 \in X$, $\sum_{i=1}^1 x_i = x_1$ and $\sum_{i=1}^1 \|x_i\| = \|x_1\|$, whence
  $$
  \begin{gather}
  \left\| \sum_{i=1}^1 x_i \right\| = \|x_1\| \le \|x_1\| = \sum_{i=1}^1 \|x_i\|. \tag{2}
  \end{gather}
  $$
  Step 2 places $1 \in E$. (For $k = 2$, step 1 coincides with the binary triangle inequality axiom of $\|\cdot\|$.)

- **Inductive Step:** Fix $k \in E$, and let $x_1, \dots, x_{k+1} \in X$ be arbitrary. By associativity of vector addition in $X$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]), $\sum_{i=1}^{k+1} x_i = \left(\sum_{i=1}^k x_i\right) + x_{k+1}$. Applying the binary triangle inequality axiom to the vectors $\sum_{i=1}^k x_i \in X$ and $x_{k+1} \in X$, followed by the inductive hypothesis (step 1 for $k \in E$), yields:
  $$
  \begin{gather}
  \left\| \sum_{i=1}^{k+1} x_i \right\| = \left\| \left( \sum_{i=1}^k x_i \right) + x_{k+1} \right\| \le \left\| \sum_{i=1}^k x_i \right\| + \|x_{k+1}\| \le \left( \sum_{i=1}^k \|x_i\| \right) + \|x_{k+1}\| = \sum_{i=1}^{k+1} \|x_i\|. \tag{3}
  \end{gather}
  $$
  Step 3 places $k + 1 \in E$.

By [[Proof that Induction Works]] (in [[Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects of Operations with Real Numbers]]), $E = \mathbb{N}$, proving step 1 for every integer $k \in \mathbb{N}$ and all $x_1, \dots, x_k \in X$ (including the degenerate space $X = \{0_X\}$, where both sides equal $0$).

---
# Part 2: Generalized Triangle Inequality for Linear Combinations
Let $k \in \mathbb{N}$, let $\lambda_1, \dots, \lambda_k \in \mathbb{F}$, and let $x_1, \dots, x_k \in X$ be arbitrary. For each $i \in \{1, \dots, k\}$, set $y_i := \lambda_i x_i \in X$. Applying Part 1 (step 1) to the vectors $y_1, \dots, y_k \in X$ and applying the absolute homogeneity axiom $\|\lambda_i x_i\| = |\lambda_i|\,\|x_i\|$ ([[Chapter 1 - Inner Products and Norms]]) to each summand produces:
$$
\begin{gather}
\left\| \sum_{i=1}^k \lambda_i x_i \right\| = \left\| \sum_{i=1}^k y_i \right\| \le \sum_{i=1}^k \|y_i\| = \sum_{i=1}^k \|\lambda_i x_i\| = \sum_{i=1}^k |\lambda_i|\,\|x_i\|. \tag{4}
\end{gather}
$$
Step 4 completes Part 2.

$$\textbf{Q.E.D.}$$