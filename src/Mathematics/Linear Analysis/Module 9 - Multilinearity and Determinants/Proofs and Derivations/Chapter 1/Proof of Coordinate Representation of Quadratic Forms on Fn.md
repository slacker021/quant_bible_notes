---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \in \mathbb{Z}_{\ge 1}$ be a positive integer, let $(e_1, \dots, e_n)$ denote the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^n$, and let $q : \mathbb{F}^n \to \mathbb{F}$ be a function.

As an explicit **Non-Vacuity Witness**, for $n = 2$, the function $q_0(x_1, x_2) := x_1^2 - 3x_1 x_2 + 5x_2^2$ equals $q_{\beta_0}$ for the bilinear form $\beta_0((x_1, x_2), (y_1, y_2)) := x_1 y_1 - 3x_1 y_2 + 5x_2 y_2$, and has the coordinate representation $\sum_{k=1}^2 \sum_{j=1}^2 A_{j, k} x_j x_k$ with $A = \begin{pmatrix} 1 & -3 \\ 0 & 5 \end{pmatrix} \in \mathbb{F}^{2 \times 2}$.

---
### Quadratic Form Implies Coordinate Representation
Suppose $q$ is a quadratic form on $\mathbb{F}^n$. By the [[Chapter 1 - Bilinear Forms and Quadratic Forms|definition of a quadratic form]], there exists a bilinear form $\beta \in (\mathbb{F}^n)^{(2)}$ such that $q = q_\beta$, meaning $q(v) = \beta(v, v)$ for all $v \in \mathbb{F}^n$. Let $A := \mathcal{M}(\beta, (e_1, \dots, e_n)) \in \mathbb{F}^{n \times n}$, so that $A_{j, k} = \beta(e_j, e_k)$ for all $j, k \in \{1, \dots, n\}$. For every $(x_1, \dots, x_n) = \sum_{j=1}^n x_j e_j \in \mathbb{F}^n$, bilinearity of $\beta$ yields
$$
\begin{gather}
q(x_1, \dots, x_n) = \beta\left(\sum_{j=1}^n x_j e_j, \sum_{k=1}^n x_k e_k\right) = \sum_{k=1}^n \sum_{j=1}^n x_j x_k \beta(e_j, e_k) = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j x_k. \tag{1}
\end{gather}
$$
Thus there exist scalars $A_{j, k} \in \mathbb{F}$ ($j, k \in \{1, \dots, n\}$) satisfying the required representation.

---
### Coordinate Representation Implies Quadratic Form
Conversely, suppose there exist scalars $A_{j, k} \in \mathbb{F}$ for $j, k \in \{1, \dots, n\}$ such that
$$
\begin{gather}
q(x_1, \dots, x_n) = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j x_k \qquad \forall (x_1, \dots, x_n) \in \mathbb{F}^n. \tag{2}
\end{gather}
$$
Define a function $\beta : \mathbb{F}^n \times \mathbb{F}^n \to \mathbb{F}$ by
$$
\begin{gather}
\beta((x_1, \dots, x_n), (y_1, \dots, y_n)) := \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j y_k. \tag{3}
\end{gather}
$$
To verify that $\beta \in (\mathbb{F}^n)^{(2)}$, fix $y = (y_1, \dots, y_n) \in \mathbb{F}^n$. For any $x = (x_1, \dots, x_n)$, $x' = (x'_1, \dots, x'_n) \in \mathbb{F}^n$, and $\lambda \in \mathbb{F}$,
$$\beta(x + x', y) = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} (x_j + x'_j) y_k = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j y_k + \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x'_j y_k = \beta(x, y) + \beta(x', y),$$
$$\beta(\lambda x, y) = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} (\lambda x_j) y_k = \lambda \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j y_k = \lambda \beta(x, y),$$
so $x \mapsto \beta(x, y)$ is a linear functional on $\mathbb{F}^n$. Symmetrically, for any fixed $x = (x_1, \dots, x_n) \in \mathbb{F}^n$, any $y, y' \in \mathbb{F}^n$, and any $\lambda \in \mathbb{F}$,
$$\beta(x, y + y') = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j (y_k + y'_k) = \beta(x, y) + \beta(x, y'), \qquad \beta(x, \lambda y) = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j (\lambda y_k) = \lambda \beta(x, y),$$
so $y \mapsto \beta(x, y)$ is also a linear functional on $\mathbb{F}^n$. Hence $\beta \in (\mathbb{F}^n)^{(2)}$. Setting $y = x$ in step 3 and comparing with step 2 yields
$$q_\beta(x_1, \dots, x_n) = \beta((x_1, \dots, x_n), (x_1, \dots, x_n)) = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j x_k = q(x_1, \dots, x_n)$$
for all $(x_1, \dots, x_n) \in \mathbb{F}^n$. Therefore $q = q_\beta$, proving that $q$ is a quadratic form on $\mathbb{F}^n$.

$$
\textbf{Q.E.D.}
$$
