---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$, and let $m$ be a positive integer. Let $\alpha \in V^{(m)}$ be an $m$-linear form on $V$ satisfying the adjacent-equality condition:
$$
\begin{gather}
\alpha(v_1, \dots, v_m) = 0 \quad \text{whenever } v_1, \dots, v_m \in V \text{ satisfy } v_j = v_{j+1} \text{ for some } j \in \{1, \dots, m-1\}. \tag{1}
\end{gather}
$$
Recall that $\alpha$ is alternating ($\alpha \in V^{(m)}_{\mathrm{alt}}$) if $\alpha(v_1, \dots, v_m) = 0$ whenever $v_1, \dots, v_m \in V$ satisfy $v_j = v_k$ for some two distinct indices $j, k \in \{1, \dots, m\}$.

Taking $V = \mathbb{F}^2$, $m = 2$, and $\alpha\bigl((x_1, x_2), (y_1, y_2)\bigr) := x_1 y_2 - x_2 y_1$ supplies an explicit **Non-Vacuity Witness**: $\alpha \in (\mathbb{F}^2)^{(2)}$ is nonzero (since $\alpha\bigl((1, 0), (0, 1)\bigr) = 1$), satisfies $\alpha(v, v) = x_1 x_2 - x_2 x_1 = 0$ for all $v = (x_1, x_2) \in \mathbb{F}^2$, and is alternating.

---
### Boundary Case $m = 1$
If $m = 1$, there do not exist two distinct indices $j, k \in \{1\}$. Consequently, the condition for $\alpha$ to be alternating holds vacuously, so every $1$-linear form (every linear functional $\alpha \in V'$) lies in $V^{(1)}_{\mathrm{alt}}$.

---
### Adjacent-Swap Sign Reversal for $m \ge 2$
Assume now that $m \ge 2$. First prove that swapping any two adjacent entries in $\alpha(v_1, \dots, v_m)$ multiplies the value by $-1$. Fix $v_1, \dots, v_m \in V$ and $j \in \{1, \dots, m-1\}$. Forming the list in which both slot $j$ and slot $j + 1$ hold $v_j + v_{j+1}$ and all other slots hold $v_r$ ($r \notin \{j, j+1\}$), step 1 gives
$$
0 = \alpha(v_1, \dots, v_{j-1}, v_j + v_{j+1}, v_j + v_{j+1}, v_{j+2}, \dots, v_m).
$$
Applying linearity of $\alpha$ in slot $j$ and then linearity of $\alpha$ in slot $j + 1$ expands the right-hand side as
$$
\begin{aligned}
0 &= \alpha(v_1, \dots, v_{j-1}, v_j, v_j + v_{j+1}, v_{j+2}, \dots, v_m)
   + \alpha(v_1, \dots, v_{j-1}, v_{j+1}, v_j + v_{j+1}, v_{j+2}, \dots, v_m) \\
  &= \alpha(v_1, \dots, v_{j-1}, v_j, v_j, v_{j+2}, \dots, v_m)
   + \alpha(v_1, \dots, v_{j-1}, v_j, v_{j+1}, v_{j+2}, \dots, v_m) \\
  &\quad + \alpha(v_1, \dots, v_{j-1}, v_{j+1}, v_j, v_{j+2}, \dots, v_m)
   + \alpha(v_1, \dots, v_{j-1}, v_{j+1}, v_{j+1}, v_{j+2}, \dots, v_m).
\end{aligned}
$$
By step 1, both $\alpha(v_1, \dots, v_{j-1}, v_j, v_j, v_{j+2}, \dots, v_m) = 0$ and $\alpha(v_1, \dots, v_{j-1}, v_{j+1}, v_{j+1}, v_{j+2}, \dots, v_m) = 0$. Therefore,
$$
\begin{gather}
\alpha(v_1, \dots, v_{j-1}, v_{j+1}, v_j, v_{j+2}, \dots, v_m) = -\alpha(v_1, \dots, v_{j-1}, v_j, v_{j+1}, v_{j+2}, \dots, v_m). \tag{2}
\end{gather}
$$

---
### General Equal-Entry Vanishing by Induction
Let $v_1, \dots, v_m \in V$ be a list such that $v_j = v_k$ for some distinct $j, k \in \{1, \dots, m\}$. Relabeling if necessary so that $j < k$, one has $1 \le j < k \le m$. Set $d := k - j \ge 1$. Prove by induction on $d \ge 1$ that $\alpha(v_1, \dots, v_m) = 0$.

- **Base case ($d = 1$).** Here $k = j + 1$, so $v_j = v_{j+1}$ with $j \in \{1, \dots, m-1\}$. By step 1, $\alpha(v_1, \dots, v_m) = 0$.
- **Inductive step.** Suppose $d \ge 2$ and that $\alpha(w_1, \dots, w_m) = 0$ whenever $w_1, \dots, w_m \in V$ satisfy $w_p = w_q$ with $q - p = d - 1$. Because $k - j = d \ge 2$, the index $k - 1$ satisfies $j < k - 1 < k \le m$. Applying step 2 to the adjacent slots $k - 1$ and $k$ gives
  $$
  \alpha(v_1, \dots, v_{k-1}, v_k, v_{k+1}, \dots, v_m) = -\alpha(v_1, \dots, v_{k-2}, v_k, v_{k-1}, v_{k+1}, \dots, v_m).
  $$
  Let $(w_1, \dots, w_m) := (v_1, \dots, v_{k-2}, v_k, v_{k-1}, v_{k+1}, \dots, v_m)$. Because $j \le k - 2$, one has $w_j = v_j$ and $w_{k-1} = v_k$, so $w_j = w_{k-1}$ with $(k - 1) - j = d - 1$. By the inductive hypothesis, $\alpha(w_1, \dots, w_m) = 0$, and hence
  $$
  \alpha(v_1, \dots, v_m) = -\alpha(w_1, \dots, w_m) = 0.
  $$

By induction, $\alpha(v_1, \dots, v_m) = 0$ for all lists $v_1, \dots, v_m \in V$ with two equal entries at distinct indices. Hence $\alpha \in V^{(m)}_{\mathrm{alt}}$.
$$
\textbf{Q.E.D.}
$$