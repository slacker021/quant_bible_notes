---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$, and let $m \ge 2$ be an integer (for $m = 1$, there do not exist two distinct slots in $\{1\}$, so the statement holds vacuously). Let $\alpha \in V^{(m)}_{\mathrm{alt}}$ be an alternating $m$-linear form on $V$, let $v_1, \dots, v_m \in V$, and let $j, k \in \{1, \dots, m\}$ be two distinct slot indices with $1 \le j < k \le m$.

Taking $V = \mathbb{F}^2$, $m = 2$, $\alpha\bigl((x_1, x_2), (y_1, y_2)\bigr) := x_1 y_2 - x_2 y_1 \in V^{(2)}_{\mathrm{alt}}$, $v_1 = (1, 0)$, and $v_2 = (0, 1)$ supplies an explicit **Non-Vacuity Witness**: $\alpha(v_1, v_2) = 1$, and swapping slots $j = 1$ and $k = 2$ gives $\alpha(v_2, v_1) = -1 = -\alpha(v_1, v_2)$.

---
### Polarizing Slots $j$ and $k$
Define a list $u_1, \dots, u_m \in V$ by setting
$$
u_r := \begin{cases} v_j + v_k & \text{if } r \in \{j, k\}, \\ v_r & \text{if } r \in \{1, \dots, m\} \setminus \{j, k\}. \end{cases}
$$
Because $j \neq k$ and $u_j = u_k = v_j + v_k$, the alternating property of $\alpha$ implies
$$
0 = \alpha(u_1, \dots, u_m) = \alpha(v_1, \dots, v_{j-1}, v_j + v_k, v_{j+1}, \dots, v_{k-1}, v_j + v_k, v_{k+1}, \dots, v_m).
$$
Applying linearity of $\alpha$ in slot $j$ (with all other slots fixed) gives
$$
\begin{aligned}
0 &= \alpha(v_1, \dots, v_{j-1}, v_j, v_{j+1}, \dots, v_{k-1}, v_j + v_k, v_{k+1}, \dots, v_m) \\
  &\quad + \alpha(v_1, \dots, v_{j-1}, v_k, v_{j+1}, \dots, v_{k-1}, v_j + v_k, v_{k+1}, \dots, v_m).
\end{aligned}
$$
Applying linearity of $\alpha$ in slot $k$ to each of these two terms yields
$$
\begin{aligned}
0 &= \alpha(v_1, \dots, v_{j-1}, v_j, v_{j+1}, \dots, v_{k-1}, v_j, v_{k+1}, \dots, v_m) \\
  &\quad + \alpha(v_1, \dots, v_{j-1}, v_j, v_{j+1}, \dots, v_{k-1}, v_k, v_{k+1}, \dots, v_m) \\
  &\quad + \alpha(v_1, \dots, v_{j-1}, v_k, v_{j+1}, \dots, v_{k-1}, v_j, v_{k+1}, \dots, v_m) \\
  &\quad + \alpha(v_1, \dots, v_{j-1}, v_k, v_{j+1}, \dots, v_{k-1}, v_k, v_{k+1}, \dots, v_m).
\end{aligned}
$$
Because $j \neq k$ and $\alpha \in V^{(m)}_{\mathrm{alt}}$, the first term (which has $v_j$ in both slot $j$ and slot $k$) and the fourth term (which has $v_k$ in both slot $j$ and slot $k$) both equal $0$. Consequently,
$$
0 = \alpha(v_1, \dots, v_m) + \alpha(v_1, \dots, v_{j-1}, v_k, v_{j+1}, \dots, v_{k-1}, v_j, v_{k+1}, \dots, v_m),
$$
and rearranging yields
$$
\alpha(v_1, \dots, v_{j-1}, v_k, v_{j+1}, \dots, v_{k-1}, v_j, v_{k+1}, \dots, v_m) = -\alpha(v_1, \dots, v_m).
$$
$$
\textbf{Q.E.D.}
$$