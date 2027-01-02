---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$, and let $m$ be a positive integer. Let $\alpha \in V^{(m)}$ be an $m$-linear form on $V$, and consider the adjacent-equality condition:
$$
\begin{gather}
\alpha(v_1, \dots, v_m) = 0 \quad \text{whenever } v_1, \dots, v_m \in V \text{ satisfy } v_j = v_{j+1} \text{ for some } j \in \{1, \dots, m-1\}. \tag{1}
\end{gather}
$$
Recall that $\alpha$ is alternating ($\alpha \in V^{(m)}_{\mathrm{alt}}$) if $\alpha(v_1, \dots, v_m) = 0$ whenever $v_1, \dots, v_m \in V$ satisfy $v_j = v_k$ for some two distinct indices $j, k \in \{1, \dots, m\}$.

Taking $V = \mathbb{F}^2$, $m = 2$, and $\alpha\bigl((x_1, x_2), (y_1, y_2)\bigr) := x_1 y_2 - x_2 y_1$ supplies an explicit **Non-Vacuity Witness**: $\alpha \in (\mathbb{F}^2)^{(2)}$ is nonzero (since $\alpha\bigl((1, 0), (0, 1)\bigr) = 1$), satisfies $\alpha(v, v) = x_1 x_2 - x_2 x_1 = 0$ for all $v = (x_1, x_2) \in \mathbb{F}^2$, and is alternating.

---
### Boundary Case $m = 1$
If $m = 1$, there do not exist two distinct indices $j, k \in \{1\}$, and the index set $\{1, \dots, m - 1\}$ is empty. Consequently, both the alternating condition and step 1 hold vacuously, so the equivalence holds vacuously and every $1$-linear form (every linear functional $\alpha \in V'$) lies in $V^{(1)}_{\mathrm{alt}}$.

---
### Forward Direction for $m \ge 2$
Assume now that $m \ge 2$ and that $\alpha \in V^{(m)}_{\mathrm{alt}}$. Let $v_1, \dots, v_m \in V$ satisfy $v_j = v_{j+1}$ for some $j \in \{1, \dots, m - 1\}$. Because $j$ and $j + 1$ are distinct indices in $\{1, \dots, m\}$, the definition of an alternating $m$-linear form yields $\alpha(v_1, \dots, v_m) = 0$. Hence step 1 holds.

---
### Adjacent-Swap Sign Reversal for $m \ge 2$
For the converse, assume now that $m \ge 2$ and that $\alpha$ satisfies step 1. First prove that swapping any two adjacent entries in $\alpha(v_1, \dots, v_m)$ multiplies the value by $-1$. Fix $v_1, \dots, v_m \in V$ and $j \in \{1, \dots, m-1\}$. Forming the list in which both slot $j$ and slot $j + 1$ hold $v_j + v_{j+1}$ and all other slots hold $v_r$ ($r \notin \{j, j+1\}$), step 1 gives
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
Prove by induction on $d \in \{1, \dots, m - 1\}$ that for all $v_1, \dots, v_m \in V$ and all indices $j, k$ with $1 \le j < k \le m$ and $k - j = d$, if $v_j = v_k$ then $\alpha(v_1, \dots, v_m) = 0$.

- **Base case ($d = 1$).** Let $v_1, \dots, v_m \in V$ and $1 \le j < k \le m$ satisfy $k - j = 1$ and $v_j = v_k$. Then $k = j + 1$ with $j \in \{1, \dots, m - 1\}$, so $v_j = v_{j+1}$ and step 1 gives $\alpha(v_1, \dots, v_m) = 0$.
- **Inductive step.** Suppose $2 \le d \le m - 1$ and that $\alpha(w_1, \dots, w_m) = 0$ whenever $w_1, \dots, w_m \in V$ satisfy $w_p = w_q$ for some indices $1 \le p < q \le m$ with $q - p = d - 1$. Let $v_1, \dots, v_m \in V$ and $1 \le j < k \le m$ satisfy $k - j = d$ and $v_j = v_k$. Because $k - j = d \ge 2$, the indices satisfy $1 \le j \le k - 2 < k - 1 < k \le m$, so $k - 1 \in \{1, \dots, m - 1\}$. Applying step 2 to the adjacent slots $k - 1$ and $k$ gives (with $v_{k+1}, \dots, v_m$ omitted when $k = m$)
  $$
  \alpha(v_1, \dots, v_{k-2}, v_{k-1}, v_k, v_{k+1}, \dots, v_m) = -\alpha(v_1, \dots, v_{k-2}, v_k, v_{k-1}, v_{k+1}, \dots, v_m).
  $$
  Let $(w_1, \dots, w_m) := (v_1, \dots, v_{k-2}, v_k, v_{k-1}, v_{k+1}, \dots, v_m)$. Because $1 \le j \le k - 2$, one has $w_j = v_j$ and $w_{k-1} = v_k$, so $w_j = w_{k-1}$ with $1 \le j < k - 1 \le m$ and $(k - 1) - j = d - 1$. By the inductive hypothesis, $\alpha(w_1, \dots, w_m) = 0$, and hence
  $$
  \alpha(v_1, \dots, v_m) = -\alpha(w_1, \dots, w_m) = 0.
  $$

Now let $v_1, \dots, v_m \in V$ be any list such that $v_j = v_k$ for some distinct $j, k \in \{1, \dots, m\}$. Relabeling if necessary so that $j < k$ yields $1 \le j < k \le m$ and $d := k - j \in \{1, \dots, m - 1\}$. By induction, $\alpha(v_1, \dots, v_m) = 0$. Hence $\alpha \in V^{(m)}_{\mathrm{alt}}$.
$$
\textbf{Q.E.D.}
$$