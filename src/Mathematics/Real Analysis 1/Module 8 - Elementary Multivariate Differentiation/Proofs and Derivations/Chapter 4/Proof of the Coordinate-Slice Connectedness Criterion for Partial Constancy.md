---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 2$, let $G \subseteq \mathbb{R}^m$ be an open set, fix a coordinate index $k \in \{1, \dots, m\}$, and let $\pi_{\hat{k}} : \mathbb{R}^m \to \mathbb{R}^{m-1}$ denote the coordinate projection omitting the $k$-th entry, defined by $\pi_{\hat{k}}(x^1, \dots, x^m) := (x^1, \dots, x^{k-1}, x^{k+1}, \dots, x^m)$. For each $u = (u^1, \dots, u^{m-1}) \in \pi_{\hat{k}}(G)$, define the $k$-th coordinate insertion mapping $s_u : \mathbb{R} \to \mathbb{R}^m$ by
$$
\begin{gather}
s_u(t) := (u^1, \dots, u^{k-1}, t, u^k, \dots, u^{m-1}) \qquad (t \in \mathbb{R}), \tag{1}
\end{gather}
$$
so that $\pi_{\hat{k}}\bigl(s_u(t)\bigr) = u$ and $I_k(u) := \{t \in \mathbb{R} \mid s_u(t) \in G\} = s_u^{-1}(G) \subseteq \mathbb{R}$. Assume that $f : G \to \mathbb{R}$ satisfies $\partial_k f(x) = 0$ for every $x \in G$.

---
# Proposition 1
Fix an arbitrary $u \in \pi_{\hat{k}}(G)$. By definition of the image $\pi_{\hat{k}}(G)$, there exists a point $x = (x^1, \dots, x^m) \in G$ such that $\pi_{\hat{k}}(x) = u$, which gives $s_u(x^k) = x \in G$ and hence $x^k \in I_k(u)$, proving $I_k(u) \neq \emptyset$.

In step 1, every coordinate function of $s_u : \mathbb{R} \to \mathbb{R}^m$ is either a constant $u^j$ or the identity $t \mapsto t$, hence continuous everywhere on $\mathbb{R}$ by [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]]. By [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]], $s_u : \mathbb{R} \to \mathbb{R}^m$ is continuous on $\mathbb{R}$. Because $G$ is open in $\mathbb{R}^m$ and $I_k(u) = s_u^{-1}(G)$, [[Proof of the Topological Open-Preimage Characterization of Continuity|the topological open-preimage characterization of continuity]] establishes that $I_k(u)$ is an open subset of $\mathbb{R}$.

Let $J \subseteq I_k(u)$ be an arbitrary connected component (maximal connected, or equivalently maximal path-connected, subset) of $I_k(u)$. Because $J$ is non-empty, fix any $t_0 \in J \subseteq I_k(u)$. Since $I_k(u)$ is open in $\mathbb{R}$, there exists $r > 0$ such that $(t_0 - r, t_0 + r) \subseteq I_k(u)$. By [[Proof of the Characterization of Path-Connected Subsets of R as Intervals|the characterization of path-connected subsets of $\mathbb{R}$ as intervals]], the open interval $(t_0 - r, t_0 + r)$ is path-connected (and connected) and contains $t_0$, so maximality of the connected component $J$ forces $(t_0 - r, t_0 + r) \subseteq J$. Thus $J$ is open in $\mathbb{R}$ and contains strictly more than one point; applying [[Proof of the Characterization of Path-Connected Subsets of R as Intervals|the same characterization]] (noting that on open subsets of $\mathbb{R}$ connectedness and path-connectedness agree: if $J$ failed to be an interval, a gap point $c \notin J$ between two points of $J$ would split $J$ into two non-empty relatively open sets $J \cap (-\infty, c)$ and $J \cap (c, \infty)$) shows that $J$ is a non-degenerate open subinterval of $\mathbb{R}$.

Define the slice restriction $\varphi : J \to \mathbb{R}$ by:
$$
\begin{gather}
\varphi(t) := f\bigl(s_u(t)\bigr) \qquad \text{for all } t \in J. \tag{2}
\end{gather}
$$
Fix an arbitrary $t \in J$. Because $J$ is open in $\mathbb{R}$, $t \in \operatorname{int}(J) = J$, and for every non-zero displacement $\tau \in \mathbb{R} \setminus \{0\}$ with $t + \tau \in J$, step 1 gives $s_u(t + \tau) = s_u(t) + \tau e_k \in G$, where $e_k$ is the $k$-th standard basis vector of $\mathbb{R}^m$. Consequently,
$$
\begin{gather}
\frac{\varphi(t + \tau) - \varphi(t)}{\tau} = \frac{f\bigl(s_u(t) + \tau e_k\bigr) - f\bigl(s_u(t)\bigr)}{\tau}. \tag{3}
\end{gather}
$$
Passing to the limit as $\tau \to 0$ in step 3 yields the existence of the derivative $\varphi'(t)$ and its vanishing by hypothesis:
$$
\begin{gather}
\varphi'(t) = \lim_{\substack{\tau \to 0 \\ t + \tau \in J}} \frac{\varphi(t + \tau) - \varphi(t)}{\tau} = \lim_{\substack{\tau \to 0 \\ s_u(t) + \tau e_k \in G}} \frac{f\bigl(s_u(t) + \tau e_k\bigr) - f\bigl(s_u(t)\bigr)}{\tau} = \partial_k f\bigl(s_u(t)\bigr) = 0. \tag{4}
\end{gather}
$$
By [[Proof of the Equivalence of Differentiability and Derivative Existence|the equivalence of differentiability and derivative existence]], $\varphi$ is differentiable on the non-degenerate interval $J$ with $\varphi'(t) = 0$ for all $t \in J$ (step 4). Therefore [[Proof of the Characterization of Constant Functions|the characterization of constant functions]] establishes that $\varphi$ is identically constant on $J$, so $f\bigl(s_u(t)\bigr)$ is constant on every connected component (open subinterval) of $I_k(u)$.

---
# Proposition 2
Assume that every coordinate slice $I_k(u)$ ($u \in \pi_{\hat{k}}(G)$) is connected in $\mathbb{R}$. By Part 1 and [[Proof of the Characterization of Path-Connected Subsets of R as Intervals|the characterization of path-connected subsets of $\mathbb{R}$ as intervals]], each $I_k(u)$ is a single non-empty open interval in $\mathbb{R}$ and therefore coincides with its sole connected component. Let $x_1, x_2 \in G$ be any two points satisfying $\pi_{\hat{k}}(x_1) = \pi_{\hat{k}}(x_2) =: u \in \pi_{\hat{k}}(G)$. Then $x_1 = s_u(x_1^k)$ and $x_2 = s_u(x_2^k)$ with $x_1^k, x_2^k \in I_k(u)$. Applying Part 1 on the connected slice $I_k(u)$ gives $f(x_1) = f\bigl(s_u(x_1^k)\bigr) = f\bigl(s_u(x_2^k)\bigr) = f(x_2)$, so $f$ is globally independent of $x^k$ on $G$.

In particular, suppose $G$ is convex, let $u \in \pi_{\hat{k}}(G)$, and let $t_1, t_2 \in I_k(u)$ satisfy $t_1 \le t_2$. Then $s_u(t_1), s_u(t_2) \in G$. For every $\lambda \in [0, 1]$, convexity of $G$ together with step 1 gives:
$$
\begin{gather}
s_u\bigl((1 - \lambda)t_1 + \lambda t_2\bigr) = (1 - \lambda)s_u(t_1) + \lambda s_u(t_2) \in G, \tag{5}
\end{gather}
$$
whence $(1 - \lambda)t_1 + \lambda t_2 \in I_k(u)$. Because $[t_1, t_2] \subseteq I_k(u)$ for every $t_1 \le t_2$ in $I_k(u)$, $I_k(u)$ is an interval (connected) in $\mathbb{R}$. The preceding paragraph then ensures that $f$ is globally independent of $x^k$ on $G$.

---
# Proposition 3
Consider the slit subset $G_0 := \mathbb{R}^2 \setminus R_0 \subset \mathbb{R}^2$, where $R_0 := \{(x^1, 0) \in \mathbb{R}^2 \mid x^1 \ge 0\}$. First verify that $G_0$ is a domain in $\mathbb{R}^2$:
- **Openness of $G_0$:** Let $x = (x^1, x^2) \in G_0$ be arbitrary. If $x^2 \neq 0$, set $\delta := |x^2| > 0$; every $y = (y^1, y^2) \in B(x; \delta)$ satisfies $|y^2 - x^2| \le \|y - x\|_2 < |x^2|$, forcing $y^2 \neq 0$ and hence $y \in G_0$. If $x^2 = 0$, then $x \notin R_0$ forces $x^1 < 0$; setting $\delta := -x^1 > 0$, every $y = (y^1, y^2) \in B(x; \delta)$ satisfies $|y^1 - x^1| \le \|y - x\|_2 < -x^1$, forcing $y^1 < 0$ and hence $y \in G_0$. Thus every $x \in G_0$ is an interior point of $G_0$, so $G_0$ is open.
- **Path-connectedness of $G_0$:** Note $p_* := (-1, 0) \in G_0$ (so $G_0 \neq \emptyset$). For any $x = (x^1, x^2) \in G_0$, define the affine segment $\gamma_x : [0, 1] \to \mathbb{R}^2$ by $\gamma_x(t) := (1 - t)x + t p_*$. If $x^2 \neq 0$, then $\gamma_x^2(t) = (1 - t)x^2 \neq 0$ for all $t \in [0, 1)$ and $\gamma_x(1) = (-1, 0) \notin R_0$; if $x^2 = 0$, then $x^1 < 0$ and $\gamma_x^1(t) = (1 - t)x^1 - t < 0$ for all $t \in [0, 1]$. Thus $\gamma_x([0, 1]) \subseteq G_0$ in every case. Given any $a, b \in G_0$, define $\Gamma : [0, 1] \to G_0$ by:
  $$
  \begin{gather}
  \Gamma(t) := \begin{cases} \gamma_a(2t), & t \in \bigl[0, \tfrac{1}{2}\bigr], \\[1.5mm] \gamma_b(2 - 2t), & t \in \bigl[\tfrac{1}{2}, 1\bigr]. \end{cases} \tag{6}
  \end{gather}
  $$
  At $t = \frac{1}{2}$, both branches agree at $\gamma_a(1) = p_* = \gamma_b(1)$, and setting $M := \max\bigl(\|a - p_*\|_2,\, \|b - p_*\|_2\bigr)$ gives $\|\Gamma(t_1) - \Gamma(t_2)\|_2 \le 2M|t_1 - t_2|$ for all $t_1, t_2 \in [0, 1]$ (for $t_1 \le \frac{1}{2} \le t_2$, $\|\Gamma(t_1) - \Gamma(t_2)\|_2 \le \|\Gamma(t_1) - p_*\|_2 + \|p_* - \Gamma(t_2)\|_2 \le 2M\bigl((\tfrac{1}{2} - t_1) + (t_2 - \tfrac{1}{2})\bigr) = 2M|t_1 - t_2|$). Thus $\Gamma$ is continuous on $[0, 1]$ with $\Gamma(0) = a$ and $\Gamma(1) = b$, proving $G_0$ is path-connected.

Now examine $f_0 : G_0 \to \mathbb{R}$ defined by:
$$
\begin{gather}
f_0(x^1, x^2) := \begin{cases} (x^1)^2, & x^1 > 0,\; x^2 > 0, \\[1.5mm] -(x^1)^2, & x^1 > 0,\; x^2 < 0, \\[1.5mm] 0, & x^1 \le 0. \end{cases} \tag{7}
\end{gather}
$$
Decompose $G_0$ into the three open quadrants/half-plane $U_+ := \{(x^1, x^2) \in G_0 \mid x^1 > 0, x^2 > 0\}$, $U_- := \{(x^1, x^2) \in G_0 \mid x^1 > 0, x^2 < 0\}$, and $U_0 := \{(x^1, x^2) \in G_0 \mid x^1 < 0\}$, together with the vertical axis segment $L_0 := \{(0, x^2) \mid x^2 \in \mathbb{R} \setminus \{0\}\}$.
- On $U_+$, $f_0(x^1, x^2) = (x^1)^2$, which is polynomial and therefore continuous with $\partial_1 f_0(x^1, x^2) = 2x^1$ and $\partial_2 f_0(x^1, x^2) = 0$.
- On $U_-$, $f_0(x^1, x^2) = -(x^1)^2$, which is polynomial and therefore continuous with $\partial_1 f_0(x^1, x^2) = -2x^1$ and $\partial_2 f_0(x^1, x^2) = 0$.
- On $U_0$, $f_0(x^1, x^2) = 0$, which is constant and therefore continuous with $\partial_1 f_0(x^1, x^2) = 0$ and $\partial_2 f_0(x^1, x^2) = 0$.
- At any point $(0, x^2) \in L_0$ (with $x^2 \neq 0$):
  - For every $(y^1, y^2) \in G_0$, step 7 gives $|f_0(y^1, y^2) - f_0(0, x^2)| \le (y^1)^2 \le d\bigl((y^1, y^2), (0, x^2)\bigr)^2 \to 0$ as $(y^1, y^2) \to (0, x^2)$, so $f_0$ is continuous at $(0, x^2)$.
  - For $|\tau| < |x^2|$, $(0, x^2 + \tau) \in L_0 \subset G_0$ satisfies $f_0(0, x^2 + \tau) - f_0(0, x^2) = 0$, giving $\partial_2 f_0(0, x^2) = 0$.
  - For every $\tau \neq 0$, $|f_0(\tau, x^2) - f_0(0, x^2)| \le \tau^2$ gives $\left|\frac{f_0(\tau, x^2) - f_0(0, x^2)}{\tau}\right| \le |\tau| \to 0$ as $\tau \to 0$, proving $\partial_1 f_0(0, x^2) = 0$.

Consequently, both $\partial_1 f_0$ and $\partial_2 f_0$ exist everywhere on $G_0$, with $\partial_2 f_0 \equiv 0$ on $G_0$ (hence continuous on $G_0$), and $|\partial_1 f_0(y^1, y^2)| \le 2|y^1|$ for all $(y^1, y^2) \in G_0$. Since $\partial_1 f_0$ is continuous on the open sets $U_+, U_-, U_0$ by [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]] and satisfies $|\partial_1 f_0(y^1, y^2) - \partial_1 f_0(0, x^2)| \le 2|y^1| \le 2\,d\bigl((y^1, y^2), (0, x^2)\bigr) \to 0$ as $(y^1, y^2) \to (0, x^2)$ at every point of $L_0$, both partial derivatives are continuous everywhere on $G_0$, so $f_0 \in C^1(G_0, \mathbb{R})$, and hence $f_0$ is differentiable everywhere on $G_0$ since [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]].

Finally, both $(1, 1)$ and $(1, -1)$ belong to $G_0$ and share the same projection $\pi_{\hat{2}}(1, 1) = 1 = \pi_{\hat{2}}(1, -1)$ (their coordinate slice $I_2(1) = (-\infty, 0) \cup (0, \infty)$ is disconnected by the slit), yet step 7 gives:
$$
\begin{gather}
f_0(1, 1) = 1^2 = 1 \neq -1 = -(1^2) = f_0(1, -1). \tag{8}
\end{gather}
$$
Step 8 confirms that path-connectedness of $G_0$ with $\partial_2 f_0 \equiv 0$ does not imply global independence of $x^2$.
$$\textbf{Q.E.D.}$$
