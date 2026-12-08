---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 2$, let $G \subseteq \mathbb{R}^m$ be an open set, let $i, j \in \{1, \dots, m\}$ with $i \neq j$, and let $f : G \to \mathbb{R}$ possess the first partial derivatives $\partial_i f, \partial_j f$ and both mixed second partial derivatives $\partial_{ij} f = \partial_i(\partial_j f)$ and $\partial_{ji} f = \partial_j(\partial_i f)$ everywhere on $G$. Fix a point $x \in G$ at which both $\partial_{ij} f : G \to \mathbb{R}$ and $\partial_{ji} f : G \to \mathbb{R}$ are continuous. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norm]] $\|\cdot\|_2$ and standard orthonormal basis $\{e_1, \dots, e_m\}$.

Because $G$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open]] in $\mathbb{R}^m$ and $x \in G$, there exists a radius $r > 0$ such that $B(x; r) \subseteq G$. Let $h^i, h^j \in \mathbb{R} \setminus \{0\}$ be arbitrary non-zero increments satisfying $\sqrt{(h^i)^2 + (h^j)^2} < r$, and define the rectangular finite difference:
$$
\begin{gather}
F(h^i, h^j) := f(x + h^i e_i + h^j e_j) - f(x + h^i e_i) - f(x + h^j e_j) + f(x). \tag{1}
\end{gather}
$$
Because $i \neq j$, the basis vectors $e_i$ and $e_j$ are orthogonal, so every point $x + t h^i e_i + s h^j e_j$ with $(t, s) \in [0, 1]^2$ satisfies:
$$
\begin{gather}
\|(x + t h^i e_i + s h^j e_j) - x\|_2 = \sqrt{t^2 (h^i)^2 + s^2 (h^j)^2} \le \sqrt{(h^i)^2 + (h^j)^2} < r, \tag{2}
\end{gather}
$$
placing the entire closed rectangle $\{x + t h^i e_i + s h^j e_j \mid t, s \in [0, 1]\}$ inside the open ball $B(x; r) \subseteq G$.

First express step 1 in terms of $\partial_{ji} f$ by defining $\phi : [0, 1] \to \mathbb{R}$ as:
$$
\begin{gather}
\phi(t) := f(x + t h^i e_i + h^j e_j) - f(x + t h^i e_i) \qquad \text{for all } t \in [0, 1]. \tag{3}
\end{gather}
$$
Fix any $t \in [0, 1]$. By step 2, both $p_1(t) := x + t h^i e_i + h^j e_j$ and $p_0(t) := x + t h^i e_i$ lie in the open set $B(x; r) \subseteq G$, so for sufficiently small $\tau \neq 0$, $p_1(t) + \tau h^i e_i \in B(x; r)$ and $p_0(t) + \tau h^i e_i \in B(x; r)$. Substituting $\sigma := \tau h^i \neq 0$ (as $h^i \neq 0$), applying existence of $\partial_i f$ at $p_1(t)$ and $p_0(t)$, and invoking [[Proof of Arithmetic Operations on Limits|arithmetic operations on limits]] yields:
$$
\begin{align}
\phi'(t) &= \lim_{\substack{\tau \to 0 \\ t + \tau \in [0, 1]}} \frac{\phi(t + \tau) - \phi(t)}{\tau} \nonumber \\[2mm]
&= \lim_{\substack{\tau \to 0 \\ t + \tau \in [0, 1]}} h^i \left(\frac{f\bigl(p_1(t) + \tau h^i e_i\bigr) - f\bigl(p_1(t)\bigr)}{\tau h^i} - \frac{f\bigl(p_0(t) + \tau h^i e_i\bigr) - f\bigl(p_0(t)\bigr)}{\tau h^i}\right) \nonumber \\[2mm]
&= h^i \bigl(\partial_i f(x + t h^i e_i + h^j e_j) - \partial_i f(x + t h^i e_i)\bigr). \tag{4}
\end{align}
$$
Thus $\phi$ is [[Proof of the Equivalence of Differentiability and Derivative Existence|differentiable at every $t \in [0, 1]$]] and [[Proof that Differentiability Implies Continuity|continuous on $[0, 1]$]]. Applying [[Proof of Lagrange's Finite-Increment Theorem|Lagrange's Finite-Increment Theorem]] to $\phi$ on $[0, 1]$ ($0 < 1$) gives $\theta_1 \in (0, 1)$ such that $F(h^i, h^j) = \phi(1) - \phi(0) = \phi'(\theta_1)$, i.e.:
$$
\begin{gather}
F(h^i, h^j) = h^i \bigl(\partial_i f(x + \theta_1 h^i e_i + h^j e_j) - \partial_i f(x + \theta_1 h^i e_i)\bigr). \tag{5}
\end{gather}
$$
Define next $\psi : [0, 1] \to \mathbb{R}$ by $\psi(s) := \partial_i f(x + \theta_1 h^i e_i + s h^j e_j)$ for $s \in [0, 1]$. By step 2, $x + \theta_1 h^i e_i + s h^j e_j \in B(x; r) \subseteq G$ for every $s \in [0, 1]$. Because $\partial_{ji} f = \partial_j(\partial_i f)$ exists everywhere on $G$ and $h^j \neq 0$, rescaling difference quotients by $h^j$ as in step 4 shows that $\psi$ is differentiable at every $s \in [0, 1]$ with $\psi'(s) = h^j\,\partial_{ji} f(x + \theta_1 h^i e_i + s h^j e_j)$, and hence [[Proof that Differentiability Implies Continuity|continuous on $[0, 1]$]]. Applying [[Proof of Lagrange's Finite-Increment Theorem|Lagrange's Finite-Increment Theorem]] to $\psi$ on $[0, 1]$ produces $\theta_2 \in (0, 1)$ such that $\psi(1) - \psi(0) = \psi'(\theta_2)$. Substituting into step 5 yields:
$$
\begin{gather}
F(h^i, h^j) = \partial_{ji} f(x + \theta_1 h^i e_i + \theta_2 h^j e_j)\,h^i h^j. \tag{6}
\end{gather}
$$

Symmetrically, express step 1 in terms of $\partial_{ij} f$ by defining $\tilde{\phi} : [0, 1] \to \mathbb{R}$ as:
$$
\begin{gather}
\tilde{\phi}(s) := f(x + h^i e_i + s h^j e_j) - f(x + s h^j e_j) \qquad \text{for all } s \in [0, 1]. \tag{7}
\end{gather}
$$
Because $\partial_j f$ exists everywhere on $G$ and $h^j \neq 0$, the exact argument of step 4 establishes that $\tilde{\phi}$ is differentiable on $[0, 1]$ (hence [[Proof that Differentiability Implies Continuity|continuous on $[0, 1]$]]) with $\tilde{\phi}'(s) = h^j \bigl(\partial_j f(x + h^i e_i + s h^j e_j) - \partial_j f(x + s h^j e_j)\bigr)$. Applying [[Proof of Lagrange's Finite-Increment Theorem|Lagrange's Finite-Increment Theorem]] to $\tilde{\phi}$ on $[0, 1]$ produces $\tilde{\theta}_2 \in (0, 1)$ such that:
$$
\begin{gather}
F(h^i, h^j) = \tilde{\phi}(1) - \tilde{\phi}(0) = h^j \bigl(\partial_j f(x + h^i e_i + \tilde{\theta}_2 h^j e_j) - \partial_j f(x + \tilde{\theta}_2 h^j e_j)\bigr). \tag{8}
\end{gather}
$$
Defining $\tilde{\psi}(t) := \partial_j f(x + t h^i e_i + \tilde{\theta}_2 h^j e_j)$ for $t \in [0, 1]$, existence of $\partial_{ij} f = \partial_i(\partial_j f)$ everywhere on $G$ and $h^i \neq 0$ ensure $\tilde{\psi}$ is differentiable on $[0, 1]$ with $\tilde{\psi}'(t) = h^i\,\partial_{ij} f(x + t h^i e_i + \tilde{\theta}_2 h^j e_j)$ and [[Proof that Differentiability Implies Continuity|continuous on $[0, 1]$]]. Applying [[Proof of Lagrange's Finite-Increment Theorem|Lagrange's Finite-Increment Theorem]] to $\tilde{\psi}$ on $[0, 1]$ yields $\tilde{\theta}_1 \in (0, 1)$ such that $\tilde{\psi}(1) - \tilde{\psi}(0) = \tilde{\psi}'(\tilde{\theta}_1)$, which upon substitution into step 8 gives:
$$
\begin{gather}
F(h^i, h^j) = \partial_{ij} f(x + \tilde{\theta}_1 h^i e_i + \tilde{\theta}_2 h^j e_j)\,h^i h^j. \tag{9}
\end{gather}
$$

Equating step 6 and step 9 and dividing by $h^i h^j \neq 0$ produces:
$$
\begin{gather}
\partial_{ji} f(x + \theta_1 h^i e_i + \theta_2 h^j e_j) = \partial_{ij} f(x + \tilde{\theta}_1 h^i e_i + \tilde{\theta}_2 h^j e_j). \tag{10}
\end{gather}
$$
By the [[Proof of the Principle of Archimedes|Principle of Archimedes]], choose $N \in \mathbb{N}$ such that $N > \frac{\sqrt{2}}{r}$. For every $k \in \mathbb{N}$, set $n_k := N + k - 1 \ge N > \frac{\sqrt{2}}{r}$ and specialize $h^i = h^j := \frac{1}{n_k} \neq 0$, which satisfies $\sqrt{(h^i)^2 + (h^j)^2} = \frac{\sqrt{2}}{n_k} < r$. Step 10 yields scalars $\theta_{1, k}, \theta_{2, k}, \tilde{\theta}_{1, k}, \tilde{\theta}_{2, k} \in (0, 1)$ and evaluation points
$$
\begin{gather}
p_k := x + \frac{\theta_{1, k}}{n_k} e_i + \frac{\theta_{2, k}}{n_k} e_j, \qquad q_k := x + \frac{\tilde{\theta}_{1, k}}{n_k} e_i + \frac{\tilde{\theta}_{2, k}}{n_k} e_j \qquad (k \in \mathbb{N}) \tag{11}
\end{gather}
$$
such that $\partial_{ji} f(p_k) = \partial_{ij} f(q_k)$ for all $k \in \mathbb{N}$. Because $i \neq j$ and $\theta_{1, k}, \theta_{2, k}, \tilde{\theta}_{1, k}, \tilde{\theta}_{2, k} \in (0, 1)$, step 2 and step 11 give:
$$
\begin{gather}
0 < d(p_k, x) = \frac{\sqrt{\theta_{1, k}^2 + \theta_{2, k}^2}}{n_k} < \frac{\sqrt{2}}{n_k} < r, \qquad 0 < d(q_k, x) = \frac{\sqrt{\tilde{\theta}_{1, k}^2 + \tilde{\theta}_{2, k}^2}}{n_k} < \frac{\sqrt{2}}{n_k} < r, \tag{12}
\end{gather}
$$
so $p_k, q_k \in B(x; r) \setminus \{x\} \subseteq G \setminus \{x\}$ for all $k \in \mathbb{N}$. Because $\lim_{k \to \infty} \frac{\sqrt{2}}{n_k} = 0$, applying the [[Proof of Passage to Limit and Inequalities|Squeeze Theorem]] to step 12 proves $\lim_{k \to \infty} d(p_k, x) = 0$ and $\lim_{k \to \infty} d(q_k, x) = 0$, i.e., $\lim_{k \to \infty} p_k = x$ and $\lim_{k \to \infty} q_k = x$ in $\mathbb{R}^m$.

Finally, because both $\partial_{ji} f : G \to \mathbb{R}$ and $\partial_{ij} f : G \to \mathbb{R}$ are continuous at $x \in G$, applying the [[Proof of the Sequential Characterization of Limits in R^m|sequential characterization of limits in $\mathbb{R}^m$]] to $\partial_{ji} f(p_k) = \partial_{ij} f(q_k)$ yields:
$$
\begin{gather}
\frac{\partial^2 f}{\partial x^j \partial x^i}(x) = \partial_{ji} f(x) = \lim_{k \to \infty} \partial_{ji} f(p_k) = \lim_{k \to \infty} \partial_{ij} f(q_k) = \partial_{ij} f(x) = \frac{\partial^2 f}{\partial x^i \partial x^j}(x). \tag{13}
\end{gather}
$$
$$\textbf{Q.E.D.}$$
