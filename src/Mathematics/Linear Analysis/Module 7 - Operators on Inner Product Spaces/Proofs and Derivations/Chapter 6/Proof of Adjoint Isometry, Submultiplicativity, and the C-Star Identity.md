---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$, $U$, and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with additive identities $0_V \in V$, $0_U \in U$, and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$, $\langle \cdot, \cdot \rangle_U$, and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$, $\|\cdot\|_U$, and $\|\cdot\|_W$. Taking $V = U = W = \mathbb{C}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]], $T(z_1, z_2) := (2i z_1, -3 z_2)$ (normal, with eigenvalues $2i$ and $-3$), and $S(z_1, z_2) := (z_2, z_1)$ (unitary, with $\|S\|_{\mathrm{op}} = 1$)—for which $\|T^*\|_{\mathrm{op}} = \|T\|_{\mathrm{op}} = 3 = \max\{|2i|, |-3|\}$, $\|ST\|_{\mathrm{op}} = 3 \le 1 \cdot 3 = \|S\|_{\mathrm{op}} \|T\|_{\mathrm{op}}$, $\|T^* T\|_{\mathrm{op}} = 9 = \|T\|_{\mathrm{op}}^2$, and $\|T^k\|_{\mathrm{op}} = 3^k = \|T\|_{\mathrm{op}}^k$ for all $k \in \mathbb{Z}_{>0}$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all four results simultaneously.

---
### Part 1: Adjoint Isometry ($\|T^*\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}$)
Let $T \in \mathcal{L}(V, W)$ and let $T^* \in \mathcal{L}(W, V)$ be its [[Chapter 1 - Self-Adjoint and Normal Operators|adjoint]]. For every $w \in W$, applying the [[Proof of Linearity of the Adjoint Map|defining property of the adjoint]], the [[Proof of the Cauchy-Schwarz Inequality|Cauchy–Schwarz inequality]], and the [[Proof of Alternative Characterizations of the Operator Norm|operator norm bound]] (specifically $\|T u\|_W \le \|T\|_{\mathrm{op}} \|u\|_V$ for $u = T^* w \in V$) yields:
$$
\|T^* w\|_V^2 = \langle T^* w, T^* w \rangle_V = \langle T T^* w, w \rangle_W \le \|T T^* w\|_W \|w\|_W \le \|T\|_{\mathrm{op}} \|T^* w\|_V \|w\|_W.
$$
If $\|T^* w\|_V > 0$, dividing both sides by $\|T^* w\|_V$ gives $\|T^* w\|_V \le \|T\|_{\mathrm{op}} \|w\|_W$; if $\|T^* w\|_V = 0$, the inequality $0 \le \|T\|_{\mathrm{op}} \|w\|_W$ holds because $\|T\|_{\mathrm{op}} \ge 0$ and $\|w\|_W \ge 0$. Thus $\|T^* w\|_V \le \|T\|_{\mathrm{op}} \|w\|_W$ for all $w \in W$. By the [[Proof of Alternative Characterizations of the Operator Norm|optimal Lipschitz constant characterization of the operator norm]],
$$
\begin{gather}
\|T^*\|_{\mathrm{op}} \le \|T\|_{\mathrm{op}}. \tag{1}
\end{gather}
$$
Replacing $T$ by $T^* \in \mathcal{L}(W, V)$ in step 1 and using [[Proof of Algebraic Properties of the Adjoint|$(T^*)^* = T$]] gives $\|T\|_{\mathrm{op}} = \|(T^*)^*\|_{\mathrm{op}} \le \|T^*\|_{\mathrm{op}}$. Combining both inequalities establishes $\|T^*\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}$.

---
### Part 2: Submultiplicativity ($\|ST\|_{\mathrm{op}} \le \|S\|_{\mathrm{op}} \|T\|_{\mathrm{op}}$)
Let $T \in \mathcal{L}(V, U)$ and $S \in \mathcal{L}(U, W)$. For every $v \in V$, applying the [[Proof of Alternative Characterizations of the Operator Norm|operator norm bound]] first to $S$ at $Tv \in U$ and then to $T$ at $v \in V$ (noting $\|S\|_{\mathrm{op}} \ge 0$) gives:
$$
\|(ST)v\|_W = \|S(Tv)\|_W \le \|S\|_{\mathrm{op}} \|Tv\|_U \le \|S\|_{\mathrm{op}} \|T\|_{\mathrm{op}} \|v\|_V.
$$
By the [[Proof of Alternative Characterizations of the Operator Norm|optimal Lipschitz constant characterization of the operator norm]] applied to $ST \in \mathcal{L}(V, W)$ (and noting that in the boundary case $\dim V = 0$, $\|ST\|_{\mathrm{op}} = 0 \le \|S\|_{\mathrm{op}} \|T\|_{\mathrm{op}}$), it follows that:
$$
\begin{gather}
\|ST\|_{\mathrm{op}} \le \|S\|_{\mathrm{op}} \|T\|_{\mathrm{op}}. \tag{2}
\end{gather}
$$

---
### Part 3: The $C^*$-Identity ($\|T^* T\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^2$)
Let $T \in \mathcal{L}(V, W)$. Applying step 2 to $S = T^* \in \mathcal{L}(W, V)$ and using Part 1 yields:
$$
\|T^* T\|_{\mathrm{op}} \le \|T^*\|_{\mathrm{op}} \|T\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^2.
$$
For the reverse inequality, let $v \in V$ satisfy $\|v\|_V \le 1$. By the defining property of the adjoint, the [[Proof of the Cauchy-Schwarz Inequality|Cauchy–Schwarz inequality]], and the [[Proof of Alternative Characterizations of the Operator Norm|operator norm bound]]:
$$
\|Tv\|_W^2 = \langle Tv, Tv \rangle_W = \langle T^* T v, v \rangle_V \le \|T^* T v\|_V \|v\|_V \le \|T^* T\|_{\mathrm{op}} \|v\|_V^2 \le \|T^* T\|_{\mathrm{op}}.
$$
Choosing $v \in V$ with $\|v\|_V \le 1$ such that $\|Tv\|_W = \|T\|_{\mathrm{op}}$ (by definition of $\|T\|_{\mathrm{op}}$) gives $\|T\|_{\mathrm{op}}^2 \le \|T^* T\|_{\mathrm{op}}$. Therefore:
$$
\begin{gather}
\|T^* T\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^2. \tag{3}
\end{gather}
$$

---
### Part 4: Normal Spectral Radius Equality and Power Identity
First, suppose $\dim V \ge 1$ and $T \in \mathcal{L}(V)$ is either self-adjoint (over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$) or normal with $\mathbb{F} = \mathbb{C}$. By [[Proof of Singular Values of Adjoints, Inverses, and Normal Operators|the singular value characterization of normal operators]] (Part 3), the singular values of $T$ are $\{|\lambda_1|, \dots, |\lambda_n|\}$ arranged in decreasing order, where $n := \dim V \ge 1$ and $\lambda_1, \dots, \lambda_n$ are the eigenvalues of $T$ repeated according to geometric multiplicity $\dim E(\lambda, T)$ (guaranteed to exist by the [[Proof of The Real Spectral Theorem|Real]] or [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]]). By [[Proof of Alternative Characterizations of the Operator Norm|the singular value characterization of the operator norm]], $\|T\|_{\mathrm{op}}$ equals the largest singular value of $T$, so:
$$
\|T\|_{\mathrm{op}} = \max\{|\lambda| : \lambda \text{ is an eigenvalue of } T\}.
$$

Second, suppose $T \in \mathcal{L}(V)$ is normal over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ (with $\dim V \ge 0$), so $T^* T = T T^*$. Using [[Proof of Algebraic Properties of the Adjoint|$(AB)^* = B^* A^*$]] and normality of $T$:
$$
(T^2)^* T^2 = (T^*)^2 T^2 = T^* (T^* T) T = T^* (T T^*) T = (T^* T)(T^* T) = (T^* T)^2.
$$
Because $T^* T$ is [[Proof of Algebraic Properties of the Adjoint|self-adjoint]], step 3 applied to $A = T^* T$ gives $\|(T^* T)^2\|_{\mathrm{op}} = \|(T^* T)^* (T^* T)\|_{\mathrm{op}} = \|T^* T\|_{\mathrm{op}}^2$. Applying step 3 to $T^2$ and to $T$ therefore yields:
$$
\|T^2\|_{\mathrm{op}}^2 = \|(T^2)^* T^2\|_{\mathrm{op}} = \|(T^* T)^2\|_{\mathrm{op}} = \|T^* T\|_{\mathrm{op}}^2 = \left(\|T\|_{\mathrm{op}}^2\right)^2 = \|T\|_{\mathrm{op}}^4.
$$
Taking nonnegative square roots gives $\|T^2\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^2$. Because $T^{2^m}$ is normal whenever $T$ is normal (by induction using $(T^{2^m})^* T^{2^m} = (T^*)^{2^m} T^{2^m} = T^{2^m} (T^*)^{2^m} = T^{2^m} (T^{2^m})^*$), induction on $m \in \mathbb{Z}_{\ge 0}$ gives $\|T^{2^m}\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^{2^m}$ for all $m \ge 0$.

Now let $k \in \mathbb{Z}_{>0}$ be arbitrary. If $\|T\|_{\mathrm{op}} = 0$, then $T = 0_{\mathcal{L}(V)}$ by [[Proof of Norm Axioms and Metric Structure of the Operator Norm|positive definiteness of the operator norm]], so $T^k = 0_{\mathcal{L}(V)}$ and $\|T^k\|_{\mathrm{op}} = 0 = \|T\|_{\mathrm{op}}^k$. Assume $\|T\|_{\mathrm{op}} > 0$, and choose $m \in \mathbb{Z}_{>0}$ such that $2^m > k$. Repeated application of step 2 gives $\|T^j\|_{\mathrm{op}} \le \|T\|_{\mathrm{op}}^j$ for every $j \in \mathbb{Z}_{>0}$, and in particular $\|T^k\|_{\mathrm{op}} \le \|T\|_{\mathrm{op}}^k$. Conversely, applying step 2 to $T^{2^m} = T^k T^{2^m - k}$ gives:
$$
\|T\|_{\mathrm{op}}^{2^m} = \|T^{2^m}\|_{\mathrm{op}} \le \|T^k\|_{\mathrm{op}} \|T^{2^m - k}\|_{\mathrm{op}} \le \|T^k\|_{\mathrm{op}} \|T\|_{\mathrm{op}}^{2^m - k}.
$$
Dividing both sides by $\|T\|_{\mathrm{op}}^{2^m - k} > 0$ yields $\|T\|_{\mathrm{op}}^k \le \|T^k\|_{\mathrm{op}}$. Hence $\|T^k\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^k$ for every positive integer $k$.
$$\textbf{Q.E.D.}$$