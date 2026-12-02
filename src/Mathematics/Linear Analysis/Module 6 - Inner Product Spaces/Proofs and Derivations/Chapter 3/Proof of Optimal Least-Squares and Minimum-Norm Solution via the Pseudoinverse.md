---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), let $W$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with additive identity $0_W \in W$, let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]) with pseudoinverse $T^\dagger \in \mathcal{L}(W, V)$ ([[Proof of Algebraic Properties of the Pseudoinverse]]), and let $b \in W$ be arbitrary. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^2$ with the Euclidean inner product ([[Proof of Algebraic Properties of Fn]], [[Chapter 1 - Inner Products and Norms]]), $T(x_1, x_2) := (x_1, 0_{\mathbb{F}})$ (where $\operatorname{null} T = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$ and $T^\dagger(y_1, y_2) = (y_1, 0_{\mathbb{F}})$), and $b := (3, 4)$—for which $T^\dagger b = (3, 0_{\mathbb{F}})$, $\|T(T^\dagger b) - b\| = 4 \le \|(x_1 - 3, -4)\| = \|Tx - b\|$ with equality if and only if $x \in (3, 0_{\mathbb{F}}) + \operatorname{null} T$, and $\|T^\dagger b\| = 3 \le \|(3, x_2)\|$ with equality if and only if $x_2 = 0_{\mathbb{F}}$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying both parts simultaneously.

---
### Boundary Cases ($\dim V = 0$ or $T = 0_{\mathcal{L}(V, W)}$)
If $\dim V = 0$ ($V = \{0_V\}$) or $T = 0_{\mathcal{L}(V, W)}$, then $\operatorname{null} T = V$, $\operatorname{range} T = \{0_W\}$, and $T^\dagger = 0_{\mathcal{L}(W, V)}$ ([[Proof of Algebraic Properties of the Pseudoinverse]]), so $T^\dagger b = 0_V$ and $T^\dagger b + \operatorname{null} T = V$. For every $x \in V$, $T(T^\dagger b) - b = -b = Tx - b$, so equality holds in Part (a) for all $x \in V = T^\dagger b + \operatorname{null} T$. Moreover, for every $x \in T^\dagger b + \operatorname{null} T = V$, $\|T^\dagger b\| = \|0_V\| = 0 \le \|x\|$ holds with equality if and only if $x = 0_V = T^\dagger b$ by definiteness of the induced norm ([[Proof of Elementary Properties of the Induced Norm]]).

Assume henceforth that $\dim V \ge 1$ and $T \neq 0_{\mathcal{L}(V, W)}$.

---
### Part (a): Least-Squares Minimization via $x = T^\dagger b$
Let $x \in V$ be arbitrary. Decompose $Tx - b$ in $W$ as
$$
Tx - b = \bigl(Tx - T(T^\dagger b)\bigr) + \bigl(T(T^\dagger b) - b\bigr). \tag{1}
$$
By linearity of $T$ ([[Chapter 1 - Vector Space of Linear Maps]]), the first term in equation 1 equals $T(x - T^\dagger b) \in \operatorname{range} T$. By Part (b) of [[Proof of Algebraic Properties of the Pseudoinverse]], $T T^\dagger = P_{\operatorname{range} T}$, so the second term equals
$$
T(T^\dagger b) - b = P_{\operatorname{range} T} b - b = -(b - P_{\operatorname{range} T} b). \tag{2}
$$
Because $\operatorname{range} T$ is finite-dimensional ([[Proof of the Fundamental Theorem of Linear Maps]]), [[Proof of Algebraic and Metric Properties of Orthogonal Projections]] guarantees $b - P_{\operatorname{range} T} b \in (\operatorname{range} T)^\perp$; since $(\operatorname{range} T)^\perp$ is a subspace of $W$ ([[Proof of Elementary Properties of Orthogonal Complements]]), closure under negation ([[Proof of the Subspace Criterion]]) gives $T(T^\dagger b) - b \in (\operatorname{range} T)^\perp$.

Consequently, $Tx - T(T^\dagger b)$ and $T(T^\dagger b) - b$ are orthogonal. Applying [[Proof of the Pythagorean Theorem in Inner Product Spaces]] to equation 1 yields
$$
\|Tx - b\|^2 = \|Tx - T(T^\dagger b)\|^2 + \|T(T^\dagger b) - b\|^2. \tag{3}
$$
Because $\|Tx - T(T^\dagger b)\|^2 \ge 0$ ([[Proof of Elementary Properties of the Induced Norm]]), equation 3 implies $\|T(T^\dagger b) - b\|^2 \le \|Tx - b\|^2$, and taking nonnegative square roots gives
$$
\|T(T^\dagger b) - b\| \le \|Tx - b\|. \tag{4}
$$
(Equivalently, since $T(T^\dagger b) = P_{\operatorname{range} T} b$ and $Tx \in \operatorname{range} T$, [[Proof of Best Approximation in a Finite-Dimensional Subspace]] applied to $U := \operatorname{range} T$ yields the same inequality and equality condition $\|b - P_{\operatorname{range} T} b\| \le \|b - Tx\|$.)

Equality holds in inequality 4 if and only if $\|T(T^\dagger b) - b\|^2 = \|Tx - b\|^2$, which by equation 3 holds if and only if $\|Tx - T(T^\dagger b)\|^2 = 0$. By definiteness of the norm ([[Proof of Elementary Properties of the Induced Norm]]), this holds if and only if $T(x - T^\dagger b) = Tx - T(T^\dagger b) = 0_W$, meaning $x - T^\dagger b \in \operatorname{null} T$. By definition of translates ([[Proof of Structural Properties of Translates and Linear Solution Sets]]), $x - T^\dagger b \in \operatorname{null} T$ is equivalent to $x \in T^\dagger b + \operatorname{null} T$.

---
### Part (b): Minimum-Norm Property of $T^\dagger b$
Suppose $x \in T^\dagger b + \operatorname{null} T$. By definition of translates ([[Proof of Structural Properties of Translates and Linear Solution Sets]]), there exists $z \in \operatorname{null} T$ such that $x = T^\dagger b + z$, so $x - T^\dagger b = z \in \operatorname{null} T$. Meanwhile, Part (e) of [[Proof of Algebraic Properties of the Pseudoinverse]] gives $\operatorname{range} T^\dagger = (\operatorname{null} T)^\perp$, so $T^\dagger b \in (\operatorname{null} T)^\perp$.

Because $T^\dagger b \in (\operatorname{null} T)^\perp$ and $x - T^\dagger b \in \operatorname{null} T$, these two vectors are orthogonal. Applying [[Proof of the Pythagorean Theorem in Inner Product Spaces]] to the decomposition
$$
x = T^\dagger b + (x - T^\dagger b) \tag{5}
$$
yields
$$
\|x\|^2 = \|T^\dagger b\|^2 + \|x - T^\dagger b\|^2. \tag{6}
$$
By nonnegativity of the norm ([[Proof of Elementary Properties of the Induced Norm]]), $\|x - T^\dagger b\|^2 \ge 0$, so equation 6 implies $\|T^\dagger b\|^2 \le \|x\|^2$, and taking nonnegative square roots establishes
$$
\|T^\dagger b\| \le \|x\|. \tag{7}
$$
Equality holds in inequality 7 if and only if $\|T^\dagger b\|^2 = \|x\|^2$, which by equation 6 holds if and only if $\|x - T^\dagger b\|^2 = 0$. By definiteness of the induced norm ([[Proof of Elementary Properties of the Induced Norm]]), this holds if and only if $x - T^\dagger b = 0_V$, which is equivalent to $x = T^\dagger b$ ([[Proof of Uniqueness of Additive Identity and Inverses]]).
$$\textbf{Q.E.D.}$$