---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ be a [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$. Let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]], and define $g : \mathbb{F} \to \mathbb{F}$ by
$$
g(x) := \det(I_V + xT) \quad \text{for all } x \in \mathbb{F}.
$$

Taking $V = \mathbb{F}^2$ ($n = 2$) and $T \in \mathcal{L}(\mathbb{F}^2)$ defined by $T(z_1, z_2) := (2z_1, 3z_2)$ supplies an explicit **Non-Vacuity Witness**: here $g(x) = \det(I_{\mathbb{F}^2} + xT) = (1 + 2x)(1 + 3x) = 1 + 5x + 6x^2$, which is differentiable at $0$ with $g'(0) = 5 = 2 + 3 = \operatorname{tr}(T)$.

---
### Characteristic Polynomial Expansion
Let $\chi_T(z) := \det(z I_V - T)$ denote the [[Chapter 3 - Determinants|characteristic polynomial]] of $T$. By the [[Chapter 3 - Determinants|characteristic polynomial, trace, and determinant formula]], $\chi_T$ is a monic polynomial of degree $n$ whose $z^{n-1}$ coefficient is $-\operatorname{tr} T$; hence there exist scalars $c_0, \dots, c_{n-2} \in \mathbb{F}$ (with the sum over $0 \le k \le n - 2$ empty and equal to $0$ when $n = 1$) such that
$$
\chi_T(z) = z^n - (\operatorname{tr} T) z^{n-1} + \sum_{k=0}^{n-2} c_k z^k \quad \text{for all } z \in \mathbb{F}. \tag{1}
$$

---
### Polynomial Representation of $g(x)$ and Differentiation at $0$
At $x = 0$, the [[Chapter 3 - Determinants|determinant of the identity]] gives $g(0) = \det(I_V) = 1$. For any $x \in \mathbb{F} \setminus \{0\}$, the operator $I_V + xT$ factors as
$$
I_V + xT = (-x)\bigl((-x^{-1}) I_V - T\bigr).
$$
By the [[Chapter 3 - Determinants|homogeneity of the determinant]] ($\det(\lambda S) = \lambda^n \det S$ for all $\lambda \in \mathbb{F}$ and $S \in \mathcal{L}(V)$), substituting step 1 with $z = -x^{-1}$ yields
$$
\begin{aligned}
g(x) &= \det\!\left((-x)\bigl((-x^{-1}) I_V - T\bigr)\right) \\
&= (-x)^n \chi_T(-x^{-1}) \\
&= (-1)^n x^n \left( (-1)^n x^{-n} - (\operatorname{tr} T)(-1)^{n-1} x^{-(n-1)} + \sum_{k=0}^{n-2} c_k (-1)^k x^{-k} \right) \\
&= 1 + (\operatorname{tr} T) x + \sum_{k=0}^{n-2} (-1)^{n+k} c_k x^{n-k}
\end{aligned} \tag{2}
$$
for every $x \in \mathbb{F} \setminus \{0\}$.

Subtracting $g(0) = 1$ from step 2 and dividing by $x \in \mathbb{F} \setminus \{0\}$ gives the difference quotient
$$
\frac{g(x) - g(0)}{x} = \operatorname{tr} T + \sum_{k=0}^{n-2} (-1)^{n+k} c_k x^{n-k-1}. \tag{3}
$$
For each index $k \in \{0, \dots, n - 2\}$ (when $n \ge 2$), the exponent satisfies $n - k - 1 \ge 1$, so $(-1)^{n+k} c_k x^{n-k-1} \to 0$ as $x \to 0$ in $\mathbb{F}$. When $n = 1$, the sum in step 3 is empty and the difference quotient is identically $\operatorname{tr} T$ for all $x \in \mathbb{F} \setminus \{0\}$. Taking the limit as $x \to 0$ in step 3 therefore establishes that $g$ is differentiable at $0$ and
$$
g'(0) = \lim_{x \to 0} \frac{g(x) - g(0)}{x} = \operatorname{tr} T.
$$

Moreover, for every $x \in \mathbb{F} \setminus \{0\}$, step 2 yields
$$
g(x) - 1 - x \operatorname{tr} T = x^2 \sum_{k=0}^{n-2} (-1)^{n+k} c_k x^{n-k-2},
$$
where the sum is empty (and equal to $0$) when $n = 1$, and every exponent satisfies $n - k - 2 \ge 0$ when $n \ge 2$. For $0 < |x| \le 1$, the triangle inequality and $|x|^{n-k-2} \le 1$ give
$$
|g(x) - 1 - x \operatorname{tr} T| \le \left(\sum_{k=0}^{n-2} |c_k|\right) |x|^2,
$$
which also holds at $x = 0$ since $g(0) = 1$. Hence $\det(I_V + xT) = 1 + x \operatorname{tr} T + O(x^2)$ as $x \to 0$.

$$
\textbf{Q.E.D.}
$$
