---
dg-publish: true
---
Let $p \in \mathcal{P}(\mathbb{C})$ be a nonconstant [[Chapter 1 - Span and Linear Independence|polynomial]] over $\mathbb{C}$, so its [[Proof of Structure and Dimensionality of Polynomial Spaces|degree]] $m := \deg p \in \mathbb{N}$ is a positive integer ($m \ge 1$). Taking $m = 2$ and $p(z) := 3z^2 + 3 = 3(z - i)(z + i)$ (where $c = 3 \in \mathbb{C} \setminus \{0\}$ and $(\lambda_1, \lambda_2) = (i, -i)$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

Both existence and uniqueness are proved by [[Proof that Induction Works|mathematical induction]] on the degree $m \ge 1$.

---
### Existence of the Linear Factorization
- **Base Case ($m = 1$):** If $\deg p = 1$, [[Proof of Structure and Dimensionality of Polynomial Spaces|uniqueness of polynomial coefficients]] yields unique coefficients $a_0 \in \mathbb{C}$ and $c := a_1 \in \mathbb{C} \setminus \{0\}$ such that $p(z) = a_0 + c z$ for all $z \in \mathbb{C}$. Defining $\lambda_1 := -a_0 / c \in \mathbb{C}$ gives:
$$
\begin{gather}
p(z) = c\left(z + \frac{a_0}{c}\right) = c(z - \lambda_1) \qquad \forall z \in \mathbb{C}. \tag{1}
\end{gather}
- **Inductive Step ($m \ge 2$):** Assume every polynomial in $\mathcal{P}(\mathbb{C})$ of degree $m - 1$ admits a factorization of the asserted form, and let $p \in \mathcal{P}(\mathbb{C})$ have degree $m$. By the [[Proof of the Fundamental Theorem of Algebra (Minimum Modulus Principle)|Fundamental Theorem of Complex Algebra]] over [[Chapter 5 - Complex Numbers and Elementary Functions|the complex numbers]], $p$ possesses at least one zero $\lambda_1 \in \mathbb{C}$. By the [[Proof of the Factor Theorem|Factor Theorem]], there exists a polynomial $q \in \mathcal{P}(\mathbb{C})$ of degree $m - 1 \ge 1$ satisfying:
$$
\begin{gather}
p(z) = (z - \lambda_1)q(z) \qquad \forall z \in \mathbb{C}. \tag{2}
\end{gather}
  Applying the induction hypothesis to $q$ produces $c \in \mathbb{C} \setminus \{0\}$ and $\lambda_2, \dots, \lambda_m \in \mathbb{C}$ such that $q(z) = c(z - \lambda_2)\cdots(z - \lambda_m)$ for all $z \in \mathbb{C}$. Substituting this factorization into step 2 yields $p(z) = c(z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m)$ for all $z \in \mathbb{C}$.

By [[Proof that Induction Works|mathematical induction]], the stated factorization exists for every $m \ge 1$.

---
### Uniqueness of $c$ and the Multiset of Roots
Suppose $p$ admits two factorizations over $\mathbb{C}$:
$$
\begin{gather}
p(z) = c(z - \lambda_1)\cdots(z - \lambda_m) = d(z - \tau_1)\cdots(z - \tau_m) \qquad \forall z \in \mathbb{C}, \tag{3}
\end{gather}
$$
with $c, d \in \mathbb{C} \setminus \{0\}$ and $\lambda_1, \dots, \lambda_m, \tau_1, \dots, \tau_m \in \mathbb{C}$. Expanding both products in step 3 shows that the coefficient of $z^m$ on the left is $c$ and on the right is $d$. By [[Proof of Structure and Dimensionality of Polynomial Spaces|coefficient uniqueness]], $c = d$. Because $c \neq 0$, multiplying step 3 by $c^{-1}$ reduces uniqueness to proving that whenever:
$$
\begin{gather}
(z - \lambda_1)\cdots(z - \lambda_m) = (z - \tau_1)\cdots(z - \tau_m) \qquad \forall z \in \mathbb{C}, \tag{4}
\end{gather}
$$
the tuple $(\tau_1, \dots, \tau_m)$ is a permutation of $(\lambda_1, \dots, \lambda_m)$. This is proved by induction on $m \ge 1$:
- **Base Case ($m = 1$):** Step 4 reads $z - \lambda_1 = z - \tau_1$ for all $z \in \mathbb{C}$. Evaluating at $z = \lambda_1$ forces $\lambda_1 - \tau_1 = 0$, so $\tau_1 = \lambda_1$.
- **Inductive Step ($m \ge 2$):** Assume uniqueness up to permutation holds for degree $m - 1$, and suppose step 4 holds for degree $m$. Evaluating step 4 at $z = \lambda_1$ yields:
$$
\begin{gather}
0 = (\lambda_1 - \tau_1)(\lambda_1 - \tau_2)\cdots(\lambda_1 - \tau_m). \tag{5}
\end{gather}
  Because $\mathbb{C}$ is a field (no zero divisors), step 5 forces $\lambda_1 - \tau_k = 0$ for at least one index $k \in \{1, \dots, m\}$, so $\tau_k = \lambda_1$. Reordering the right-hand factors by swapping $\tau_1$ and $\tau_k$ (without loss of generality, setting $\tau_1 = \lambda_1$), step 4 gives:
$$
\begin{gather}
(z - \lambda_1)\big((z - \lambda_2)\cdots(z - \lambda_m) - (z - \tau_2)\cdots(z - \tau_m)\big) = 0 \qquad \forall z \in \mathbb{C}. \tag{6}
\end{gather}
  Because $z - \lambda_1 \neq 0_{\mathcal{P}(\mathbb{C})}$, the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|integral-domain property of $\mathcal{P}(\mathbb{C})$]] applied to step 6 forces:
$$
\begin{gather}
(z - \lambda_2)\cdots(z - \lambda_m) = (z - \tau_2)\cdots(z - \tau_m) \qquad \forall z \in \mathbb{C}. \tag{7}
\end{gather}
  Applying the induction hypothesis to step 7 proves that $(\tau_2, \dots, \tau_m)$ is a permutation of $(\lambda_2, \dots, \lambda_m)$. Together with $\tau_1 = \lambda_1$, $(\tau_1, \dots, \tau_m)$ is a permutation of $(\lambda_1, \dots, \lambda_m)$, completing the induction.
$$\textbf{Q.E.D.}$$