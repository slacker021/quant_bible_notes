---
dg-publish: true
---
Let $b, c \in \mathbb{R}$ be arbitrary real scalars, and consider the monic real quadratic polynomial $p \in \mathcal{P}_2(\mathbb{R})$ defined by $p(x) := x^2 + bx + c$ for all $x \in \mathbb{R}$. Taking $b = -5$ and $c = 6$—where $b^2 = 25 \ge 24 = 4c$ and $x^2 - 5x + 6 = (x - 2)(x - 3)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Completing the Square Identity
For every $x \in \mathbb{R}$, expanding and regrouping yields the algebraic identity:
$$
\begin{gather}
x^2 + bx + c = x^2 + 2\left(\frac{b}{2}\right)x + \frac{b^2}{4} + \left(c - \frac{b^2}{4}\right) = \left(x + \frac{b}{2}\right)^2 + \left(c - \frac{b^2}{4}\right). \tag{1}
\end{gather}
$$

---
### Forward Direction (Real Factorization Implies $b^2 \ge 4c$)
Prove the contrapositive: suppose $b^2 < 4c$. Then $c - \frac{b^2}{4} > 0$ in $\mathbb{R}$. Because [[Proof of Consequences of Order with Addition and Multiplication|every real square is non-negative]] in [[Chapter 1 - Basic Properties of Real Numbers|the real numbers]], $\left(x + \frac{b}{2}\right)^2 \ge 0$ for every $x \in \mathbb{R}$, so step 1 implies:
$$
\begin{gather}
x^2 + bx + c \ge c - \frac{b^2}{4} > 0 \qquad \forall x \in \mathbb{R}. \tag{2}
\end{gather}
$$
Step 2 shows that $x^2 + bx + c$ has no zeros in $\mathbb{R}$. Yet if there existed $\lambda_1, \lambda_2 \in \mathbb{R}$ with $x^2 + bx + c = (x - \lambda_1)(x - \lambda_2)$ for all $x \in \mathbb{R}$, evaluating at $x = \lambda_1$ would force $\lambda_1^2 + b\lambda_1 + c = 0$, contradicting step 2. Thus no such real factorization exists when $b^2 < 4c$.

---
### Reverse Direction ($b^2 \ge 4c$ Implies Real Factorization)
Suppose $b^2 \ge 4c$, so $\frac{b^2}{4} - c \ge 0$ in $\mathbb{R}$. If $b^2 = 4c$, set $d := 0$, which satisfies $d^2 = 0 = \frac{b^2}{4} - c$ directly. If $b^2 > 4c$, then $\frac{b^2}{4} - c > 0$, so by [[Proof of the Rules of Rational Expressions|existence of unique positive square roots]] (with $n = 2$), define $d := \sqrt{\frac{b^2}{4} - c} > 0$, satisfying $d^2 = \frac{b^2}{4} - c$. In either case, $d \ge 0$ and $d^2 = \frac{b^2}{4} - c$. Substituting $c - \frac{b^2}{4} = -d^2$ into step 1 and factoring the difference of squares yields for every $x \in \mathbb{R}$:
$$
\begin{gather}
x^2 + bx + c = \left(x + \frac{b}{2}\right)^2 - d^2 = \left(x + \frac{b}{2} + d\right)\left(x + \frac{b}{2} - d\right) = (x - \lambda_1)(x - \lambda_2), \tag{3}
\end{gather}
$$
where $\lambda_1 := -\frac{b}{2} - d \in \mathbb{R}$ and $\lambda_2 := -\frac{b}{2} + d \in \mathbb{R}$. Step 3 exhibits the required real linear factorization.
$$\textbf{Q.E.D.}$$