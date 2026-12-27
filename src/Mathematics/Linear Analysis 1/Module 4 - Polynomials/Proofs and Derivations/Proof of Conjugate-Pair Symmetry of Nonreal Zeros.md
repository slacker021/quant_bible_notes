---
dg-publish: true
---
Let $p \in \mathcal{P}(\mathbb{C})$ be a polynomial whose coefficients $a_0, a_1, \dots, a_m \in \mathbb{R}$ are all real numbers (identifying $\mathbb{R} \subseteq \mathbb{C}$ as established in [[Chapter 5 - Complex Numbers and Elementary Functions|the complex numbers]]), and let $\lambda \in \mathbb{C}$ be a zero of $p$, so $p(\lambda) = 0$. Taking $p(z) := z^2 + 1$ and $\lambda := i$—where $p(i) = 0$ and $p(\overline{i}) = p(-i) = (-i)^2 + 1 = 0$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($p = 0_{\mathcal{P}(\mathbb{C})}$ or $\deg p = 0$)
If $p = 0_{\mathcal{P}(\mathbb{C})}$, then $p(\overline{\lambda}) = 0$ holds identically. Note that $\deg p = 0$ is impossible under the hypothesis $p(\lambda) = 0$ because a nonzero constant polynomial has no zeros.

---
### Conjugate Evaluation via Field Automorphism Laws
Assume $p \neq 0_{\mathcal{P}(\mathbb{C})}$ and write $p(z) = \sum_{k=0}^m a_k z^k$ with $a_0, \dots, a_m \in \mathbb{R}$. Because $\lambda$ is a zero of $p$:
$$
\begin{gather}
a_0 + a_1 \lambda + a_2 \lambda^2 + \cdots + a_m \lambda^m = 0. \tag{1}
\end{gather}
$$
Apply complex conjugation to both sides of step 1. Because $\overline{0} = 0$, and because complex conjugation is [[Proof of Algebraic and Modulus Identities for Complex Conjugation|additive and multiplicative]]—which extends to finite sums and powers by [[Proof that Induction Works|induction]], giving $\overline{\lambda^k} = (\overline{\lambda})^k$ for each $k \ge 1$—step 1 yields:
$$
\begin{gather}
0 = \overline{0} = \overline{\sum_{k=0}^m a_k \lambda^k} = \sum_{k=0}^m \overline{a_k}\, \overline{\lambda^k} = \overline{a_0} + \sum_{k=1}^m \overline{a_k} (\overline{\lambda})^k. \tag{2}
\end{gather}
$$
Because every coefficient $a_k$ belongs to $\mathbb{R}$, [[Proof of Algebraic and Modulus Identities for Complex Conjugation|real numbers equal their own conjugates]], so $\overline{a_k} = a_k$ for every $k \in \{0, 1, \dots, m\}$. Substituting $\overline{a_k} = a_k$ into step 2 yields:
$$
\begin{gather}
a_0 + a_1 \overline{\lambda} + a_2 (\overline{\lambda})^2 + \cdots + a_m (\overline{\lambda})^m = 0, \tag{3}
\end{gather}
$$
which reads $p(\overline{\lambda}) = 0$, proving that $\overline{\lambda}$ is a zero of $p$.
$$\textbf{Q.E.D.}$$