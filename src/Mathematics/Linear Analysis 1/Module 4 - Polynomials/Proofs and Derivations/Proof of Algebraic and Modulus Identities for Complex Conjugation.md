---
dg-publish: true
---
Let $\mathbb{C}$ denote the [[Chapter 5 - Complex Numbers and Elementary Functions|field of complex numbers]], which [[Proof of Algebraic and Metric Completeness of C|satisfies the field axioms and is metrically complete]]. For arbitrary $w = u + iv$ and $z = a + bi$ in $\mathbb{C}$ with $u, v, a, b \in \mathbb{R}$, recall the definitions $\operatorname{Re}(z) := a$, $\operatorname{Im}(z) := b$, $\overline{z} := a - bi$, and $|z| := \sqrt{a^2 + b^2} \ge 0$, where $\mathbb{R}$ is identified with the subfield $\{x + 0i : x \in \mathbb{R}\} \subseteq \mathbb{C}$. Taking $w := 1 + i$ and $z := 3 - 4i$ (so $\overline{z} = 3 + 4i$, $|w| = \sqrt{2}$, $|z| = 5$, and $|w + z| = |4 - 3i| = 5 \le \sqrt{2} + 5$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Conjugate Sum, Difference, Modulus Square, and Field Automorphism Laws (Items 1–5)
1. **Sum with Conjugate ($z + \overline{z} = 2\operatorname{Re}(z)$):** Expanding $z = a + bi$ and $\overline{z} = a - bi$ gives:
$$
\begin{gather}
z + \overline{z} = (a + bi) + (a - bi) = 2a + 0i = 2\operatorname{Re}(z). \tag{1}
\end{gather}
$$
2. **Difference with Conjugate ($z - \overline{z} = 2i\operatorname{Im}(z)$):** Similarly, subtracting $\overline{z}$ from $z$ gives:
$$
\begin{gather}
z - \overline{z} = (a + bi) - (a - bi) = 0 + 2bi = 2i\operatorname{Im}(z). \tag{2}
\end{gather}
$$
3. **Modulus-Square Identity ($z\overline{z} = |z|^2$):** Expanding the complex product with $i^2 = -1$ yields:
$$
\begin{gather}
z\overline{z} = (a + bi)(a - bi) = a^2 - abi + abi - b^2 i^2 = a^2 + b^2 = |z|^2. \tag{3}
\end{gather}
$$
4. **Additivity and Multiplicativity ($\overline{w + z} = \overline{w} + \overline{z}$ and $\overline{wz} = \overline{w}\,\overline{z}$):** Writing $w = u + iv$ and $z = a + bi$ ($u, v, a, b \in \mathbb{R}$) gives $w + z = (u + a) + i(v + b)$ and $wz = (ua - vb) + i(ub + va)$. Conjugating both expressions yields:
$$
\begin{align}
\overline{w + z} &= (u + a) - i(v + b) = (u - iv) + (a - bi) = \overline{w} + \overline{z}, \tag{4} \\[2mm]
\overline{wz} &= (ua - vb) - i(ub + va) = (u - iv)(a - bi) = \overline{w}\,\overline{z}. \tag{5}
\end{align}
$$
5. **Involution and Real-Axis Fixed Points ($\overline{\overline{z}} = z$, and $\overline{z} = z \iff z \in \mathbb{R}$):** Applying conjugation twice gives $\overline{\overline{z}} = \overline{a - bi} = a - (-b)i = a + bi = z$. Moreover, by step 2, $\overline{z} = z$ holds if and only if $2i\operatorname{Im}(z) = 0$, which (because $2i \neq 0$) holds if and only if $b = \operatorname{Im}(z) = 0$, meaning $z = a + 0i \in \mathbb{R}$.

---
### Modulus Bounds, Multiplicativity, and Triangle Inequalities (Items 6–9)
6. **Component Bounds ($|\operatorname{Re}(z)| \le |z|$ and $|\operatorname{Im}(z)| \le |z|$):** Because $b^2 \ge 0$ and $a^2 \ge 0$ in $\mathbb{R}$, monotonicity of the non-negative square root yields:
$$
\begin{gather}
|\operatorname{Re}(z)| = |a| = \sqrt{a^2} \le \sqrt{a^2 + b^2} = |z|, \qquad |\operatorname{Im}(z)| = |b| = \sqrt{b^2} \le \sqrt{a^2 + b^2} = |z|. \tag{6}
\end{gather}
$$
7. **Conjugate Modulus Invariance ($|\overline{z}| = |z|$):** Because $(-b)^2 = b^2$, the modulus of $\overline{z} = a - bi$ satisfies:
$$
\begin{gather}
|\overline{z}| = \sqrt{a^2 + (-b)^2} = \sqrt{a^2 + b^2} = |z|. \tag{7}
\end{gather}
$$
8. **Multiplicativity of Modulus ($|wz| = |w||z|$):** Applying step 3 and step 5 gives:
$$
\begin{gather}
|wz|^2 = (wz)\overline{wz} = (wz)(\overline{w}\,\overline{z}) = (w\overline{w})(z\overline{z}) = |w|^2 |z|^2 = \big(|w||z|\big)^2. \tag{8}
\end{gather}
$$
   Because both $|wz| \ge 0$ and $|w||z| \ge 0$ are non-negative real numbers, taking the non-negative square root of step 8 yields $|wz| = |w||z|$.
9. **Triangle and Reverse Triangle Inequalities:** Applying step 3, step 4, step 1, step 6, and step 8 gives:
$$
\begin{align}
|w + z|^2 &= (w + z)\overline{(w + z)} = (w + z)(\overline{w} + \overline{z}) = w\overline{w} + z\overline{z} + w\overline{z} + z\overline{w} \nonumber \\[2mm]
          &= |w|^2 + |z|^2 + w\overline{z} + \overline{w\overline{z}} = |w|^2 + |z|^2 + 2\operatorname{Re}(w\overline{z}) \nonumber \\[2mm]
          &\le |w|^2 + |z|^2 + 2|w\overline{z}| = |w|^2 + |z|^2 + 2|w||\overline{z}| = |w|^2 + |z|^2 + 2|w||z| = \big(|w| + |z|\big)^2, \tag{9}
\end{align}
$$
   using $z\overline{w} = \overline{w\overline{z}}$ (by step 5 and involution from item 5), $\operatorname{Re}(w\overline{z}) \le |\operatorname{Re}(w\overline{z})| \le |w\overline{z}|$ (by step 6), and $|\overline{z}| = |z|$ from step 7. Taking the non-negative square root of step 9 produces $|w + z| \le |w| + |z|$. For the reverse triangle inequality, applying $|\alpha + \beta| \le |\alpha| + |\beta|$ with $\alpha = w - z$ and $\beta = z$ yields $|w| \le |w - z| + |z|$, so $|w| - |z| \le |w - z|$; interchanging $w$ and $z$ and using $|-\alpha| = |-1||\alpha| = |\alpha|$ (since $|-1| = 1$) from step 8 yields $|z| - |w| \le |z - w| = |w - z|$, whence $\big||w| - |z|\big| \le |w - z|$, consistent with the [[Proof of Cauchy-Schwarz and Triangle Inequalities in C|triangle inequality]] in $\mathbb{C}$.
$$\textbf{Q.E.D.}$$