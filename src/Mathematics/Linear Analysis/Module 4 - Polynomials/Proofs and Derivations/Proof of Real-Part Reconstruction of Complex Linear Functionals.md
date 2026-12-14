---
dg-publish: true
---
Let $V$ be a vector space over the complex field $\mathbb{C}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V$, let $\varphi \in V' = \mathcal{L}(V, \mathbb{C})$ be a [[Chapter 6 - Duality|complex linear functional]] on $V$ (i.e., a [[Chapter 1 - Vector Space of Linear Maps|linear map]] into $\mathbb{C}$), and define $\sigma : V \to \mathbb{R}$ by $\sigma(v) := \operatorname{Re}\big(\varphi(v)\big)$ for every $v \in V$ using the [[Chapter 5 - Complex Numbers and Elementary Functions|real part]]. Viewing $V$ as a real vector space by restricting scalar multiplication to the [[Chapter 1 - Scalar Fields and Coordinate Spaces|real scalar field]] $\mathbb{R} \subseteq \mathbb{C}$, taking $V = \mathbb{C}$ with $\varphi(z) := (2 - 3i)z$ yields $\sigma(x + iy) = 2x + 3y$, which is $\mathbb{R}$-linear and satisfies $\sigma(z) - i\sigma(iz) = (2x + 3y) - i(3x - 2y) = (2 - 3i)(x + iy) = \varphi(z)$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($V = \{0_V\}$ or $\varphi = 0_{V'}$)
If $V = \{0_V\}$ or $\varphi = 0_{V'}$, then [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $\varphi(v) = 0_{\mathbb{C}}$ for every $v \in V$, whence $\sigma(v) = \operatorname{Re}(0_{\mathbb{C}}) = 0_{\mathbb{R}}$ is identically zero (hence $\mathbb{R}$-linear) and $\sigma(v) - i\sigma(iv) = 0_{\mathbb{R}} - i\cdot 0_{\mathbb{R}} = 0_{\mathbb{C}} = \varphi(v)$.

---
### $\mathbb{R}$-Linearity of $\sigma$
Let $u, v \in V$ and $c \in \mathbb{R}$ be arbitrary. Because $\varphi \in \mathcal{L}(V, \mathbb{C})$, additivity of $\varphi$ and additivity of $\operatorname{Re}$ on $\mathbb{C}$ (by [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugation identities]], since $\operatorname{Re}(w + z) = \frac{1}{2}(w + z + \overline{w + z}) = \frac{1}{2}(w + \overline{w}) + \frac{1}{2}(z + \overline{z}) = \operatorname{Re}(w) + \operatorname{Re}(z)$) yield:
$$
\begin{gather}
\sigma(u + v) = \operatorname{Re}\big(\varphi(u + v)\big) = \operatorname{Re}\big(\varphi(u) + \varphi(v)\big) = \operatorname{Re}\big(\varphi(u)\big) + \operatorname{Re}\big(\varphi(v)\big) = \sigma(u) + \sigma(v). \tag{1}
\end{gather}
$$
Because $c \in \mathbb{R}$, writing $\varphi(v) = x + iy$ ($x, y \in \mathbb{R}$) gives $c\varphi(v) = cx + i(cy)$, so $\operatorname{Re}(c\varphi(v)) = cx = c\operatorname{Re}(\varphi(v))$. Applying $\mathbb{C}$-homogeneity of $\varphi$ therefore produces:
$$
\begin{gather}
\sigma(cv) = \operatorname{Re}\big(\varphi(cv)\big) = \operatorname{Re}\big(c\varphi(v)\big) = c\operatorname{Re}\big(\varphi(v)\big) = c\sigma(v). \tag{2}
\end{gather}
$$
Step 1 and step 2 verify additivity and $\mathbb{R}$-homogeneity of $\sigma$, proving that $\sigma$ is an $\mathbb{R}$-linear map from $V$ to $\mathbb{R}$.

---
### Reconstruction of $\varphi$ from $\sigma$
Fix an arbitrary vector $v \in V$, and write $\varphi(v) = a + bi$ where $a = \operatorname{Re}(\varphi(v)) = \sigma(v) \in \mathbb{R}$ and $b = \operatorname{Im}(\varphi(v)) \in \mathbb{R}$ are its [[Chapter 5 - Complex Numbers and Elementary Functions|real and imaginary parts]]. Because $\varphi \in \mathcal{L}(V, \mathbb{C})$ is $\mathbb{C}$-homogeneous and $i \in \mathbb{C}$, evaluating $\varphi$ at $iv$ yields:
$$
\begin{gather}
\varphi(iv) = i\varphi(v) = i(a + bi) = ia + b i^2 = -b + ai. \tag{3}
\end{gather}
$$
Taking the real part of step 3 gives:
$$
\begin{gather}
\sigma(iv) = \operatorname{Re}\big(\varphi(iv)\big) = \operatorname{Re}(-b + ai) = -b, \tag{4}
\end{gather}
$$
whence $b = -\sigma(iv)$. Substituting $a = \sigma(v)$ and $b = -\sigma(iv)$ into $\varphi(v) = a + bi$ yields:
$$
\begin{gather}
\varphi(v) = \sigma(v) + (-\sigma(iv))i = \sigma(v) - i\sigma(iv). \tag{5}
\end{gather}
$$
Because $v \in V$ was arbitrary, step 5 holds for every $v \in V$.
$$\textbf{Q.E.D.}$$