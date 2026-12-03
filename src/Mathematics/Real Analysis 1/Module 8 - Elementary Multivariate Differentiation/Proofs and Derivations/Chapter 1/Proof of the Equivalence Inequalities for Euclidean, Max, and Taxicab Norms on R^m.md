---
dg-publish: true
---
Let $m \in \mathbb{N}$. For each vector $x = (x^1, \dots, x^m) \in \mathbb{R}^m$, the Euclidean norm $\|x\|_2 := \bigl(\sum_{j=1}^m (x^j)^2\bigr)^{1/2} = d(0, x)$, the taxicab norm $\|x\|_1 := \sum_{j=1}^m |x^j|$, and the supremum norm $\|x\|_\infty := \max_{1 \le j \le m} |x^j|$ are well-defined nonnegative real quantities (the maximum exists because $\{1, \dots, m\}$ is finite and non-empty).

# Part 1: Norm Axioms for $\|\cdot\|_1$ and $\|\cdot\|_\infty$
Let $x = (x^1, \dots, x^m), y = (y^1, \dots, y^m) \in \mathbb{R}^m$ and $\alpha \in \mathbb{R}$ be arbitrary. Every condition of `Definition: Abstract Norm on a Vector Space` ([[Chapter 1 - Inner Products and Norms]]) is verified for both mappings:

1. **Verification for $\|\cdot\|_1$:**
   - *Nonnegativity and Positive Definiteness:* Because $|x^j| \ge 0$ for each $j \in \{1, \dots, m\}$, $\|x\|_1 = \sum_{j=1}^m |x^j| \ge 0$. If $x = 0$, then $x^j = 0$ for all $j$, so $\|0\|_1 = 0$. Conversely, if $\sum_{j=1}^m |x^j| = 0$, then nonnegativity of each summand forces $|x^j| = 0$ for every $j \in \{1, \dots, m\}$, whence $x = 0$.
   - *Absolute Homogeneity:* Using $|\alpha x^j| = |\alpha|\,|x^j|$,
     $$
     \begin{gather}
     \|\alpha x\|_1 = \sum_{j=1}^m |\alpha x^j| = \sum_{j=1}^m |\alpha|\,|x^j| = |\alpha| \sum_{j=1}^m |x^j| = |\alpha|\,\|x\|_1. \tag{1}
     \end{gather}
     $$
   - *Triangle Inequality:* Summing the real triangle inequality $|x^j + y^j| \le |x^j| + |y^j|$ over $j \in \{1, \dots, m\}$ yields:
     $$
     \begin{gather}
     \|x + y\|_1 = \sum_{j=1}^m |x^j + y^j| \le \sum_{j=1}^m \bigl(|x^j| + |y^j|\bigr) = \sum_{j=1}^m |x^j| + \sum_{j=1}^m |y^j| = \|x\|_1 + \|y\|_1. \tag{2}
     \end{gather}
     $$

2. **Verification for $\|\cdot\|_\infty$:**
   - *Nonnegativity and Positive Definiteness:* Because $|x^j| \ge 0$ for all $j \in \{1, \dots, m\}$, $\|x\|_\infty = \max_{1 \le j \le m} |x^j| \ge 0$. If $x = 0$, then $|x^j| = 0$ for all $j$, giving $\|0\|_\infty = 0$. Conversely, if $\|x\|_\infty = 0$, then $0 \le |x^j| \le \|x\|_\infty = 0$ forces $x^j = 0$ for all $j \in \{1, \dots, m\}$, so $x = 0$.
   - *Absolute Homogeneity:* Because $|\alpha| \ge 0$ preserves non-strict inequalities on $\{|x^1|, \dots, |x^m|\}$, multiplying the maximizing term by $|\alpha|$ yields:
     $$
     \begin{gather}
     \|\alpha x\|_\infty = \max_{1 \le j \le m} |\alpha x^j| = \max_{1 \le j \le m} |\alpha|\,|x^j| = |\alpha| \max_{1 \le j \le m} |x^j| = |\alpha|\,\|x\|_\infty. \tag{3}
     \end{gather}
     $$
   - *Triangle Inequality:* For every $j \in \{1, \dots, m\}$, $|x^j + y^j| \le |x^j| + |y^j| \le \|x\|_\infty + \|y\|_\infty$. Taking the maximum over $j \in \{1, \dots, m\}$ gives:
     $$
     \begin{gather}
     \|x + y\|_\infty = \max_{1 \le j \le m} |x^j + y^j| \le \|x\|_\infty + \|y\|_\infty. \tag{4}
     \end{gather}
     $$

Steps 1–4 verify that both $\|\cdot\|_1$ and $\|\cdot\|_\infty$ are norms on $\mathbb{R}^m$.

---
# Part 2: Chain of Five Norm Inequalities
Let $x = (x^1, \dots, x^m) \in \mathbb{R}^m$ and $i \in \{1, \dots, m\}$ be arbitrary.

1. **Coordinate Bound ($|x^i| \le \|x\|_\infty$):** Directly by definition of the maximum over $\{1, \dots, m\}$,
   $$
   \begin{gather}
   |x^i| \le \max_{1 \le j \le m} |x^j| = \|x\|_\infty. \tag{5}
   \end{gather}
   $$
2. **Supremum–Euclidean Bound ($\|x\|_\infty \le \|x\|_2$):** Choose $k \in \{1, \dots, m\}$ attaining $\|x\|_\infty = |x^k|$. Because $(x^j)^2 \ge 0$ for all $j \in \{1, \dots, m\}$,
   $$
   \begin{gather}
   \|x\|_\infty^2 = (x^k)^2 \le \sum_{j=1}^m (x^j)^2 = \|x\|_2^2. \tag{6}
   \end{gather}
   $$
   Taking principal nonnegative square roots in step 6 (matching [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]) yields $\|x\|_\infty \le \|x\|_2$.
3. **Euclidean–Taxicab Lower Bound ($\|x\|_2 \le \|x\|_1$):** Expanding $\|x\|_1^2 = \bigl(\sum_{j=1}^m |x^j|\bigr)^2$ yields:
   $$
   \begin{gather}
   \|x\|_1^2 = \sum_{j=1}^m (x^j)^2 + 2 \sum_{1 \le j < l \le m} |x^j|\,|x^l| \ge \sum_{j=1}^m (x^j)^2 = \|x\|_2^2, \tag{7}
   \end{gather}
   $$
   since every product $2|x^j|\,|x^l| \ge 0$ (and the cross-sum is empty, equal to $0$, when $m = 1$). Taking nonnegative square roots in step 7 yields $\|x\|_2 \le \|x\|_1$.
4. **Taxicab–Euclidean Upper Bound ($\|x\|_1 \le \sqrt{m}\,\|x\|_2$):** Equipping $\mathbb{R}^m$ with its standard Euclidean inner product $\langle u, v \rangle = \sum_{j=1}^m u^j v^j$ ([[Chapter 1 - Inner Products and Norms]]) and applying [[Proof of the Cauchy-Schwarz Inequality]] to $\mathbf{1} := (1, \dots, 1) \in \mathbb{R}^m$ and $|x| := (|x^1|, \dots, |x^m|) \in \mathbb{R}^m$ produces:
   $$
   \begin{gather}
   \|x\|_1 = \sum_{j=1}^m 1 \cdot |x^j| = \langle \mathbf{1}, |x| \rangle \le \|\mathbf{1}\|_2\,\||x|\|_2 = \left(\sum_{j=1}^m 1^2\right)^{1/2} \left(\sum_{j=1}^m |x^j|^2\right)^{1/2} = \sqrt{m}\,\|x\|_2. \tag{8}
   \end{gather}
   $$
5. **Euclidean–Supremum Upper Bound ($\sqrt{m}\,\|x\|_2 \le m\,\|x\|_\infty$):** Because $|x^j| \le \|x\|_\infty$ for every $j \in \{1, \dots, m\}$, squaring and summing over $j = 1, \dots, m$ yields:
   $$
   \begin{gather}
   \|x\|_2^2 = \sum_{j=1}^m (x^j)^2 \le \sum_{j=1}^m \|x\|_\infty^2 = m\,\|x\|_\infty^2. \tag{9}
   \end{gather}
   $$
   Taking nonnegative square roots in step 9 gives $\|x\|_2 \le \sqrt{m}\,\|x\|_\infty$ (matching [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]). Multiplying by $\sqrt{m} > 0$ yields $\sqrt{m}\,\|x\|_2 \le m\,\|x\|_\infty$.

Combining steps 5–9 establishes the complete chain:
$$
\begin{gather}
|x^i| \le \|x\|_\infty \le \|x\|_2 \le \|x\|_1 \le \sqrt{m}\,\|x\|_2 \le m\,\|x\|_\infty. \tag{10}
\end{gather}
$$

---
# Part 3: Sharpness of Every Pairwise Bounding Constant
From step 9 and step 10, all three pairwise bilateral inequalities
$$
\begin{gather}
\|x\|_\infty \le \|x\|_2 \le \sqrt{m}\,\|x\|_\infty, \qquad \|x\|_2 \le \|x\|_1 \le \sqrt{m}\,\|x\|_2, \qquad \|x\|_\infty \le \|x\|_1 \le m\,\|x\|_\infty \tag{11}
\end{gather}
$$
hold for every $x \in \mathbb{R}^m$. To verify that every bounding constant in step 11 is sharp over $\mathbb{R}^m \setminus \{0\}$:

- Evaluate at the first standard basis vector $e_1 := (1, 0, \dots, 0) \in \mathbb{R}^m \setminus \{0\}$:
  $$
  \begin{gather}
  \|e_1\|_\infty = 1, \qquad \|e_1\|_2 = 1, \qquad \|e_1\|_1 = 1, \tag{12}
  \end{gather}
  $$
  attaining equality simultaneously in $\|e_1\|_\infty = \|e_1\|_2$, $\|e_1\|_2 = \|e_1\|_1$, and $\|e_1\|_\infty = \|e_1\|_1$. Thus no constant larger than $1$ can replace the lower factor $1$ in any of the three pairs of step 11.

- Evaluate at the all-ones vector $\mathbf{1} := (1, 1, \dots, 1) \in \mathbb{R}^m \setminus \{0\}$:
  $$
  \begin{gather}
  \|\mathbf{1}\|_\infty = 1, \qquad \|\mathbf{1}\|_2 = \sqrt{m}, \qquad \|\mathbf{1}\|_1 = m, \tag{13}
  \end{gather}
  $$
  attaining equality simultaneously in $\|\mathbf{1}\|_2 = \sqrt{m}\,\|\mathbf{1}\|_\infty$, $\|\mathbf{1}\|_1 = \sqrt{m}\,\|\mathbf{1}\|_2$, and $\|\mathbf{1}\|_1 = m\,\|\mathbf{1}\|_\infty$. Thus no constant smaller than $\sqrt{m}$ or $m$ can replace the upper constants in step 11.

Steps 12 and 13 confirm that every pairwise constant in step 11 is sharp over $\mathbb{R}^m \setminus \{0\}$.

$$\textbf{Q.E.D.}$$