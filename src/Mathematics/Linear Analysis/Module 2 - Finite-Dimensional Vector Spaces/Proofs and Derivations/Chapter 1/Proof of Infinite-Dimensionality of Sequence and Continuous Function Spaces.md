---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $\mathbb{F}^\infty := \mathbb{F}^{\mathbb{N}}$ denote the [[Proof of Vector Space Structure of Function Spaces|vector space]] over $\mathbb{F}$ of all infinite sequences $(x_1, x_2, \dots)$ with $x_j \in \mathbb{F}$, and let $C([0, 1]) \subseteq \mathbb{R}^{[0, 1]}$ denote the collection of all real-valued functions [[Chapter 2 - Properties of Continuous Functions|continuous at every point of $[0, 1]$]]. The constant unit sequence $(1_{\mathbb{F}}, 1_{\mathbb{F}}, \dots) \in \mathbb{F}^\infty$ and the identity mapping $x \mapsto x$ in $C([0, 1])$ confirm that both spaces are non-empty and non-degenerate.

---
# Proposition 1
$\mathbb{F}^\infty$ is a [[Proof of Vector Space Structure of Function Spaces|vector space]] over $\mathbb{F}$ with additive identity $0_{\mathbb{F}^\infty} := (0_{\mathbb{F}}, 0_{\mathbb{F}}, \dots)$. For each $k \in \mathbb{N}$, define the $k$-th standard unit sequence $e_k := (e_{k,1}, e_{k,2}, \dots) \in \mathbb{F}^\infty$ by:
$$
\begin{gather}
e_{k,j} := \begin{cases} 1_{\mathbb{F}}, & \text{if } j = k \\ 0_{\mathbb{F}}, & \text{if } j \neq k \end{cases} \quad \forall j \in \mathbb{N} \tag{1}
\end{gather}
$$
Fix an arbitrary positive integer $m \in \mathbb{N}$, and suppose scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 e_1 + \cdots + a_m e_m = 0_{\mathbb{F}^\infty} \tag{2}
\end{gather}
$$
For each index $j \in \{1, \dots, m\}$, evaluating the $j$-th coordinate of step 2 under entrywise addition and scalar multiplication in $\mathbb{F}^\infty$ and substituting step 1 (for $m = 1$, leaving $a_1 1_{\mathbb{F}} = a_1$; for $m \ge 2$, eliminating all terms with $k \neq j$ via $a_k 0_{\mathbb{F}} = 0_{\mathbb{F}}$) gives:
$$
\begin{gather}
a_j = \sum_{k=1}^m a_k e_{k,j} = 0_{\mathbb{F}} \tag{3}
\end{gather}
$$
Step 3 forces $a_1 = \cdots = a_m = 0_{\mathbb{F}}$. Because $m \in \mathbb{N}$ was arbitrary, the list $e_1, \dots, e_m$ is linearly independent in $\mathbb{F}^\infty$ for every $m \in \mathbb{N}$. By the [[Proof of Sequential Characterization of Infinite-Dimensional Vector Spaces|sequential characterization of infinite-dimensional vector spaces]], $\mathbb{F}^\infty$ is infinite-dimensional over $\mathbb{F}$.

---
# Proposition 2
##### Subspace Structure of $C([0, 1])$
$\mathbb{R}^{[0, 1]}$ is a [[Proof of Vector Space Structure of Function Spaces|real vector space]] under pointwise addition and scalar multiplication, with additive identity the zero function $0_{\mathbb{R}^{[0, 1]}}(x) := 0$ for all $x \in [0, 1]$. The three conditions of the [[Proof of the Subspace Criterion|subspace criterion]] are verified for $C([0, 1]) \subseteq \mathbb{R}^{[0, 1]}$:

1. **Additive Identity:** For any point $a \in [0, 1]$ and any $\varepsilon > 0$, taking $\delta := 1 > 0$ gives $|0_{\mathbb{R}^{[0, 1]}}(x) - 0_{\mathbb{R}^{[0, 1]}}(a)| = 0 < \varepsilon$ for all $x \in [0, 1]$ with $|x - a| < \delta$, so $0_{\mathbb{R}^{[0, 1]}} \in C([0, 1])$.
2. **Closure under Addition:** Let $f, g \in C([0, 1])$ be arbitrary. For every $a \in [0, 1]$, both $f$ and $g$ are continuous at $a$, so [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under linear combinations]] (with $\alpha = \beta = 1$) establishes continuity of $f + g$ at $a$, giving $f + g \in C([0, 1])$.
3. **Closure under Scalar Multiplication:** Let $\alpha \in \mathbb{R}$ and $f \in C([0, 1])$ be arbitrary. For every $a \in [0, 1]$, [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under linear combinations]] (with $\beta = 0$ and $g = 0_{\mathbb{R}^{[0, 1]}}$) establishes continuity of $\alpha f$ at $a$, giving $\alpha f \in C([0, 1])$.

By the [[Proof of the Subspace Criterion|subspace criterion]], $C([0, 1])$ is a subspace of $\mathbb{R}^{[0, 1]}$ and therefore a vector space over $\mathbb{R}$ with zero vector $0_{C([0, 1])} := 0_{\mathbb{R}^{[0, 1]}}$.

##### Linear Independence of Monomials via Right-Hand Limits
For each $k \in \mathbb{N}$, define $f_k : [0, 1] \to \mathbb{R}$ by $f_k(x) := x^{k-1}$ (with $f_1(x) := 1$ for all $x \in [0, 1]$). Note that $f_1 \in C([0, 1])$ as a constant function (taking $\delta = 1 > 0$) and $f_2(x) = x$ belongs to $C([0, 1])$ (for any $a \in [0, 1]$ and $\varepsilon > 0$, taking $\delta := \varepsilon > 0$ yields $|x - a| < \delta \implies |f_2(x) - f_2(a)| < \varepsilon$). Because $f_{k+1} = f_k \cdot f_2$ for all $k \in \mathbb{N}$, [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under products]] together with [[Proof that Induction Works|mathematical induction]] confirms $f_k \in C([0, 1])$ for every $k \in \mathbb{N}$.

To apply [[Chapter 2 - Limits of Functions|limits over the right-hand base at $0$]], consider the domain $E_+ := (0, 1] = [0, 1] \cap (0, +\infty)$ and the family $\mathcal{B}(0^+) := \{(0, \delta) \cap (0, 1] : \delta > 0\}$. Because every set $(0, \delta) \cap (0, 1]$ contains $\min(\delta/2, 1/2)$ (hence is non-empty) and the intersection of sets for $\delta_1, \delta_2 > 0$ contains $(0, \min(\delta_1, \delta_2)) \cap (0, 1]$, $\mathcal{B}(0^+)$ satisfies both axioms of a [[Chapter 2 - Limits of Functions|filter base]]. On $E_+$, $\lim_{\mathcal{B}(0^+)} x = 0$ (given $\varepsilon > 0$, every $x \in (0, \varepsilon) \cap (0, 1]$ satisfies $|x - 0| = x < \varepsilon$). Consequently, the [[Proof of Arithmetic Operations on Limits|product rule for limits]] and [[Proof that Induction Works|mathematical induction]] yield $\lim_{x \to 0^+} x^r = 0$ for every $r \in \mathbb{N}$. Combining this with the [[Proof of General Limit Properties|limit of a constant function]] and the [[Proof of Arithmetic Operations on Limits|sum and product rules for limits]] shows that for any real scalars $c_0, c_1, \dots, c_s \in \mathbb{R}$ ($s \ge 0$):
$$
\begin{gather}
\lim_{x \to 0^+} \left(c_0 + \sum_{r=1}^s c_r x^r\right) = c_0 \tag{4}
\end{gather}
$$
where the sum is empty when $s = 0$.

Now fix an arbitrary $m \in \mathbb{N}$, and suppose scalars $a_1, \dots, a_m \in \mathbb{R}$ satisfy $a_1 f_1 + \cdots + a_m f_m = 0_{C([0, 1])}$, so that:
$$
\begin{gather}
a_1 + a_2 x + \cdots + a_m x^{m-1} = 0 \quad \forall x \in [0, 1] \tag{5}
\end{gather}
$$
Define the subset $E_{\text{ind}} \subseteq \mathbb{N}$ of integers $j \in \mathbb{N}$ such that either $j > m$, or $j \le m$ and $a_1 = \cdots = a_j = 0$:

- **Base Case ($j = 1$):** Restricting step 5 to $x \in (0, 1]$ gives $a_1 + \sum_{r=1}^{m-1} a_{1+r} x^r = 0$ (reducing to $a_1 = 0$ when $m = 1$). Taking $\lim_{x \to 0^+}$ on both sides via step 4, the [[Proof of General Limit Properties|limit of a constant function]] ($\lim_{x \to 0^+} 0 = 0$), and [[Proof of General Limit Properties|uniqueness of limits over a filter base]] forces $a_1 = 0$, placing $1 \in E_{\text{ind}}$.
- **Inductive Step:** Fix $j \in E_{\text{ind}}$. If $j + 1 > m$, then $j + 1 \in E_{\text{ind}}$ immediately. Suppose $j + 1 \le m$; then $j < m$, so $a_1 = \cdots = a_j = 0$ by $j \in E_{\text{ind}}$, reducing step 5 on $(0, 1]$ to $\sum_{k=j+1}^m a_k x^{k-1} = 0$. Because $x > 0$ for every $x \in (0, 1]$, $x^j > 0$ holds throughout $(0, 1]$, and dividing across by $x^j$ yields:
$$
\begin{gather}
a_{j+1} + \sum_{r=1}^{m-(j+1)} a_{j+1+r} x^r = 0 \quad \forall x \in (0, 1] \tag{6}
\end{gather}
$$
Taking $\lim_{x \to 0^+}$ in step 6 via step 4 together with the [[Proof of General Limit Properties|limit of a constant function and uniqueness of limits]] forces $a_{j+1} = 0$. Hence $a_1 = \cdots = a_{j+1} = 0$, placing $j + 1 \in E_{\text{ind}}$.

By [[Proof that Induction Works|mathematical induction]], $E_{\text{ind}} = \mathbb{N}$. Specializing to $j = m \in \mathbb{N}$ yields $a_1 = \cdots = a_m = 0$. Because $m \in \mathbb{N}$ was arbitrary, the list $f_1, \dots, f_m$ is linearly independent in $C([0, 1])$ for every $m \in \mathbb{N}$. By the [[Proof of Sequential Characterization of Infinite-Dimensional Vector Spaces|sequential characterization of infinite-dimensional vector spaces]], $C([0, 1])$ is infinite-dimensional over $\mathbb{R}$.
$$\textbf{Q.E.D.}$$