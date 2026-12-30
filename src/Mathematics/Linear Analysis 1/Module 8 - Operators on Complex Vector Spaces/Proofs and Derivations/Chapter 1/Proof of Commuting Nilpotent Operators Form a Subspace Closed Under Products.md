---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $\mathcal{L}(V)$ denote the space of linear operators on $V$ equipped with identity $I_V$ and zero operator $0_{\mathcal{L}(V)}$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Proof of Vector Space Structure of the Space of Linear Maps]]), using the convention $A^0 := I_V$ and $A^{k+1} := A A^k$ for $A \in \mathcal{L}(V)$ and $k \ge 0$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $M(x_1, x_2, x_3) := (x_2, x_3, 0_{\mathbb{F}})$, $N := M^2$ (so $M^2(x_1, x_2, x_3) = (x_3, 0_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_{\mathcal{L}(V)}$, $M^3 = 0_{\mathcal{L}(V)}$, and $N^2 = M^4 = 0_{\mathcal{L}(V)}$, giving indices $m = 3$, $r = 2$, and $MN = NM = M^3 = 0_{\mathcal{L}(V)}$), and the commutative subalgebra $\mathcal{A} := \operatorname{span}(I_V, M, M^2)$ (a subspace by [[Proof that Span is the Smallest Containing Subspace]] closed under commutative multiplication since $M^3 = 0_{\mathcal{L}(V)}$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Part 1
Let $M, N \in \mathcal{L}(V)$ be commuting nilpotent operators ($MN = NM$) with indices of nilpotency $m \ge 1$ and $r \ge 1$, respectively (so $M^m = 0_{\mathcal{L}(V)}$ with $M^k \neq 0_{\mathcal{L}(V)}$ for $1 \le k < m$, and $N^r = 0_{\mathcal{L}(V)}$ with $N^k \neq 0_{\mathcal{L}(V)}$ for $1 \le k < r$), and let $c \in \mathbb{F}$.

First, observe the following elementary identities in $\mathcal{L}(V)$:
- **Zero-operator annihilation:** For any $A \in \mathcal{L}(V)$ and any $v \in V$, $(0_{\mathcal{L}(V)} A)(v) = 0_{\mathcal{L}(V)}(Av) = 0_V$ and $(A 0_{\mathcal{L}(V)})(v) = A(0_V) = 0_V$ (by linearity of $A$), so $0_{\mathcal{L}(V)} A = A 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$.
- **Scalar homogeneity of powers:** For any $A \in \mathcal{L}(V)$ and $a \in \mathbb{F}$, $(aA)^k = a^k A^k$ for every integer $k \ge 1$. Induction on $k \ge 1$: for $k = 1$, $(aA)^1 = aA = a^1 A^1$; assuming $(aA)^k = a^k A^k$, the [[Proof of Algebraic Properties of Products of Linear Maps|scalar-compatibility and associativity laws for operator products]] yield $(aA)^{k+1} = (aA)(aA)^k = (aA)(a^k A^k) = a\big(a^k (A A^k)\big) = a^{k+1} A^{k+1}$.
- **Commuting product power law:** Because $MN = NM$, induction on $j \ge 0$ shows $M^j N = N M^j$ (base case $j = 0$: $I_V N = N = N I_V$; inductive step: $M^{j+1} N = (M M^j)N = M(M^j N) = M(N M^j) = (MN)M^j = (NM)M^j = N M^{j+1}$ by associativity), and reversing the roles of $M$ and $N$ yields $M N^j = N^j M$ for all $j \ge 0$. Consequently, $(MN)^k = M^k N^k$ for every integer $k \ge 0$ by induction on $k$: for $k = 0$, $(MN)^0 = I_V = I_V I_V = M^0 N^0$; assuming $(MN)^k = M^k N^k$, associativity and $N M^k = M^k N$ give $(MN)^{k+1} = (MN)(M^k N^k) = M(N M^k)N^k = M(M^k N)N^k = (M M^k)(N N^k) = M^{k+1} N^{k+1}$.

1. **Scalar multiplication:**
   - If $c = 0_{\mathbb{F}}$, then for every $v \in V$, $(0_{\mathbb{F}} M)(v) = 0_{\mathbb{F}}(Mv) = 0_V = 0_{\mathcal{L}(V)}(v)$, so $(0_{\mathbb{F}} M)^1 = 0_{\mathcal{L}(V)}$. Because the index of nilpotency is the smallest positive integer exponent annihilating the operator, $cM = 0_{\mathcal{L}(V)}$ is nilpotent of index $1$.
   - If $c \neq 0_{\mathbb{F}}$, scalar homogeneity of powers yields $(cM)^k = c^k M^k$ for every integer $k \ge 1$. Because $\mathbb{F}$ is a field and $c \neq 0_{\mathbb{F}}$, $c^k \neq 0_{\mathbb{F}}$ has multiplicative inverse $c^{-k} \in \mathbb{F}$. For every integer $k \ge 1$, multiplying by $c^{-k}$ (and conversely substituting $M^k = 0_{\mathcal{L}(V)}$) establishes:
     $$
     \begin{gather}
     (cM)^k = 0_{\mathcal{L}(V)} \iff c^k M^k = 0_{\mathcal{L}(V)} \iff M^k = 0_{\mathcal{L}(V)}. \tag{1}
     \end{gather}
     $$
     By step 1, $(cM)^m = 0_{\mathcal{L}(V)}$ and $(cM)^k \neq 0_{\mathcal{L}(V)}$ for all integers $1 \le k < m$ (vacuously when $m = 1$, including $V = \{0_V\}$). Hence $cM$ is nilpotent of index $m$.

2. **Product:** Set $s := \min(m, r) \ge 1$. Because $MN = NM$, the commuting product power law gives $(MN)^s = M^s N^s$. If $s = m$, then $M^s = M^m = 0_{\mathcal{L}(V)}$, so zero-operator annihilation gives $(MN)^s = 0_{\mathcal{L}(V)} N^s = 0_{\mathcal{L}(V)}$; if $s = r$, then $N^s = N^r = 0_{\mathcal{L}(V)}$, so $(MN)^s = M^s 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$. In either case, $(MN)^{\min(m, r)} = 0_{\mathcal{L}(V)}$, so $MN = NM$ is nilpotent with index of nilpotency at most $\min(m, r)$.

3. **Sum:** First establish by induction on $k \ge 1$ the binomial expansion in $\mathcal{L}(V)$:
   $$
   \begin{gather}
   (M + N)^k = \sum_{j=0}^{k} \binom{k}{j} M^j N^{k - j}. \tag{2}
   \end{gather}
   $$
   For $k = 1$, the right-hand side is $\binom{1}{0} M^0 N^1 + \binom{1}{1} M^1 N^0 = I_V N + M I_V = N + M = M + N$. Assuming step 2 holds for some integer $k \ge 1$, distributivity and scalar compatibility of composition over addition ([[Proof of Algebraic Properties of Products of Linear Maps]]) together with $N M^j = M^j N$ yield:
   $$
   \begin{align}
   (M + N)^{k+1} &= (M + N)\sum_{j=0}^{k} \binom{k}{j} M^j N^{k - j} \\[2mm]
   &= \sum_{j=0}^{k} \binom{k}{j} M^{j+1} N^{k - j} + \sum_{j=0}^{k} \binom{k}{j} M^j N^{k + 1 - j} \\[2mm]
   &= \sum_{j=1}^{k+1} \binom{k}{j - 1} M^j N^{k + 1 - j} + \sum_{j=0}^{k} \binom{k}{j} M^j N^{k + 1 - j} \\[2mm]
   &= \binom{k}{0} M^0 N^{k+1} + \sum_{j=1}^{k} \left(\binom{k}{j - 1} + \binom{k}{j}\right) M^j N^{k + 1 - j} + \binom{k}{k} M^{k+1} N^0 \\[2mm]
   &= \sum_{j=0}^{k+1} \binom{k + 1}{j} M^j N^{k + 1 - j}, \tag{3}
   \end{align}
   $$
   where step 3 applies $\binom{k}{0} = \binom{k+1}{0} = 1$, $\binom{k}{k} = \binom{k+1}{k+1} = 1$, and Pascal's identity $\binom{k}{j-1} + \binom{k}{j} = \binom{k+1}{j}$ for $1 \le j \le k$. This completes the induction proving step 2 for all $k \ge 1$.

   Now set $t := m + r - 1 \ge 1$ and apply step 2 at $k = t$. For every index $j \in \{0, 1, \dots, t\}$, either $j \ge m$ or $j \le m - 1$:
   - If $j \ge m$, then $j - m \ge 0$, so the [[Proof of Exponent Laws for Linear Operators|product law for operator powers]] and zero-operator annihilation yield $M^j = M^{j - m} M^m = M^{j - m} 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$ (with $M^0 = I_V$ when $j = m$).
   - If $j \le m - 1$, then $t - j = (m + r - 1) - j \ge r$, so $t - j - r \ge 0$, and the [[Proof of Exponent Laws for Linear Operators|product law for operator powers]] and zero-operator annihilation yield $N^{t - j} = N^{t - j - r} N^r = N^{t - j - r} 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$ (with $N^0 = I_V$ when $t - j = r$).

   In both cases, zero-operator annihilation forces $M^j N^{t - j} = 0_{\mathcal{L}(V)}$, and hence $\binom{t}{j} M^j N^{t - j} = 0_{\mathcal{L}(V)}$ for every $j \in \{0, 1, \dots, t\}$. Summing over $j$ gives $(M + N)^{m + r - 1} = 0_{\mathcal{L}(V)}$, so $M + N$ is nilpotent with index of nilpotency at most $m + r - 1$.

---
# Part 2
Let $\mathcal{A} \subseteq \mathcal{L}(V)$ be any commutative subalgebra of $\mathcal{L}(V)$—that is, a subspace of $\mathcal{L}(V)$ closed under operator composition such that $AB = BA$ for all $A, B \in \mathcal{A}$—and let
$$
\begin{gather}
\mathcal{N}(\mathcal{A}) := \{A \in \mathcal{A} : A \text{ is nilpotent}\}. \tag{4}
\end{gather}
$$
Verify the conditions of [[Proof of the Subspace Criterion|the subspace criterion]] together with closure under products for the set in step 4:
1. **Zero operator:** Because $\mathcal{A}$ is a subspace of $\mathcal{L}(V)$, $0_{\mathcal{L}(V)} \in \mathcal{A}$. Since $0_{\mathcal{L}(V)}^1 = 0_{\mathcal{L}(V)}$, the zero operator is nilpotent (of index $1$), so $0_{\mathcal{L}(V)} \in \mathcal{N}(\mathcal{A})$.
2. **Closure under scalar multiplication:** Let $c \in \mathbb{F}$ and $A \in \mathcal{N}(\mathcal{A})$. Because $\mathcal{A}$ is a subspace, $cA \in \mathcal{A}$; because $A$ is nilpotent (and commutes with itself), item 1 of Part 1 implies that $cA$ is nilpotent. Thus $cA \in \mathcal{N}(\mathcal{A})$.
3. **Closure under addition:** Let $A, B \in \mathcal{N}(\mathcal{A})$. Because $\mathcal{A}$ is a commutative subalgebra, $A + B \in \mathcal{A}$ and $AB = BA$. Because $A$ and $B$ are commuting nilpotent operators, item 3 of Part 1 implies that $A + B$ is nilpotent. Thus $A + B \in \mathcal{N}(\mathcal{A})$.
4. **Closure under products:** For any $A, B \in \mathcal{N}(\mathcal{A})$, closure of $\mathcal{A}$ under composition gives $AB \in \mathcal{A}$, and commutativity $AB = BA$ together with item 2 of Part 1 implies that $AB$ is nilpotent. Thus $AB \in \mathcal{N}(\mathcal{A})$.

By [[Proof of the Subspace Criterion|the subspace criterion]], conditions 1–3 establish that $\mathcal{N}(\mathcal{A})$ is a subspace of $\mathcal{L}(V)$, and condition 4 establishes that $\mathcal{N}(\mathcal{A})$ is closed under products.
$$\textbf{Q.E.D.}$$