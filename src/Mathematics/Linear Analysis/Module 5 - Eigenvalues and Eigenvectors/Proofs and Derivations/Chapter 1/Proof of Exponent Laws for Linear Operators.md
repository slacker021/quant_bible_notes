---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be an arbitrary (not necessarily finite-dimensional) [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|vector space]] over $\mathbb{F}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. By the [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]], composition of operators in $\mathcal{L}(V)$ is associative and satisfies $I_V S = S = S I_V$ for every $S \in \mathcal{L}(V)$, so by induction on $m \ge 0$, every power $T^m$ belongs to $\mathcal{L}(V)$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}$ over $\mathbb{F}$]] with $T(x) := 2x$—which is invertible with $T^{-1}(x) = \frac{1}{2}x$ and satisfies $T^m T^n(x) = 2^{m+n}x = T^{m+n}(x)$ and $(T^m)^n(x) = 2^{mn}x = T^{mn}(x)$ for all $m, n \in \mathbb{Z}$—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Nonnegative Integer Exponents $m, n \ge 0$)
1. **Product Law $T^m T^n = T^{m+n}$:** Fix an arbitrary integer $m \ge 0$ and proceed by induction on $n \ge 0$.
   - *Base Case ($n = 0$):* Because $T^0 = I_V$, the identity law for composition gives $T^m T^0 = T^m I_V = T^m = T^{m+0}$.
   - *Inductive Step:* Assume $T^m T^n = T^{m+n}$ for a fixed $n \ge 0$. First note that $T^k T = T T^k = T^{k+1}$ for every $k \ge 0$ (by a straightforward induction on $k \ge 0$: for $k = 0$, $I_V T = T = T I_V = T^1$; if $T^k T = T T^k = T^{k+1}$, then associativity gives $T^{k+1} T = (T T^k)T = T(T^k T) = T T^{k+1} = T^{k+2}$). Using [[Proof of Algebraic Properties of Products of Linear Maps|associativity of composition]] and the inductive hypothesis:
$$
\begin{gather}
T^m T^{n+1} = T^m (T T^n) = T^m (T^n T) = (T^m T^n) T = T^{m+n} T = T^{m+n+1}. \tag{1}
\end{gather}
$$
   Step 1 completes the induction, proving $T^m T^n = T^{m+n}$ for all $m, n \ge 0$.
2. **Power-of-Power Law $(T^m)^n = T^{mn}$:** Fix an arbitrary integer $m \ge 0$ and proceed by induction on $n \ge 0$.
   - *Base Case ($n = 0$):* $(T^m)^0 = I_V = T^0 = T^{m \cdot 0}$.
   - *Inductive Step:* Assume $(T^m)^n = T^{mn}$ for a fixed $n \ge 0$. Applying the recursive definition of positive powers and the product law from step 1 yields:
$$
\begin{gather}
(T^m)^{n+1} = T^m (T^m)^n = T^m T^{mn} = T^{m + mn} = T^{m(n+1)}. \tag{2}
\end{gather}
$$
   Step 2 completes the induction, proving $(T^m)^n = T^{mn}$ for all $m, n \ge 0$.

---
### Part 2 (Invertible Operator and Arbitrary Integer Exponents $m, n \in \mathbb{Z}$)
Assume now that $T \in \mathcal{L}(V)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]], with [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]] $T^{-1} \in \mathcal{L}(V)$ satisfying $T T^{-1} = T^{-1} T = I_V$.

1. **Inverses of Powers $(T^m)^{-1} = T^{-m}$ for All $m \in \mathbb{Z}$:**
   First consider $k \ge 0$ by induction on $k$:
   - For $k = 0$, $(T^0)^{-1} = I_V^{-1} = I_V = T^0 = T^{-0}$.
   - Suppose $T^k$ is invertible with $(T^k)^{-1} = T^{-k} = (T^{-1})^k$ for some $k \ge 0$. Because $T^{k+1} = T T^k$ is the composition of two invertible operators, the [[Proof of Invertibility of Products of Operators|invertibility of products of operators]] guarantees that $T^{k+1}$ is invertible with inverse:
$$
\begin{gather}
(T^{k+1})^{-1} = (T T^k)^{-1} = (T^k)^{-1} T^{-1} = (T^{-1})^k T^{-1} = (T^{-1})^{k+1} = T^{-(k+1)}, \tag{3}
\end{gather}
$$
     where $(T^{-1})^k T^{-1} = (T^{-1})^{k+1}$ follows from part 1 applied to $T^{-1}$.
   - If $m = -k < 0$ ($k \ge 1$), then step 3 gives $(T^k)^{-1} = T^{-k} = T^m$, so the [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|double-inverse law]] ($((T^k)^{-1})^{-1} = T^k$) yields $(T^m)^{-1} = ((T^k)^{-1})^{-1} = T^k = T^{-m}$.
   Hence $(T^m)^{-1} = T^{-m}$ holds for all $m \in \mathbb{Z}$.

2. **Commutation of $T$ and $T^{-1}$, and Product Law $T^m T^n = T^{m+n}$ for All $m, n \in \mathbb{Z}$:**
   Note that for all integers $r, s \ge 0$, $T^r (T^{-1})^s = (T^{-1})^s T^r$: indeed, $T T^{-1} = I_V = T^{-1} T$; by induction on $r \ge 0$, $T^r T^{-1} = T^{-1} T^r$ (since $T^{r+1} T^{-1} = T(T^r T^{-1}) = T T^{-1} T^r = T^{-1} T^{r+1}$), and by induction on $s \ge 0$, $T^r (T^{-1})^s = (T^{-1})^s T^r$. Moreover, for any $r \ge 1$ and $s \ge 1$:
   - If $r \ge s$, part 1 applied to $T$ gives $T^r (T^{-1})^s = (T^{r-s} T^s)(T^s)^{-1} = T^{r-s} I_V = T^{r-s}$.
   - If $r < s$, part 1 applied to $T^{-1}$ gives $T^r (T^{-1})^s = T^r (T^r)^{-1} (T^{-1})^{s-r} = I_V (T^{-1})^{s-r} = T^{-(s-r)} = T^{r-s}$.
   Now verify $T^m T^n = T^{m+n}$ across all four sign combinations:
   - If $m \ge 0$ and $n \ge 0$, part 1 applies directly.
   - If $m < 0$ and $n < 0$, write $m = -r$ and $n = -s$ with $r, s \ge 1$; part 1 applied to $T^{-1}$ gives $T^{-r} T^{-s} = (T^{-1})^r (T^{-1})^s = (T^{-1})^{r+s} = T^{-(r+s)} = T^{m+n}$.
   - If $m \ge 0$ and $n = -s < 0$ ($s \ge 1$), the formula $T^m (T^{-1})^s = T^{m-s}$ proved above (together with $m = 0 \implies I_V T^{-s} = T^{-s}$) gives $T^m T^n = T^{m+n}$.
   - If $m = -r < 0$ and $n \ge 0$ ($r \ge 1$), commutation $T^{-r} T^n = (T^{-1})^r T^n = T^n (T^{-1})^r = T^{n-r} = T^{m+n}$ completes the case check.
   Thus $T^m T^n = T^{m+n}$ holds for all $m, n \in \mathbb{Z}$.

3. **Power-of-Power Law $(T^m)^n = T^{mn}$ for All $m, n \in \mathbb{Z}$:**
   Fix $m \in \mathbb{Z}$.
   - For $n \ge 0$, induction on $n$ identical to step 2 (using the product law $T^m T^{mn} = T^{m+mn}$ proved above) gives $(T^m)^n = T^{mn}$.
   - For $n = -k < 0$ ($k \ge 1$), using the definition of negative powers, step 3 (namely $(T^m)^{-1} = T^{-m}$), and the nonnegative case for $(-m, k)$ gives:
$$
\begin{gather}
(T^m)^n = \big((T^m)^{-1}\big)^k = (T^{-m})^k = T^{(-m)k} = T^{mn}. \tag{4}
\end{gather}
$$
   Step 4 completes the proof for all $m, n \in \mathbb{Z}$.
$$\textbf{Q.E.D.}$$