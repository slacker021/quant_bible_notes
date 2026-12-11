---
dg-publish: true
---
The [[Proof of Vector Space Structure of Function Spaces|vector space structure of function spaces]] demonstrates that set $\mathbb{R}^{\mathbb{R}}$ of all real-valued functions $f : \mathbb{R} \to \mathbb{R}$ is a vector space over $\mathbb{R}$ under pointwise addition and pointwise scalar multiplication, with unique additive identity the zero function $0_{\mathbb{R}^{\mathbb{R}}}(x) := 0$ for all $x \in \mathbb{R}$ and additive inverse $(-f)(x) := -f(x)$. Define the subsets of even and odd functions on $\mathbb{R}$ by:
$$
\begin{align}
V_e &:= \{f \in \mathbb{R}^{\mathbb{R}} : f(-x) = f(x) \text{ for all } x \in \mathbb{R}\} \tag{1} \\[2mm]
V_o &:= \{f \in \mathbb{R}^{\mathbb{R}} : f(-x) = -f(x) \text{ for all } x \in \mathbb{R}\} \tag{2}
\end{align}
$$
The non-constant functions $x \mapsto x^2$ and $x \mapsto x$ belong to $V_e$ and $V_o$, respectively, confirming that both subsets are non-empty and non-degenerate in $\mathbb{R}^{\mathbb{R}}$.

---
# Proposition 1
The three conditions of the [[Proof of the Subspace Criterion|subspace criterion]] are verified for $V_e$ (step 1) and $V_o$ (step 2) inside $\mathbb{R}^{\mathbb{R}}$.

### Verification for $V_e$
1. **Additive Identity:** For every $x \in \mathbb{R}$, $0_{\mathbb{R}^{\mathbb{R}}}(-x) = 0 = 0_{\mathbb{R}^{\mathbb{R}}}(x)$, so $0_{\mathbb{R}^{\mathbb{R}}} \in V_e$.
2. **Closure under Addition:** Let $f, g \in V_e$ be arbitrary. For every $x \in \mathbb{R}$, pointwise addition and step 1 give:
$$
\begin{gather}
(f + g)(-x) = f(-x) + g(-x) = f(x) + g(x) = (f + g)(x) \tag{3}
\end{gather}
$$
Step 3 implies $f + g \in V_e$.
3. **Closure under Scalar Multiplication:** Let $a \in \mathbb{R}$ and $f \in V_e$ be arbitrary. For every $x \in \mathbb{R}$, pointwise scalar multiplication and step 1 give:
$$
\begin{gather}
(af)(-x) = a f(-x) = a f(x) = (af)(x) \tag{4}
\end{gather}
$$
Step 4 implies $af \in V_e$.

Thus, $V_e$ is a subspace of $\mathbb{R}^{\mathbb{R}}$.

### Verification for $V_o$
1. **Additive Identity:** For every $x \in \mathbb{R}$, $0_{\mathbb{R}^{\mathbb{R}}}(-x) = 0 = -0 = -0_{\mathbb{R}^{\mathbb{R}}}(x)$, so $0_{\mathbb{R}^{\mathbb{R}}} \in V_o$.
2. **Closure under Addition:** Let $f, g \in V_o$ be arbitrary. For every $x \in \mathbb{R}$, pointwise addition and step 2 give:
$$
\begin{gather}
(f + g)(-x) = f(-x) + g(-x) = (-f(x)) + (-g(x)) = -(f(x) + g(x)) = -(f + g)(x) \tag{5}
\end{gather}
$$
Step 5 implies $f + g \in V_o$.
3. **Closure under Scalar Multiplication:** Let $a \in \mathbb{R}$ and $f \in V_o$ be arbitrary. For every $x \in \mathbb{R}$, pointwise scalar multiplication and step 2 give:
$$
\begin{gather}
(af)(-x) = a f(-x) = a(-f(x)) = -(af(x)) = -(af)(x) \tag{6}
\end{gather}
$$
Step 6 implies $af \in V_o$.

Hence, $V_o$ is a subspace of $\mathbb{R}^{\mathbb{R}}$.

---
# Proposition 2
By Proposition 1, $V_e$ and $V_o$ are subspaces of $\mathbb{R}^{\mathbb{R}}$.

### Sum Decomposition $\mathbb{R}^{\mathbb{R}} = V_e + V_o$
Because $V_e \subseteq \mathbb{R}^{\mathbb{R}}$ and $V_o \subseteq \mathbb{R}^{\mathbb{R}}$, [[Proof that Sum of Subspaces is the Smallest Containing Subspace|it follows that]] $V_e + V_o \subseteq \mathbb{R}^{\mathbb{R}}$.

For the reverse inclusion, let $f \in \mathbb{R}^{\mathbb{R}}$ be arbitrary. Because $2 := 1 + 1 \neq 0$ in $\mathbb{R}$, its multiplicative inverse $2^{-1} = \frac{1}{2} \in \mathbb{R}$ exists, allowing the definition of two functions $f_e, f_o : \mathbb{R} \to \mathbb{R}$ for every $x \in \mathbb{R}$ by:
$$
\begin{gather}
f_e(x) := \frac{f(x) + f(-x)}{2}, \qquad f_o(x) := \frac{f(x) - f(-x)}{2} \tag{7}
\end{gather}
$$
For every $x \in \mathbb{R}$, evaluating step 7 at $-x$ and using $-(-x) = x$ in $\mathbb{R}$ yields:
$$
\begin{align}
f_e(-x) &= \frac{f(-x) + f(x)}{2} = \frac{f(x) + f(-x)}{2} = f_e(x) \\[2mm]
f_o(-x) &= \frac{f(-x) - f(x)}{2} = -\frac{f(x) - f(-x)}{2} = -f_o(x) \tag{8}
\end{align}
$$
Step 8 confirms $f_e \in V_e$ and $f_o \in V_o$. Moreover, adding the two components of step 7 at every $x \in \mathbb{R}$ and canceling the nonzero factor $2 = 1 + 1 \neq 0$ yields:
$$
\begin{gather}
(f_e + f_o)(x) = \frac{f(x) + f(-x)}{2} + \frac{f(x) - f(-x)}{2} = \frac{2 f(x)}{2} = f(x) \tag{9}
\end{gather}
$$
Because step 9 holds for all $x \in \mathbb{R}$, $f = f_e + f_o \in V_e + V_o$. Thus $\mathbb{R}^{\mathbb{R}} \subseteq V_e + V_o$, whence $\mathbb{R}^{\mathbb{R}} = V_e + V_o$.

### Trivial Intersection $V_e \cap V_o = \{0_{\mathbb{R}^{\mathbb{R}}}\}$
Because $V_e$ and $V_o$ are subspaces of $\mathbb{R}^{\mathbb{R}}$, $0_{\mathbb{R}^{\mathbb{R}}} \in V_e \cap V_o$, giving $\{0_{\mathbb{R}^{\mathbb{R}}}\} \subseteq V_e \cap V_o$.

Conversely, let $f \in V_e \cap V_o$ be arbitrary. For every $x \in \mathbb{R}$, step 1 and step 2 hold simultaneously, giving $f(x) = f(-x) = -f(x)$. Adding $f(x)$ to both sides produces:
$$
\begin{gather}
2 f(x) = f(x) + f(x) = (-f(x)) + f(x) = 0 \tag{10}
\end{gather}
$$
Because $2 = 1 + 1 \neq 0$ in $\mathbb{R}$, multiplying step 10 by $2^{-1} = \frac{1}{2}$ yields $f(x) = 0 = 0_{\mathbb{R}^{\mathbb{R}}}(x)$ for every $x \in \mathbb{R}$, whence $f = 0_{\mathbb{R}^{\mathbb{R}}}$. Thus $V_e \cap V_o = \{0_{\mathbb{R}^{\mathbb{R}}}\}$.

### Direct Sum Conclusion
By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]], the equality $V_e \cap V_o = \{0_{\mathbb{R}^{\mathbb{R}}}\}$ ensures that $V_e + V_o$ is a direct sum. Combining this with $\mathbb{R}^{\mathbb{R}} = V_e + V_o$ establishes $\mathbb{R}^{\mathbb{R}} = V_e \oplus V_o$.
$$\textbf{Q.E.D.}$$