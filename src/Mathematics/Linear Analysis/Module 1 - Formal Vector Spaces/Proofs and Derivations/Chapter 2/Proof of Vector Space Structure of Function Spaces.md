---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote a scalar field satisfying the field axioms established for $\mathbb{R}$ in [[Chapter 1 - Basic Properties of Real Numbers]] and for $\mathbb{C}$ in [[Proof of Algebraic and Metric Completeness of C]], with scalar additive identity $0_{\mathbb{F}}$ and scalar multiplicative identity $1_{\mathbb{F}}$. Let $S$ be a non-empty set ($S \neq \emptyset$, witnessed by an element $s_0 \in S$), and let $V$ be a vector space over $\mathbb{F}$ with additive identity $0_V \in V$. Denote by $V^S := \{ f : S \to V \}$ the set of all functions from $S$ to $V$. Because $S \neq \emptyset$ and $0_V \in V$, the constant zero function $0_{V^S} : S \to V$ defined by $0_{V^S}(x) := 0_V$ for all $x \in S$ belongs to $V^S$, ensuring $V^S \neq \emptyset$. Moreover, when $V \neq \{0_V\}$ (for example, $V = \mathbb{F}$ over $\mathbb{F}$, where $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$), choosing any nonzero vector $v_0 \in V \setminus \{0_V\}$ produces the constant function $c_{v_0} : S \to V$ given by $c_{v_0}(x) := v_0$, which satisfies $c_{v_0}(s_0) = v_0 \neq 0_V = 0_{V^S}(s_0)$ and witnesses non-degeneracy of $V^S$.

For arbitrary $f, g \in V^S$ and $\lambda \in \mathbb{F}$, pointwise addition and pointwise scalar multiplication on $V^S$ are defined for every $x \in S$ by:
$$
\begin{gather}
(f + g)(x) := f(x) + g(x) \tag{1} \\[2mm]
(\lambda f)(x) := \lambda f(x) \tag{2}
\end{gather}
$$
By the criterion for function equality, two elements $p, q \in V^S$ satisfy $p = q$ if and only if $p(x) = q(x)$ in $V$ for all $x \in S$.

##### Closure of Operations
For any $f, g \in V^S$ and each $x \in S$, the values $f(x), g(x)$ lie in $V$, so closure of vector addition in $V$ yields a unique value $f(x) + g(x) \in V$; consequently, step 1 defines a function $f + g : S \to V$, giving $f + g \in V^S$. Similarly, for any $\lambda \in \mathbb{F}$, $f \in V^S$, and each $x \in S$, closure of scalar multiplication in $V$ yields a unique value $\lambda f(x) \in V$, so step 2 defines a function $\lambda f : S \to V$, giving $\lambda f \in V^S$.

##### Verification of Vector Space Axioms
Let $f, g, h \in V^S$, $a, b, \lambda \in \mathbb{F}$, and $x \in S$ be arbitrary.

1. **Commutativity of Addition:** Applying step 1 and commutativity of addition in $V$:
$$
\begin{gather}
(f + g)(x) = f(x) + g(x) = g(x) + f(x) = (g + f)(x) \tag{3}
\end{gather}
$$
Since step 3 holds for every $x \in S$, $f + g = g + f$.

2. **Associativity of Addition and Scalar Multiplication:** Applying step 1 twice with addition associativity in $V$, and applying step 2 twice with scalar associativity in $V$:
$$
\begin{align}
((f + g) + h)(x) &= (f + g)(x) + h(x) \\[2mm]
&= (f(x) + g(x)) + h(x) \\[2mm]
&= f(x) + (g(x) + h(x)) \\[2mm]
&= f(x) + (g + h)(x) \\[2mm]
&= (f + (g + h))(x) \tag{4} \\[3.5mm]
((ab)f)(x) &= (ab)f(x) = a(bf(x)) = a(bf)(x) = (a(bf))(x) \tag{5}
\end{align}
$$
Because step 4 and step 5 hold for all $x \in S$, $(f + g) + h = f + (g + h)$ and $(ab)f = a(bf)$.

3. **Additive Identity:** Let $0_{V^S} : S \to V$ be defined by $0_{V^S}(x) := 0_V$ for all $x \in S$, so $0_{V^S} \in V^S$. Applying step 1 and the additive identity axiom in $V$:
$$
\begin{gather}
(f + 0_{V^S})(x) = f(x) + 0_{V^S}(x) = f(x) + 0_V = f(x) \tag{6}
\end{gather}
$$
Because step 6 holds for all $x \in S$, $f + 0_{V^S} = f$, establishing $0_{V^S}$ as an additive identity of $V^S$.

4. **Additive Inverse:** For $f \in V^S$, define $-f : S \to V$ by $(-f)(x) := -f(x)$ for all $x \in S$, where $-f(x) \in V$ is the additive inverse of $f(x)$ in $V$. Because each $f(x) \in V$ admits an additive inverse in $V$ (unique by [[Proof of Uniqueness of Additive Identity and Inverses]]), $-f$ is a well-defined element of $V^S$. Applying step 1 and the additive inverse axiom in $V$:
$$
\begin{gather}
(f + (-f))(x) = f(x) + (-f)(x) = f(x) + (-f(x)) = 0_V = 0_{V^S}(x) \tag{7}
\end{gather}
$$
Because step 7 holds for all $x \in S$, $f + (-f) = 0_{V^S}$.

5. **Multiplicative Identity:** Applying step 2 and the multiplicative identity axiom $1_{\mathbb{F}} v = v$ in $V$:
$$
\begin{gather}
(1_{\mathbb{F}} f)(x) = 1_{\mathbb{F}} f(x) = f(x) \tag{8}
\end{gather}
$$
Since step 8 holds for all $x \in S$, $1_{\mathbb{F}} f = f$.

6. **Distributive Properties:** Applying step 1, step 2, and both distributive axioms in $V$:
$$
\begin{align}
(\lambda(f + g))(x) &= \lambda(f + g)(x) \\[2mm]
&= \lambda(f(x) + g(x)) \\[2mm]
&= \lambda f(x) + \lambda g(x) \\[2mm]
&= (\lambda f)(x) + (\lambda g)(x) \\[2mm]
&= (\lambda f + \lambda g)(x) \tag{9} \\[3.5mm]
((a + b)f)(x) &= (a + b)f(x) \\[2mm]
&= af(x) + bf(x) \\[2mm]
&= (af)(x) + (bf)(x) \\[2mm]
&= (af + bf)(x) \tag{10}
\end{align}
$$
Because step 9 and step 10 hold for all $x \in S$, $\lambda(f + g) = \lambda f + \lambda g$ and $(a + b)f = af + bf$.

##### Specialization to $\mathbb{F}^S$ and $\mathbb{F}^\infty$
Because $\mathbb{F}$ forms a vector space over itself under field addition and multiplication (the $n = 1$ coordinate space verified in [[Proof of Algebraic Properties of Fn]]), taking $V = \mathbb{F}$ shows immediately that $\mathbb{F}^S$ is a vector space over $\mathbb{F}$ under pointwise addition and scalar multiplication, with zero function $0_{\mathbb{F}^S}(x) = 0_{\mathbb{F}}$ and additive inverse $(-f)(x) = -f(x)$. In particular, setting $S = \mathbb{N} := \{1, 2, 3, \dots\}$ identifies each infinite sequence $(x_1, x_2, \dots) \in \mathbb{F}^\infty$ with the function $x : \mathbb{N} \to \mathbb{F}$ defined by $x(k) := x_k$ for all $k \in \mathbb{N}$. Under this bijection, pointwise addition and scalar multiplication on $\mathbb{F}^{\mathbb{N}}$ coincide with termwise addition and scalar multiplication on $\mathbb{F}^\infty$, establishing that $\mathbb{F}^\infty$ is a vector space over $\mathbb{F}$ with additive identity $(0_{\mathbb{F}}, 0_{\mathbb{F}}, \dots)$.
$$\textbf{Q.E.D.}$$