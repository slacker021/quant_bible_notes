---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$. By [[Proof of Uniqueness of Additive Identity and Inverses]], $V$ has a unique additive identity $0_V \in V$, and every vector $v \in V$ has a unique additive inverse $-v \in V$. Because $0_V \in V$ and $0_{\mathbb{F}}, 1_{\mathbb{F}} \in \mathbb{F}$ with $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, the domain $\mathbb{F} \times V$ is non-empty; taking $V = \mathbb{F}$ over $\mathbb{F}$ (established in [[Proof of Algebraic Properties of Fn]]) provides a non-degenerate witness satisfying all hypotheses.

---
# Proposition 1
Let $v \in V$ be arbitrary. Because $0_{\mathbb{F}} + 0_{\mathbb{F}} = 0_{\mathbb{F}}$ in $\mathbb{F}$, scalar distributivity in $V$ yields:
$$
\begin{gather}
0_{\mathbb{F}} v = (0_{\mathbb{F}} + 0_{\mathbb{F}})v = 0_{\mathbb{F}} v + 0_{\mathbb{F}} v \tag{1}
\end{gather}
$$
Let $-(0_{\mathbb{F}} v) \in V$ denote the additive inverse of $0_{\mathbb{F}} v \in V$. Adding $-(0_{\mathbb{F}} v)$ to both sides of step 1 and applying addition associativity and the additive identity axiom in $V$:
$$
\begin{align}
0_V &= 0_{\mathbb{F}} v + (-(0_{\mathbb{F}} v)) \\[2mm]
&= (0_{\mathbb{F}} v + 0_{\mathbb{F}} v) + (-(0_{\mathbb{F}} v)) \\[2mm]
&= 0_{\mathbb{F}} v + (0_{\mathbb{F}} v + (-(0_{\mathbb{F}} v))) \\[2mm]
&= 0_{\mathbb{F}} v + 0_V \\[2mm]
&= 0_{\mathbb{F}} v \tag{2}
\end{align}
$$
Because $v \in V$ is arbitrary, step 2 establishes that $0_{\mathbb{F}} v = 0_V$ for every $v \in V$.

---
# Proposition 2
Let $a \in \mathbb{F}$ be arbitrary. By the additive identity axiom $0_V + 0_V = 0_V$ and vector distributivity in $V$:
$$
\begin{gather}
a 0_V = a(0_V + 0_V) = a 0_V + a 0_V \tag{3}
\end{gather}
$$
Let $-(a 0_V) \in V$ denote the additive inverse of $a 0_V \in V$. Adding $-(a 0_V)$ to both sides of step 3 and applying addition associativity and the additive identity axiom in $V$:
$$
\begin{align}
0_V &= a 0_V + (-(a 0_V)) \\[2mm]
&= (a 0_V + a 0_V) + (-(a 0_V)) \\[2mm]
&= a 0_V + (a 0_V + (-(a 0_V))) \\[2mm]
&= a 0_V + 0_V \\[2mm]
&= a 0_V \tag{4}
\end{align}
$$
Because $a \in \mathbb{F}$ is arbitrary, step 4 establishes that $a 0_V = 0_V$ for every $a \in \mathbb{F}$.

---
# Proposition 3
Let $v \in V$ be arbitrary. Applying the multiplicative identity axiom $1_{\mathbb{F}} v = v$, scalar distributivity in $V$, the scalar inverse identity $1_{\mathbb{F}} + (-1_{\mathbb{F}}) = 0_{\mathbb{F}}$ in $\mathbb{F}$, and Proposition 1:
$$
\begin{align}
v + (-1_{\mathbb{F}})v &= 1_{\mathbb{F}} v + (-1_{\mathbb{F}})v \\[2mm]
&= (1_{\mathbb{F}} + (-1_{\mathbb{F}}))v \\[2mm]
&= 0_{\mathbb{F}} v \\[2mm]
&= 0_V \tag{5}
\end{align}
$$
Step 5 shows that $(-1_{\mathbb{F}})v \in V$ satisfies the defining equation for an additive inverse of $v$. By uniqueness of the additive inverse in [[Proof of Uniqueness of Additive Identity and Inverses]], $(-1_{\mathbb{F}})v = -v$ for every $v \in V$.

---
# Proposition 4
Let $v \in V$ be arbitrary. Applying commutativity of vector addition and the defining property of $-v \in V$:
$$
\begin{gather}
(-v) + v = v + (-v) = 0_V \tag{6}
\end{gather}
$$
Step 6 shows that $v \in V$ is an additive inverse of $-v$. By uniqueness of the additive inverse in [[Proof of Uniqueness of Additive Identity and Inverses]], $-(-v) = v$ for every $v \in V$.

---
# Proposition 5
Let $a \in \mathbb{F}$ and $v \in V$ satisfy $av = 0_V$. Under the law of excluded middle, either $a = 0_{\mathbb{F}}$ or $a \neq 0_{\mathbb{F}}$. If $a = 0_{\mathbb{F}}$, the disjunction holds immediately.

Suppose instead that $a \neq 0_{\mathbb{F}}$. By the multiplicative inverse axiom in $\mathbb{F}$, there exists a scalar $a^{-1} \in \mathbb{F}$ such that $a^{-1} a = 1_{\mathbb{F}}$. Applying the multiplicative identity axiom, scalar associativity in $V$, the hypothesis $av = 0_V$, and Proposition 2:
$$
\begin{align}
v &= 1_{\mathbb{F}} v \\[2mm]
&= (a^{-1} a)v \\[2mm]
&= a^{-1}(av) \\[2mm]
&= a^{-1} 0_V \\[2mm]
&= 0_V \tag{7}
\end{align}
$$
Hence, whenever $av = 0_V$, either $a = 0_{\mathbb{F}}$ or $v = 0_V$.
$$\textbf{Q.E.D.}$$