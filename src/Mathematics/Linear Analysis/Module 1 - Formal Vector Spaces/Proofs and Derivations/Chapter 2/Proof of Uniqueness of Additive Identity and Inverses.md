---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$. By the additive identity axiom, $V$ contains at least one additive identity $0_V \in V$, ensuring that $V$ is non-empty. In particular, taking $V = \mathbb{F}$ over $\mathbb{F}$ (verified in [[Proof of Algebraic Properties of Fn]], where $0_V = 0_{\mathbb{F}}$ and $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$) supplies a non-degenerate witness satisfying all vector space axioms simultaneously.

---
# Proposition 1
Suppose $0_V, 0_V' \in V$ are both additive identities of $V$, so that $v + 0_V = v$ and $v + 0_V' = v$ hold for every $v \in V$. Applying the additive identity property of $0_V$ with $v = 0_V'$, commutativity of vector addition in $V$, and the additive identity property of $0_V'$ with $v = 0_V$:
$$
\begin{gather}
0_V' = 0_V' + 0_V = 0_V + 0_V' = 0_V \tag{1}
\end{gather}
$$
Step 1 yields $0_V' = 0_V$, proving that $V$ possesses a unique additive identity, hereafter denoted $0_V$.

---
# Proposition 2
Let $v \in V$ be arbitrary, and suppose $w, w' \in V$ are both additive inverses of $v$, so that $v + w = 0_V$ and $v + w' = 0_V$. By commutativity of vector addition in $V$, $w + v = v + w = 0_V$. Invoking the additive identity axiom for $0_V$ (established as unique in Proposition 1), substituting $0_V = v + w'$, applying associativity of vector addition, substituting $w + v = 0_V$, and applying commutativity together with the additive identity axiom:
$$
\begin{align}
w &= w + 0_V \\[2mm]
&= w + (v + w') \\[2mm]
&= (w + v) + w' \\[2mm]
&= 0_V + w' \\[2mm]
&= w' + 0_V \\[2mm]
&= w' \tag{2}
\end{align}
$$
Step 2 establishes that $w = w'$. Because $v \in V$ is arbitrary, every element of $V$ has a unique additive inverse in $V$, justifying the notation $-v$ for the additive inverse of $v$.
$$\textbf{Q.E.D.}$$