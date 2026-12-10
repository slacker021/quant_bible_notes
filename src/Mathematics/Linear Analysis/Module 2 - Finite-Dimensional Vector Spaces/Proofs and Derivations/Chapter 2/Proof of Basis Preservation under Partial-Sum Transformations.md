---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \in \mathbb{N}$ be a positive integer ($m \ge 1$), and let $v_1, \dots, v_m$ be a list of vectors in $V$. Define the partial-sum list $w_1, \dots, w_m$ in $V$ by $w_k := v_1 + \cdots + v_k$ for each $k \in \{1, \dots, m\}$ (equivalently $w_1 := v_1$ and $w_k := w_{k-1} + v_k$ for $2 \le k \le m$). Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over $\mathbb{F}$]] with $m = 2$, $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ gives $w_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$ and $w_2 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$—both bases of $\mathbb{F}^2$—supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($m = 1$)
When $m = 1$, $w_1 = v_1$ identically, so the two length-$1$ lists coincide. Consequently, $v_1$ is a basis of $V$ if and only if $w_1$ is a basis of $V$. (In particular, if $V = \{0_V\}$, then $v_1 = w_1 = 0_V$ is [[Proof of Elementary Characterizations of Linear Independence|linearly dependent]], so neither list is a basis of $V$.)

---
### General Case ($m \ge 2$)
Assume now that $m \ge 2$. By [[Proof of Invariance of Span and Linear Independence under Partial-Sum Transformations|invariance of span and linear independence under partial-sum transformations]]:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_m) = \operatorname{span}(w_1, \dots, w_m) \tag{1} \\[2mm]
v_1, \dots, v_m \text{ is linearly independent} \iff w_1, \dots, w_m \text{ is linearly independent} \tag{2}
\end{gather}
$$
- If $v_1, \dots, v_m$ is a basis of $V$, then by definition $\operatorname{span}(v_1, \dots, v_m) = V$ and $v_1, \dots, v_m$ is linearly independent. Step 1 yields $\operatorname{span}(w_1, \dots, w_m) = V$, and step 2 yields linear independence of $w_1, \dots, w_m$, proving that $w_1, \dots, w_m$ is a basis of $V$.
- Conversely, if $w_1, \dots, w_m$ is a basis of $V$, then $\operatorname{span}(w_1, \dots, w_m) = V$ and $w_1, \dots, w_m$ is linearly independent. Step 1 yields $\operatorname{span}(v_1, \dots, v_m) = V$, and step 2 yields linear independence of $v_1, \dots, v_m$, proving that $v_1, \dots, v_m$ is a basis of $V$.

Therefore $v_1, \dots, v_m$ is a basis of $V$ if and only if $w_1, \dots, w_m$ is a basis of $V$.
$$\textbf{Q.E.D.}$$
