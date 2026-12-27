---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m$ and $n$ be positive integers satisfying $n > m$, and let $A_{j, k} \in \mathbb{F}$ for $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$ be arbitrary scalars forming the homogeneous system of $m$ linear equations in $n$ variables $x_1, \dots, x_n \in \mathbb{F}$:
$$
\begin{gather}
\sum_{k=1}^n A_{j, k} x_k = 0_{\mathbb{F}} \qquad \text{for every } j \in \{1, \dots, m\} \tag{1}
\end{gather}
$$
Taking $m = 1$, $n = 2$, and $A_{1, 1} = A_{1, 2} = 1_{\mathbb{F}}$ over $\mathbb{F}$—for which $(1_{\mathbb{F}}, -1_{\mathbb{F}}) \in \mathbb{F}^2 \setminus \{0_{\mathbb{F}^2}\}$ satisfies $1_{\mathbb{F}} \cdot 1_{\mathbb{F}} + 1_{\mathbb{F}} \cdot (-1_{\mathbb{F}}) = 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($A_{j, k} = 0_{\mathbb{F}}$ for all $j, k$)
If $A_{j, k} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, then setting $x_1 := 1_{\mathbb{F}}$ and $x_k := 0_{\mathbb{F}}$ for $2 \le k \le n$ yields $(x_1, \dots, x_n) \neq 0_{\mathbb{F}^n}$ (because $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$) satisfying $\sum_{k=1}^n 0_{\mathbb{F}} \cdot x_k = 0_{\mathbb{F}}$ for every $j \in \{1, \dots, m\}$.

---
### Linear-Map Formulation and Existence of Nontrivial Solutions
Define a function $T : \mathbb{F}^n \to \mathbb{F}^m$ by:
$$
\begin{gather}
T(x_1, \dots, x_n) := \left(\sum_{k=1}^n A_{1, k} x_k, \dots, \sum_{k=1}^n A_{m, k} x_k\right) \tag{2}
\end{gather}
$$
for all $(x_1, \dots, x_n) \in \mathbb{F}^n$. For arbitrary $x = (x_1, \dots, x_n), y = (y_1, \dots, y_n) \in \mathbb{F}^n$ and $\lambda \in \mathbb{F}$, [[Proof of Algebraic Properties of Fn|coordinatewise operations]] in $\mathbb{F}^n$ and $\mathbb{F}^m$ together with distributivity, commutativity, and associativity in $\mathbb{F}$ give:
$$
\begin{align}
T(x + y) &= \left(\sum_{k=1}^n A_{1, k}(x_k + y_k), \dots, \sum_{k=1}^n A_{m, k}(x_k + y_k)\right) \\[2mm]
&= \left(\sum_{k=1}^n A_{1, k} x_k + \sum_{k=1}^n A_{1, k} y_k, \dots, \sum_{k=1}^n A_{m, k} x_k + \sum_{k=1}^n A_{m, k} y_k\right) = Tx + Ty \tag{3} \\[3.5mm]
T(\lambda x) &= \left(\sum_{k=1}^n A_{1, k}(\lambda x_k), \dots, \sum_{k=1}^n A_{m, k}(\lambda x_k)\right) \\[2mm]
&= \left(\lambda \sum_{k=1}^n A_{1, k} x_k, \dots, \lambda \sum_{k=1}^n A_{m, k} x_k\right) = \lambda(Tx) \tag{4}
\end{align}
$$
Step 3 and step 4 establish that $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Comparing step 1 and step 2 shows that a tuple $(x_1, \dots, x_n) \in \mathbb{F}^n$ is a solution of the homogeneous system in step 1 if and only if $T(x_1, \dots, x_n) = (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}}) = 0_{\mathbb{F}^m}$, that is, if and only if $(x_1, \dots, x_n)$ lies in the [[Chapter 2 - Null Spaces and Ranges|null space]] $\operatorname{null} T$.

Because the [[Chapter 2 - Bases|standard bases]] of $\mathbb{F}^n$ and $\mathbb{F}^m$ have lengths $n$ and $m$ respectively, [[Proof of Invariance of Basis Length|invariance of basis length]] gives $\dim \mathbb{F}^n = n > m = \dim \mathbb{F}^m$. Since $\dim \mathbb{F}^n > \dim \mathbb{F}^m$, [[Proof of Non-Injectivity of Linear Maps to Lower-Dimensional Spaces|no linear map from a higher-dimensional space to a lower-dimensional space is injective]], so $T$ is not injective. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\operatorname{null} T \neq \{0_{\mathbb{F}^n}\}$. Because [[Proof that the Null Space Is a Subspace|the null space is a subspace]] (and hence $0_{\mathbb{F}^n} \in \operatorname{null} T$), there exists at least one vector $(x_1, \dots, x_n) \in \operatorname{null} T \setminus \{0_{\mathbb{F}^n}\}$, providing a nonzero solution to the homogeneous system in step 1.
$$\textbf{Q.E.D.}$$