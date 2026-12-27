---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m$ and $n$ be positive integers satisfying $n < m$, and let $A_{j, k} \in \mathbb{F}$ for $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$ be arbitrary scalars forming the linear system of $m$ equations in $n$ variables $x_1, \dots, x_n \in \mathbb{F}$ parameterized by $(c_1, \dots, c_m) \in \mathbb{F}^m$:
$$
\begin{gather}
\sum_{k=1}^n A_{j, k} x_k = c_j \qquad \text{for every } j \in \{1, \dots, m\} \tag{1}
\end{gather}
$$
Taking $m = 2$, $n = 1$, $A_{1, 1} = 1_{\mathbb{F}}$, $A_{2, 1} = 0_{\mathbb{F}}$, and $(c_1, c_2) = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where the second equation reads $0_{\mathbb{F}} \cdot x_1 = 1_{\mathbb{F}}$ and admits no solution—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($A_{j, k} = 0_{\mathbb{F}}$ for all $j, k$)
If $A_{j, k} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, then setting $c_1 := 1_{\mathbb{F}}$ and $c_j := 0_{\mathbb{F}}$ for $2 \le j \le m$ yields $(c_1, \dots, c_m) \in \mathbb{F}^m$ for which the first equation $\sum_{k=1}^n 0_{\mathbb{F}} \cdot x_k = 1_{\mathbb{F}}$ fails for every $(x_1, \dots, x_n) \in \mathbb{F}^n$.

---
### Linear-Map Formulation and Existence of an Inconsistent Right-Hand Side
Define a function $T : \mathbb{F}^n \to \mathbb{F}^m$ by:
$$
\begin{gather}
T(x_1, \dots, x_n) := \left(\sum_{k=1}^n A_{1, k} x_k, \dots, \sum_{k=1}^n A_{m, k} x_k\right) \tag{2}
\end{gather}
$$
for all $(x_1, \dots, x_n) \in \mathbb{F}^n$. For arbitrary $x = (x_1, \dots, x_n), y = (y_1, \dots, y_n) \in \mathbb{F}^n$ and $\lambda \in \mathbb{F}$, [[Proof of Algebraic Properties of Fn|coordinatewise operations]] in $\mathbb{F}^n$ and $\mathbb{F}^m$ together with field distributivity, commutativity, and associativity in $\mathbb{F}$ give:
$$
\begin{align}
T(x + y) &= \left(\sum_{k=1}^n A_{1, k}(x_k + y_k), \dots, \sum_{k=1}^n A_{m, k}(x_k + y_k)\right) \\[2mm]
&= \left(\sum_{k=1}^n A_{1, k} x_k + \sum_{k=1}^n A_{1, k} y_k, \dots, \sum_{k=1}^n A_{m, k} x_k + \sum_{k=1}^n A_{m, k} y_k\right) = Tx + Ty \tag{3} \\[3.5mm]
T(\lambda x) &= \left(\sum_{k=1}^n A_{1, k}(\lambda x_k), \dots, \sum_{k=1}^n A_{m, k}(\lambda x_k)\right) \\[2mm]
&= \left(\lambda \sum_{k=1}^n A_{1, k} x_k, \dots, \lambda \sum_{k=1}^n A_{m, k} x_k\right) = \lambda(Tx) \tag{4}
\end{align}
$$
Step 3 and step 4 establish that $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Comparing step 1 and step 2 shows that for any $(c_1, \dots, c_m) \in \mathbb{F}^m$, the system in step 1 admits a solution $(x_1, \dots, x_n) \in \mathbb{F}^n$ if and only if $(c_1, \dots, c_m) \in \operatorname{range} T$ by definition of the [[Chapter 2 - Null Spaces and Ranges|range of a linear map]].

Because the [[Chapter 2 - Bases|standard bases]] of $\mathbb{F}^n$ and $\mathbb{F}^m$ have lengths $n$ and $m$ respectively, both spaces are finite-dimensional, and [[Proof of Invariance of Basis Length|invariance of basis length]] (with the [[Chapter 3 - Dimension|definition of dimension]]) gives $\dim \mathbb{F}^n = n < m = \dim \mathbb{F}^m$. [[Proof of Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces|Non-surjectivity of linear maps to higher-dimensional spaces]] ensures that $T$ is not surjective, so $\operatorname{range} T \subsetneq \mathbb{F}^m$ by the [[Chapter 2 - Null Spaces and Ranges|range characterization of surjectivity]]. Hence there exists at least one vector $(c_1, \dots, c_m) \in \mathbb{F}^m \setminus \operatorname{range} T$. Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $0_{\mathbb{F}^m} = T(0_{\mathbb{F}^n}) \in \operatorname{range} T$, necessarily $(c_1, \dots, c_m) \neq 0_{\mathbb{F}^m}$ (so the resulting system is inhomogeneous) and the system in step 1 admits no solution in $\mathbb{F}^n$.
$$\textbf{Q.E.D.}$$