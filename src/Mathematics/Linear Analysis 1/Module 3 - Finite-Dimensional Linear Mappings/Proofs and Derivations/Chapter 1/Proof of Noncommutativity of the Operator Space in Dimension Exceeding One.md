---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $\dim V > 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (a [[Proof of Algebraic Properties of Fn|vector space]] with $\dim \mathbb{F}^2 = 2 > 1$) with $S(x_1, x_2) := (x_2, 0_{\mathbb{F}})$ and $T(x_1, x_2) := (x_1, x_1)$ in $\mathcal{L}(\mathbb{F}^2)$—for which $(ST)(1_{\mathbb{F}}, 0_{\mathbb{F}}) = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq (0_{\mathbb{F}}, 0_{\mathbb{F}}) = (TS)(1_{\mathbb{F}}, 0_{\mathbb{F}})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Basis Selection
Because $V$ is finite-dimensional with $\dim V > 1$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]] and [[Proof of Invariance of Basis Length|any two bases have the same length]], guaranteeing the existence of a basis $v_1, \dots, v_n$ of $V$ of length $n = \dim V \ge 2$.

By [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]] applied to the length-$1$ sublist $(v_1)$ of the linearly independent list $v_1, \dots, v_n$, the first basis vector is nonzero:
$$
\begin{gather}
v_1 \neq 0_V \tag{1}
\end{gather}
$$

---
### Construction of Noncommuting Operators
By the [[Proof of the Linear Map Lemma|linear map lemma]] applied to the basis $v_1, \dots, v_n$ of $V$, there exist unique linear operators $S, T \in \mathcal{L}(V)$ specified on the basis by:
$$
\begin{gather}
S v_1 := 0_V, \qquad S v_2 := v_1, \qquad S v_k := 0_V \quad (3 \le k \le n \text{ when } n \ge 3) \tag{2} \\[2mm]
T v_1 := v_2, \qquad T v_k := 0_V \quad (2 \le k \le n) \tag{3}
\end{gather}
$$
By the [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]], both $ST$ and $TS$ belong to $\mathcal{L}(V)$. Evaluating $ST$ and $TS$ at $v_1$ using step 2, step 3, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] ($T(0_V) = 0_V$) yields:
$$
\begin{gather}
(ST)(v_1) = S(T v_1) = S(v_2) = v_1 \tag{4} \\[2mm]
(TS)(v_1) = T(S v_1) = T(0_V) = 0_V \tag{5}
\end{gather}
$$
Combining step 1, step 4, and step 5 yields $(ST)(v_1) = v_1 \neq 0_V = (TS)(v_1)$. By the [[Chapter 4 - Functions and Cardinality|criterion for function equality]], $ST \neq TS$.
$$\textbf{Q.E.D.}$$
