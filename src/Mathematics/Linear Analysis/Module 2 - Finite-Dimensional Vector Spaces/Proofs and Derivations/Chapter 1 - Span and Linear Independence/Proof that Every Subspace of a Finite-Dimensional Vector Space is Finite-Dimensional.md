---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $U$ be a subspace of $V$. Because $V$ is finite-dimensional, there exists a finite spanning list $w_1, \dots, w_n$ of length $n \ge 0$ in $V$ satisfying $\operatorname{span}(w_1, \dots, w_n) = V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]], spanned by $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$) and $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ (a subspace by [[Proof of the Subspace Criterion]]) supplies a non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$ and $U = \{0_V\}$)
If $V = \{0_V\}$, then because $U$ is a subspace of $V$, [[Proof of the Subspace Criterion]] gives $0_V \in U$, while $U \subseteq V = \{0_V\}$, forcing $U = \{0_V\}$. Whenever $U = \{0_V\}$ (whether $V = \{0_V\}$ or $V \neq \{0_V\}$), [[Proof that Span is the Smallest Containing Subspace]] yields $U = \{0_V\} = \operatorname{span}(())$. Because the empty list $()$ has length $0$ and spans $U$, $U$ is finite-dimensional.

---
### General Case ($U \neq \{0_V\}$)
Assume now that $U \neq \{0_V\}$. In particular, $V \neq \{0_V\}$, so the spanning list $w_1, \dots, w_n$ of $V$ cannot be empty (otherwise $V = \operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace]]), requiring $n \ge 1$.

Note that because $U$ is a subspace of $V$, its addition, scalar multiplication, and additive identity $0_V$ coincide with the restrictions of those on $V$; consequently, a finite list $v_1, \dots, v_m$ in $U$ has the identical span and linear independence status in $U$ and in $V$, with $\operatorname{span}(v_1, \dots, v_m) \subseteq U$ by [[Proof that Span is the Smallest Containing Subspace]].

Assume for the sake of contradiction that $U$ is not finite-dimensional, so no finite list of vectors in $U$ spans $U$. Define the subset $E \subseteq \mathbb{N}$ of positive integers $m \in \mathbb{N}$ for which there exists a linearly independent list $v_1, \dots, v_m$ of length $m$ in $U$:

- **Base Case ($m = 1$):** Because $U \neq \{0_V\}$ and $0_V \in U$ ([[Proof of the Subspace Criterion]]), there exists a vector $v_1 \in U \setminus \{0_V\}$. By Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]], the length-$1$ list $(v_1)$ is linearly independent in $U$ (and hence in $V$), placing $1 \in E$.
- **Inductive Step:** Fix $m \in E$, and let $v_1, \dots, v_m$ be a linearly independent list of length $m$ in $U$. Because $U$ is not finite-dimensional, the finite list $v_1, \dots, v_m$ cannot span $U$. Combined with $\operatorname{span}(v_1, \dots, v_m) \subseteq U$ ([[Proof that Span is the Smallest Containing Subspace]]), this forces the strict inclusion:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_m) \subsetneq U \tag{1}
\end{gather}
$$
By step 1, $U \setminus \operatorname{span}(v_1, \dots, v_m) \neq \emptyset$, allowing the choice of a vector $v_{m+1} \in U \setminus \operatorname{span}(v_1, \dots, v_m)$. By Proposition 5 of [[Proof of Elementary Characterizations of Linear Independence]], the extended list $v_1, \dots, v_m, v_{m+1}$ of length $m + 1$ in $U$ is linearly independent, placing $m + 1 \in E$.

By [[Proof that Induction Works]], $E = \mathbb{N}$. Instantiating $E = \mathbb{N}$ at $m = n + 1 \in \mathbb{N}$ yields a linearly independent list $v_1, \dots, v_{n+1}$ of length $n + 1$ in $U$, which is likewise linearly independent in $V$. Because $w_1, \dots, w_n$ spans $V$ with length $n$, [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]] forces:
$$
\begin{gather}
n + 1 \le n \tag{2}
\end{gather}
$$
Step 2 is an impossible contradiction. Therefore the assumption that $U$ is not finite-dimensional is false, proving that $U$ is finite-dimensional.
$$\textbf{Q.E.D.}$$