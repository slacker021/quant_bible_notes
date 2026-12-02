---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $m \in \mathbb{N}$ be a positive integer, and let $V_1, \dots, V_m$ be subspaces of $V$. Define their sum by:
$$
\begin{gather}
S := V_1 + \cdots + V_m = \{v_1 + \cdots + v_m : v_k \in V_k \text{ for } k = 1, \dots, m\} \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]), $m = 2$, and $V_1 = V_2 = \mathbb{F}$ yields $S = \mathbb{F}$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Subspace Verification
The three conditions of [[Proof of the Subspace Criterion]] are verified for $S$:

1. **Additive Identity:** Because each $V_k$ ($k \in \{1, \dots, m\}$) is a subspace of $V$, [[Proof of the Subspace Criterion]] guarantees $0_V \in V_k$. Setting $v_k := 0_V \in V_k$ for each $k$ gives $0_V = 0_V + \cdots + 0_V \in S$.
2. **Closure under Addition:** Let $u, w \in S$ be arbitrary. By step 1, there exist vectors $u_k, w_k \in V_k$ ($k = 1, \dots, m$) such that $u = u_1 + \cdots + u_m$ and $w = w_1 + \cdots + w_m$. By commutativity and associativity of vector addition in $V$:
$$
\begin{gather}
u + w = (u_1 + \cdots + u_m) + (w_1 + \cdots + w_m) = (u_1 + w_1) + \cdots + (u_m + w_m) \tag{2}
\end{gather}
$$
Because each $V_k$ is a subspace of $V$, [[Proof of the Subspace Criterion]] implies $u_k + w_k \in V_k$ for every $k \in \{1, \dots, m\}$. By step 1 and step 2, $u + w \in S$.
3. **Closure under Scalar Multiplication:** Let $a \in \mathbb{F}$ and $u \in S$ be arbitrary, and write $u = u_1 + \cdots + u_m$ with $u_k \in V_k$ ($k = 1, \dots, m$). Repeated application of vector distributivity in $V$ yields:
$$
\begin{gather}
au = a(u_1 + \cdots + u_m) = au_1 + \cdots + au_m \tag{3}
\end{gather}
$$
Because each $V_k$ is a subspace of $V$, [[Proof of the Subspace Criterion]] implies $au_k \in V_k$ for every $k \in \{1, \dots, m\}$. By step 1 and step 3, $au \in S$.

By [[Proof of the Subspace Criterion]], $S = V_1 + \cdots + V_m$ is a subspace of $V$.

---
# Containment of Each Summand
Fix an arbitrary index $j \in \{1, \dots, m\}$ and an arbitrary vector $v \in V_j$. Define $v_j := v \in V_j$ and $v_k := 0_V$ for every $k \in \{1, \dots, m\} \setminus \{j\}$. Because each $V_k$ is a subspace of $V$, [[Proof of the Subspace Criterion]] gives $v_k = 0_V \in V_k$ for every $k \neq j$. Repeated application of the additive identity property in $V$ yields:
$$
\begin{gather}
v = v_1 + \cdots + v_m \in S \tag{4}
\end{gather}
$$
Because $v \in V_j$ and $j \in \{1, \dots, m\}$ were arbitrary, step 4 establishes $V_j \subseteq S$ for every $j \in \{1, \dots, m\}$.

### Minimality Among Containing Subspaces
Let $W$ be any subspace of $V$ satisfying $V_k \subseteq W$ for every $k \in \{1, \dots, m\}$. Consider the inductive statement $P(r)$ for $r \in \mathbb{N}$ asserting that for every family of $r$ subspaces $U_1, \dots, U_r$ of $V$ with $U_k \subseteq W$ for $1 \le k \le r$, the sum $U_1 + \cdots + U_r$ is contained in $W$.

- **Base Case ($r = 1$):** When $r = 1$, $U_1 \subseteq W$ holds directly by hypothesis.
- **Inductive Step:** Fix $r \in \mathbb{N}$ and assume $P(r)$ holds. Let $U_1, \dots, U_r, U_{r+1}$ be subspaces of $V$ each contained in $W$, and let $x \in U_1 + \cdots + U_{r+1}$ be arbitrary. By step 1, there exist vectors $u_k \in U_k$ ($1 \le k \le r + 1$) such that:
$$
\begin{gather}
x = (u_1 + \cdots + u_r) + u_{r+1} \tag{5}
\end{gather}
$$
Here $u_1 + \cdots + u_r \in U_1 + \cdots + U_r \subseteq W$ by the inductive hypothesis $P(r)$, while $u_{r+1} \in U_{r+1} \subseteq W$ by hypothesis. Because $W$ is a subspace of $V$, [[Proof of the Subspace Criterion]] guarantees closure under addition in $W$, so step 5 gives $x \in W$. Thus $U_1 + \cdots + U_{r+1} \subseteq W$, establishing $P(r + 1)$.

By [[Proof that Induction Works]], $P(r)$ holds for every $r \in \mathbb{N}$. Specializing to $r = m$ and $U_k = V_k$ yields $S = V_1 + \cdots + V_m \subseteq W$. Because $S$ is a subspace of $V$ containing $V_1, \dots, V_m$ and is contained in every subspace $W$ of $V$ that contains $V_1, \dots, V_m$, $V_1 + \cdots + V_m$ is the smallest subspace of $V$ containing $V_1, \dots, V_m$.
$$\textbf{Q.E.D.}$$