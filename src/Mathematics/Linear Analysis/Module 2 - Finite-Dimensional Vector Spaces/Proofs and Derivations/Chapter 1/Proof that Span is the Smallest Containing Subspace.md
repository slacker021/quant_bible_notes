---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $v_1, \dots, v_m$ be a finite list of length $m \ge 0$ in $V$ (where $m = 0$ denotes the empty list $()$). Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with the list $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ and the ambient subspace $W = \mathbb{F}^2$ provides an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Boundary Case: The Empty List ($m = 0$)
When $m = 0$, the list is empty and its span is defined as $\operatorname{span}(()) := \{0_V\}$: 
1. **Subspace Verification:** The three conditions of [[Proof of the Subspace Criterion|subspace criterion]] hold for $\{0_V\}$: the additive identity satisfies $0_V \in \{0_V\}$; vector addition satisfies $0_V + 0_V = 0_V \in \{0_V\}$ by the additive identity axiom; and for every scalar $a \in \mathbb{F}$, Proposition 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|arithmetic properties of vector spaces]] yields $a 0_V = 0_V \in \{0_V\}$. Hence $\operatorname{span}(())$ is a subspace of $V$.
2. **Containment of Listed Vectors:** Because the empty list $()$ has length $0$ and contains no entries, the universal statement that every vector in the list lies in $\operatorname{span}(())$ holds vacuously.
3. **Minimality Among Containing Subspaces:** Let $W$ be any subspace of $V$ (containing all entries of $()$ vacuously). By [[Proof of the Subspace Criterion|subspace criterion]], $0_V \in W$, so $\operatorname{span}(()) = \{0_V\} \subseteq W$.

---
# Subspace Verification ($m \ge 1$)
Assume now that $m \ge 1$, and denote $S := \operatorname{span}(v_1, \dots, v_m)$, defined by:
$$
\begin{gather}
S := \{a_1 v_1 + \cdots + a_m v_m : a_1, \dots, a_m \in \mathbb{F}\} \tag{1}
\end{gather}
$$
The three conditions of [[Proof of the Subspace Criterion|subspace criterion]] are verified for $S$:
1. **Additive Identity:** Setting $a_1 = \cdots = a_m = 0_{\mathbb{F}} \in \mathbb{F}$ and applying Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|arithmetic properties of vector spaces]] ($0_{\mathbb{F}} v_k = 0_V$ for each $k \in \{1, \dots, m\}$) alongside repeated use of the additive identity axiom yields:
$$
\begin{gather}
0_{\mathbb{F}} v_1 + \cdots + 0_{\mathbb{F}} v_m = 0_V + \cdots + 0_V = 0_V \tag{2}
\end{gather}
$$
Step 1 and step 2 establish $0_V \in S$.
2. **Closure under Addition:** Let $u, w \in S$ be arbitrary. By step 1, there exist scalars $a_1, \dots, a_m, b_1, \dots, b_m \in \mathbb{F}$ such that $u = a_1 v_1 + \cdots + a_m v_m$ and $w = b_1 v_1 + \cdots + b_m v_m$. Applying commutativity and associativity of vector addition together with scalar distributivity in $V$ yields:
$$
\begin{gather}
u + w = (a_1 v_1 + \cdots + a_m v_m) + (b_1 v_1 + \cdots + b_m v_m) = (a_1 + b_1)v_1 + \cdots + (a_m + b_m)v_m \tag{3}
\end{gather}
$$
Because $a_k + b_k \in \mathbb{F}$ for every $k \in \{1, \dots, m\}$, step 1 and step 3 confirm $u + w \in S$.
3. **Closure under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $u = a_1 v_1 + \cdots + a_m v_m \in S$ be arbitrary. Applying vector distributivity and scalar associativity in $V$ yields:
$$
\begin{gather}
\lambda u = \lambda(a_1 v_1 + \cdots + a_m v_m) = (\lambda a_1)v_1 + \cdots + (\lambda a_m)v_m \tag{4}
\end{gather}
$$
Because $\lambda a_k \in \mathbb{F}$ for every $k \in \{1, \dots, m\}$, step 1 and step 4 confirm $\lambda u \in S$.

By [[Proof of the Subspace Criterion|the subspace criterion]], $S = \operatorname{span}(v_1, \dots, v_m)$ is a subspace of $V$.

---
# Containment of Generating Vectors ($m \ge 1$)
Fix an arbitrary index $j \in \{1, \dots, m\}$. When $m = 1$ (so $j = 1$), the multiplicative identity axiom gives $v_1 = 1_{\mathbb{F}} v_1 \in S$. When $m \ge 2$, define scalars $a_j := 1_{\mathbb{F}}$ and $a_k := 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\} \setminus \{j\}$. Applying the multiplicative identity axiom ($1_{\mathbb{F}} v_j = v_j$), Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|arithmetic properties of vector spaces]] ($0_{\mathbb{F}} v_k = 0_V$ for $k \neq j$), and the additive identity axiom gives:
$$
\begin{gather}
v_j = a_1 v_1 + \cdots + a_m v_m \in S \tag{5}
\end{gather}
$$
Because $j \in \{1, \dots, m\}$ was arbitrary, step 5 establishes $v_j \in \operatorname{span}(v_1, \dots, v_m)$ for every $j \in \{1, \dots, m\}$.

---
# Minimality Among Containing Subspaces ($m \ge 1$)
Let $W$ be any subspace of $V$ satisfying $v_1, \dots, v_m \in W$. Define the subset $E \subseteq \mathbb{N}$ consisting of all positive integers $r \in \mathbb{N}$ such that for every choice of $r$ vectors $w_1, \dots, w_r \in W$, the sum $w_1 + \cdots + w_r$ lies in $W$: 
- **Base Case ($r = 1$):** For every $w_1 \in W$, the single-term sum $w_1$ belongs to $W$ directly, so $1 \in E$.
- **Inductive Step:** Fix $r \in E$ and let $w_1, \dots, w_r, w_{r+1} \in W$ be arbitrary. By associativity of addition in $V$, $w_1 + \cdots + w_{r+1} = (w_1 + \cdots + w_r) + w_{r+1}$. Because $r \in E$, the partial sum $w_1 + \cdots + w_r$ lies in $W$, and $w_{r+1} \in W$ by hypothesis. By [[Proof of the Subspace Criterion|the subspace criterion]], $W$ is closed under vector addition, so $(w_1 + \cdots + w_r) + w_{r+1} \in W$, placing $r + 1 \in E$.

By [[Proof that Induction Works|induction]], $E = \mathbb{N}$. Now let $u \in S$ be arbitrary, and write $u = a_1 v_1 + \cdots + a_m v_m$ for scalars $a_1, \dots, a_m \in \mathbb{F}$. For each $k \in \{1, \dots, m\}$, because $v_k \in W$ and $W$ is a subspace of $V$, [[Proof of the Subspace Criterion|the subspace criterion]] guarantees $a_k v_k \in W$. Instantiating $E = \mathbb{N}$ at $r = m$ with $w_k := a_k v_k \in W$ yields $u = a_1 v_1 + \cdots + a_m v_m \in W$. Since $u \in S$ was arbitrary, $\operatorname{span}(v_1, \dots, v_m) \subseteq W$, proving that $\operatorname{span}(v_1, \dots, v_m)$ is the smallest subspace of $V$ containing $v_1, \dots, v_m$.
$$\textbf{Q.E.D.}$$