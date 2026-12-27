---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $\mathcal{E} \subseteq \mathcal{L}(V)$ be a two-sided ideal of the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space]] $\mathcal{L}(V)$, meaning that $\mathcal{E}$ is a subspace of $\mathcal{L}(V)$ satisfying $TE \in \mathcal{E}$ and $ET \in \mathcal{E}$ for all $E \in \mathcal{E}$ and all $T \in \mathcal{L}(V)$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$—equipped with [[Proof of Algebraic Properties of Fn|its standard vector space structure]]—with the zero ideal $\{0_{\mathcal{L}(\mathbb{F}^2)}\}$ and the full ideal $\mathcal{L}(\mathbb{F}^2)$—distinguished by $I_{\mathbb{F}^2} \neq 0_{\mathcal{L}(\mathbb{F}^2)}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Verification that $\{0_{\mathcal{L}(V)}\}$ and $\mathcal{L}(V)$ Are Two-Sided Ideals
1. **The Zero Ideal $\{0_{\mathcal{L}(V)}\}$:** Because $0_{\mathcal{L}(V)} + 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$ and $\lambda 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$ (by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]]), the [[Proof of the Subspace Criterion|subspace criterion]] ensures that $\{0_{\mathcal{L}(V)}\}$ is a subspace of $\mathcal{L}(V)$. For any $T \in \mathcal{L}(V)$ and $v \in V$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $(T 0_{\mathcal{L}(V)})(v) = T(0_V) = 0_V$ and $(0_{\mathcal{L}(V)} T)(v) = 0_{\mathcal{L}(V)}(T v) = 0_V$, so $T 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)} T \in \{0_{\mathcal{L}(V)}\}$.
2. **The Full Algebra $\mathcal{L}(V)$:** By [[Proof of Vector Space Structure of the Space of Linear Maps|the vector space structure of the space of linear maps]] $\mathcal{L}(V)$ and [[Proof of the Subspace Criterion|the subspace criterion]], $\mathcal{L}(V)$ is a subspace of itself, and by [[Proof of Algebraic Properties of Products of Linear Maps|the algebraic properties of products of linear maps]], $TE \in \mathcal{L}(V)$ and $ET \in \mathcal{L}(V)$ for all $E, T \in \mathcal{L}(V)$.

---
### Boundary Case ($\dim V = 0$)
Suppose first that $\dim V = 0$, so $V = \{0_V\}$. For any $T \in \mathcal{L}(\{0_V\})$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $T(0_V) = 0_V = 0_{\mathcal{L}(\{0_V\})}(0_V)$, whence $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ by [[Chapter 4 - Functions and Cardinality|function equality]]. Because $\mathcal{E}$ is a subspace of $\mathcal{L}(V)$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $0_{\mathcal{L}(V)} \in \mathcal{E} \subseteq \{0_{\mathcal{L}(V)}\}$, forcing $\mathcal{E} = \{0_{\mathcal{L}(V)}\} = \mathcal{L}(V)$.

---
### General Case ($\dim V = n \ge 1$)
Assume henceforth that $n := \dim V \ge 1$. Under the law of excluded middle, either $\mathcal{E} = \{0_{\mathcal{L}(V)}\}$—in which case the claim already holds—or $\mathcal{E} \neq \{0_{\mathcal{L}(V)}\}$. Assume that $\mathcal{E} \neq \{0_{\mathcal{L}(V)}\}$. Because $0_{\mathcal{L}(V)} \in \mathcal{E}$ by the [[Proof of the Subspace Criterion|subspace criterion]], there exists a nonzero operator $E \in \mathcal{E} \setminus \{0_{\mathcal{L}(V)}\}$. By [[Chapter 4 - Functions and Cardinality|function equality]], $E \neq 0_{\mathcal{L}(V)}$ implies the existence of a vector $u_0 \in V$ such that:
$$
\begin{gather}
E u_0 \neq 0_V \tag{1}
\end{gather}
$$

By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $V$ possesses a basis $v_1, \dots, v_n$ of length $n \ge 1$. Furthermore, by step 1 and [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]], the length-$1$ list $(E u_0)$ is linearly independent in $V$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending]] $(E u_0)$ to a basis produces vectors $y_2, \dots, y_n \in V$ (none when $n = 1$) such that:
$$
\begin{gather}
E u_0, y_2, \dots, y_n \quad \text{is a basis of } V \tag{2}
\end{gather}
$$
(Note that by [[Proof of Invariance of Basis Length|invariance of basis length]], any basis extending $(E u_0)$ has length $n$.)

1. **Construction of Elementary Operators inside $\mathcal{E}$:** Fix arbitrary indices $i, j \in \{1, \dots, n\}$. By the [[Proof of the Linear Map Lemma|linear map lemma]], let $E_{i,j} \in \mathcal{L}(V)$ be the unique operator satisfying $E_{i,j} v_j := v_i$ and $E_{i,j} v_k := 0_V$ for all $k \in \{1, \dots, n\} \setminus \{j\}$. Likewise, apply the [[Proof of the Linear Map Lemma|linear map lemma]] to define $T_1 \in \mathcal{L}(V)$ on the basis $v_1, \dots, v_n$ and $T_2 \in \mathcal{L}(V)$ on the basis of step 2 by:
$$
\begin{gather}
T_1 v_j := u_0, \qquad T_1 v_k := 0_V \quad (k \in \{1, \dots, n\} \setminus \{j\}) \tag{3} \\[2mm]
T_2(E u_0) := v_i, \qquad T_2 y_r := 0_V \quad (2 \le r \le n \text{ when } n \ge 2) \tag{4}
\end{gather}
$$
Because $E \in \mathcal{E}$ and $\mathcal{E}$ is a two-sided ideal, $E T_1 \in \mathcal{E}$, and consequently $T_2 (E T_1) \in \mathcal{E}$. By [[Proof of Algebraic Properties of Products of Linear Maps|associativity of products of linear maps]], $T_2 E T_1 \in \mathcal{E}$. Evaluating $T_2 E T_1$ on $v_1, \dots, v_n$ via step 3, step 4, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives:
$$
\begin{gather}
(T_2 E T_1)(v_j) = T_2(E(T_1 v_j)) = T_2(E u_0) = v_i = E_{i,j} v_j \tag{5} \\[2mm]
(T_2 E T_1)(v_k) = T_2(E(T_1 v_k)) = T_2(E(0_V)) = T_2(0_V) = 0_V = E_{i,j} v_k \quad (k \neq j) \tag{6}
\end{gather}
$$
By the uniqueness clause of the [[Proof of the Linear Map Lemma|linear map lemma]], step 5 and step 6 force $E_{i,j} = T_2 E T_1 \in \mathcal{E}$ for every $i, j \in \{1, \dots, n\}$.

2. **Reconstruction of the Identity Operator:** Specializing to $i = j$, each diagonal operator $E_{i,i}$ ($1 \le i \le n$) belongs to $\mathcal{E}$. Because $\mathcal{E}$ is a subspace of $\mathcal{L}(V)$, [[Proof of the Subspace Criterion|closure under addition]]—extended to $n$-term sums via [[Proof that Induction Works|induction]]—places $\sum_{i=1}^n E_{i,i} \in \mathcal{E}$. For each basis vector $v_k$ ($1 \le k \le n$), pointwise addition in $\mathcal{L}(V)$ gives:
$$
\begin{gather}
\left(\sum_{i=1}^n E_{i,i}\right)(v_k) = \sum_{i=1}^n E_{i,i} v_k = v_k = I_V v_k \tag{7}
\end{gather}
$$
By the uniqueness clause of the [[Proof of the Linear Map Lemma|linear map lemma]], step 7 forces:
$$
\begin{gather}
I_V = \sum_{i=1}^n E_{i,i} \in \mathcal{E} \tag{8}
\end{gather}
$$

3. **Conclusion:** Let $T \in \mathcal{L}(V)$ be arbitrary. By [[Proof of Algebraic Properties of Products of Linear Maps|the identity property of products of linear maps]] and step 8, $T = T I_V$. Because $I_V \in \mathcal{E}$ and $\mathcal{E}$ is a two-sided ideal, $T = T I_V \in \mathcal{E}$. Hence $\mathcal{L}(V) \subseteq \mathcal{E}$, which combined with $\mathcal{E} \subseteq \mathcal{L}(V)$ establishes $\mathcal{E} = \mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$
