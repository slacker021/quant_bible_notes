---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Assume $V$ is finite-dimensional in Proposition 1 and Proposition 2 (with $v \in V \setminus \{0_V\}$ in Proposition 1 and a proper subspace $U \subsetneq V$ in Proposition 2), whereas $V$ is arbitrary (not necessarily finite-dimensional) in Proposition 3 with $\varphi, \beta \in V' = \mathcal{L}(V, \mathbb{F})$ in the [[Chapter 6 - Duality|dual space]] of [[Chapter 1 - Vector Space of Linear Maps|linear maps]] from $V$ to $\mathbb{F}$. Taking $V = \mathbb{F}^2$ (a vector space over $\mathbb{F}$ by [[Proof of Algebraic Properties of Fn|the algebraic properties of coordinate spaces]]) with $v = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_{\mathbb{F}^2}$, $U = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$, $\varphi(x_1, x_2) := x_1$, and $\beta(x_1, x_2) := 2x_1$—where $\varphi(v) = 1_{\mathbb{F}}$, $\varphi(u) = 0_{\mathbb{F}}$ for all $u \in U$ with $\varphi \neq 0_{V'}$, and $\operatorname{null} \varphi = U = \operatorname{null} \beta$ alongside $\beta = 2\varphi$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
# Proposition 1

### Boundary Case ($\dim V = 1$) and General Basis Extension
Because $v \in V \setminus \{0_V\}$, necessarily $V \neq \{0_V\}$. Since $V$ is finite-dimensional, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|it admits a basis]] of length $n := \dim V \ge 0$; moreover, $n \neq 0$ (otherwise that basis would be the empty list $()$, forcing $V = \operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]], contradicting $V \neq \{0_V\}$), so $n \ge 1$. Moreover, by [[Proof of Elementary Characterizations of Linear Independence|the elementary characterization of linear independence]], the single-vector list $(v)$ is linearly independent in $V$.

In the boundary case $n = 1$, the [[Proof that a Linearly Independent List of Full Dimension is a Basis|full-dimension linear independence criterion]] already certifies that $(v)$ is a basis of $V$. In general ($n \ge 1$), [[Proof that Every Linearly Independent List Extends to a Basis|extending the linearly independent list to a basis]] produces vectors $v_2, \dots, v_n \in V$ (none when $n = 1$) such that:
$$
\begin{gather}
v_1, v_2, \dots, v_n \quad \text{is a basis of } V, \quad \text{with } v_1 := v \tag{1}
\end{gather}
$$
Applying the [[Proof of the Linear Map Lemma|linear map lemma]] to the basis in step 1 and the $n$ target scalars $1_{\mathbb{F}}, 0_{\mathbb{F}}, \dots, 0_{\mathbb{F}} \in \mathbb{F}$ yields a (unique) linear map $\varphi \in \mathcal{L}(V, \mathbb{F}) = V'$ satisfying:
$$
\begin{gather}
\varphi(v) = \varphi(v_1) = 1_{\mathbb{F}} \qquad \text{and} \qquad \varphi(v_k) = 0_{\mathbb{F}} \quad (2 \le k \le n) \tag{2}
\end{gather}
Step 2 provides the required linear functional $\varphi \in V'$ with $\varphi(v) = 1_{\mathbb{F}}$.

---
# Proposition 2

### Boundary Case ($U = \{0_V\}$)
Because $U$ is a subspace of $V$ with $U \neq V$, necessarily $V \neq \{0_V\}$, so $\dim V \ge 1$. In the boundary case $U = \{0_V\}$, there exists $v \in V \setminus \{0_V\}$. Applying Proposition 1 to $v$ produces $\varphi \in V'$ such that $\varphi(v) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, ensuring $\varphi \neq 0_{V'}$, while [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $\varphi(0_V) = 0_{\mathbb{F}}$, so $\varphi(u) = 0_{\mathbb{F}}$ for every $u \in U$.

### General Case ($U \neq \{0_V\}$ and $U \neq V$)
Assume now that $U \neq \{0_V\}$ and $U \neq V$. Because $V$ is finite-dimensional and $U$ is a subspace of $V$, the [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensionality of subspaces]] guarantees that $U$ is finite-dimensional. By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]], $U$ admits a basis $u_1, \dots, u_m$ of length $m := \dim U \ge 1$ (since $U \neq \{0_V\}$).

Because the vector space operations on $U$ are [[Proof of the Subspace Criterion|restrictions]] of those on $V$, $u_1, \dots, u_m$ is linearly independent in $V$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending this list to a basis]] yields vectors $v_{m+1}, \dots, v_n \in V$ such that $u_1, \dots, u_m, v_{m+1}, \dots, v_n$ is a basis of $V$, where $n := \dim V$. Because $U \neq V$ and $\operatorname{span}(u_1, \dots, u_m) = U$, necessarily $n > m$, so at least one vector $v_{m+1}$ is appended. Applying the [[Proof of the Linear Map Lemma|linear map lemma]] to this basis of $V$ yields a linear functional $\varphi \in \mathcal{L}(V, \mathbb{F}) = V'$ satisfying:
$$
\begin{gather}
\varphi(u_k) = 0_{\mathbb{F}} \quad (1 \le k \le m), \qquad \varphi(v_{m+1}) = 1_{\mathbb{F}}, \qquad \varphi(v_j) = 0_{\mathbb{F}} \quad (m + 2 \le j \le n) \tag{3}
\end{gather}
Because $\varphi(v_{m+1}) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, step 3 ensures $\varphi \neq 0_{V'}$. Moreover, for any $u \in U$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] yields scalars $c_1, \dots, c_m \in \mathbb{F}$ such that $u = \sum_{k=1}^m c_k u_k$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]] and step 3 gives:
$$
\begin{gather}
\varphi(u) = \varphi\!\left(\sum_{k=1}^m c_k u_k\right) = \sum_{k=1}^m c_k \varphi(u_k) = \sum_{k=1}^m c_k \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}} \tag{4}
\end{gather}
Step 4 confirms that $\varphi(u) = 0_{\mathbb{F}}$ for every $u \in U$ while $\varphi \neq 0_{V'}$.

---
# Proposition 3

### Boundary Case ($V = \{0_V\}$) and Reverse Direction
Notice that Proposition 3 requires no finite-dimensionality hypothesis on $V$. In the boundary case $V = \{0_V\}$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $\varphi = 0_{V'}$ and $\beta = 0_{V'}$, so $\operatorname{null} \varphi = \{0_V\} = \operatorname{null} \beta$ and $\beta = 1_{\mathbb{F}} \varphi$ (indeed $\beta = c\varphi$ for any $c \in \mathbb{F}$).

For the reverse direction in general, assume there exists $c \in \mathbb{F}$ such that $\beta = c\varphi$. Let $v \in \operatorname{null} \varphi$ be arbitrary, so $\varphi(v) = 0_{\mathbb{F}}$ by definition of the [[Chapter 2 - Null Spaces and Ranges|null space]]. By [[Chapter 1 - Vector Space of Linear Maps|pointwise scalar multiplication]] in $V'$:
$$
\begin{gather}
\beta(v) = (c\varphi)(v) = c\varphi(v) = c \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}} \tag{5}
\end{gather}
Step 5 places $v \in \operatorname{null} \beta$, proving $\operatorname{null} \varphi \subseteq \operatorname{null} \beta$.

### Forward Direction ($\operatorname{null} \varphi \subseteq \operatorname{null} \beta \implies \exists c \in \mathbb{F},\ \beta = c\varphi$)
Assume conversely that $\operatorname{null} \varphi \subseteq \operatorname{null} \beta$.

1. **Zero-Functional Case ($\varphi = 0_{V'}$):** Here $\operatorname{null} \varphi = V$. Because $V = \operatorname{null} \varphi \subseteq \operatorname{null} \beta \subseteq V$, it follows that $\operatorname{null} \beta = V$, meaning $\beta(v) = 0_{\mathbb{F}}$ for every $v \in V$. By [[Chapter 4 - Functions and Cardinality|function equality]], $\beta = 0_{V'} = 0_{\mathbb{F}} \varphi$, so $c := 0_{\mathbb{F}} \in \mathbb{F}$ satisfies $\beta = c\varphi$.
2. **Nonzero-Functional Case ($\varphi \neq 0_{V'}$):** Because $\varphi \neq 0_{V'}$, there exists $u \in V \setminus \operatorname{null} \varphi$, so $\varphi(u) \neq 0_{\mathbb{F}}$ and $\varphi(u)^{-1} \in \mathbb{F}$ exists. By the [[Proof of Codimension-One Decomposition for Nonzero Linear Functionals|codimension-one decomposition for nonzero linear functionals]] (which requires no finite-dimensionality assumption on $V$), $V$ admits the direct-sum decomposition:
$$
\begin{gather}
V = \operatorname{null} \varphi \oplus \{au : a \in \mathbb{F}\} \tag{6}
\end{gather}
$$
   Define the scalar $c := \beta(u)\varphi(u)^{-1} \in \mathbb{F}$, and let $v \in V$ be arbitrary. By step 6, there exist $x \in \operatorname{null} \varphi$ and $a \in \mathbb{F}$ such that $v = x + au$. Because $x \in \operatorname{null} \varphi \subseteq \operatorname{null} \beta$, both $\varphi(x) = 0_{\mathbb{F}}$ and $\beta(x) = 0_{\mathbb{F}}$. Applying [[Chapter 1 - Vector Space of Linear Maps|linearity]] of $\beta$ and $\varphi$ yields:
$$
\begin{align}
\beta(v) &= \beta(x + au) = \beta(x) + a\beta(u) = 0_{\mathbb{F}} + a\big(c\varphi(u)\big) \\[2mm]
&= c\big(0_{\mathbb{F}} + a\varphi(u)\big) = c\big(\varphi(x) + \varphi(au)\big) = c\varphi(x + au) = (c\varphi)(v) \tag{7}
\end{align}
$$
   Because step 7 holds for every $v \in V$, [[Chapter 4 - Functions and Cardinality|function equality]] gives $\beta = c\varphi$.

Combining both directions proves that $\operatorname{null} \varphi \subseteq \operatorname{null} \beta$ if and only if $\beta = c\varphi$ for some $c \in \mathbb{F}$.
$$\textbf{Q.E.D.}$$