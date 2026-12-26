---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $v_1, \dots, v_m$ be a linearly dependent list in $V$. Because the empty list $()$ is linearly independent by definition, linear dependence forces $m \ge 1$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over]] $\mathbb{F}$ with $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (1_{\mathbb{F}} + 1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v_3 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ (where $k = 2$ satisfies $v_2 = (1_{\mathbb{F}} + 1_{\mathbb{F}})v_1 \in \operatorname{span}(v_1)$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Existence of a Redundant Index $k$
Because $v_1, \dots, v_m$ is linearly dependent, there exist scalars $a_1, \dots, a_m \in \mathbb{F}$, not all equal to $0_{\mathbb{F}}$, such that:
$$
\begin{gather}
a_1 v_1 + \cdots + a_m v_m = 0_V \tag{1}
\end{gather}
$$
Define the index set $K := \{j \in \{1, \dots, m\} : a_j \neq 0_{\mathbb{F}}\}$. Because at least one scalar $a_j$ is nonzero, $K$ is non-empty, and $\{m + 1 - j : j \in K\}$ is a non-empty subset of $\mathbb{N}$ possessing a minimal element by [[Proof of the Properties of Natural Numbers|the well-ordering property of $\mathbb{N}$]]; hence $K$ has a largest element:
$$
\begin{gather}
k := \max K \in \{1, \dots, m\} \tag{2}
\end{gather}
$$
By step 2, $a_k \neq 0_{\mathbb{F}}$, and $a_j = 0_{\mathbb{F}}$ whenever $k < j \le m$.

- **Boundary Case $k = 1$:** Here $a_j = 0_{\mathbb{F}}$ for all $j \in \{2, \dots, m\}$ (when $m \ge 2$). Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-scalar property]] ($0_{\mathbb{F}} v_j = 0_V$) and the additive identity axiom collapses step 1 to $a_1 v_1 = 0_V$. Because $a_1 \neq 0_{\mathbb{F}}$, [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-product property]] forces $v_1 = 0_V$. Since the preceding list is the empty list $()$ and [[Proof that Span is the Smallest Containing Subspace|the smallest-subspace characterization of span]] gives $\operatorname{span}(()) = \{0_V\}$, it follows that $v_1 \in \operatorname{span}(())$.
- **General Case $k \ge 2$:** Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-scalar property]] to eliminate any terms with $j > k$ reduces step 1 to:
$$
\begin{gather}
a_1 v_1 + \cdots + a_{k-1} v_{k-1} + a_k v_k = 0_V \tag{3}
\end{gather}
$$
By [[Proof of Elementary Arithmetic Properties of Vector Spaces|the additive-inverse scaling property]], vector distributivity, and commutativity and associativity of addition in $V$, adding $-(a_1 v_1 + \cdots + a_{k-1} v_{k-1}) = (-a_1)v_1 + \cdots + (-a_{k-1})v_{k-1}$ to both sides of step 3 yields $a_k v_k = (-a_1)v_1 + \cdots + (-a_{k-1})v_{k-1}$. Because $a_k \neq 0_{\mathbb{F}}$, multiplying both sides by $a_k^{-1} \in \mathbb{F}$ via scalar associativity and vector distributivity produces:
$$
\begin{gather}
v_k = \left(-\frac{a_1}{a_k}\right) v_1 + \cdots + \left(-\frac{a_{k-1}}{a_k}\right) v_{k-1} \in \operatorname{span}(v_1, \dots, v_{k-1}) \tag{4}
\end{gather}
$$

In both cases, $v_k \in \operatorname{span}(v_1, \dots, v_{k-1})$.

---
# Preservation of Span After Removing $v_k$
Let $k \in \{1, \dots, m\}$ be any index satisfying $v_k \in \operatorname{span}(v_1, \dots, v_{k-1})$ (such as the index constructed above), and let $L'$ denote the list obtained from $v_1, \dots, v_m$ by removing $v_k$ (so $L' = ()$ when $m = 1$, and $L' = (v_1, \dots, v_{k-1}, v_{k+1}, \dots, v_m)$ when $m \ge 2$).

- **Boundary Case $m = 1$ (Forcing $k = 1$):** By hypothesis, $v_1 \in \operatorname{span}(()) = \{0_V\}$, so $v_1 = 0_V$, while $L' = ()$. [[Proof of Elementary Arithmetic Properties of Vector Spaces|The zero-vector scaling property]] gives $a_1 v_1 = a_1 0_V = 0_V$ for all $a_1 \in \mathbb{F}$, so $\operatorname{span}(v_1) = \{0_V\}$. By [[Proof that Span is the Smallest Containing Subspace|the smallest-subspace characterization of span]], $\operatorname{span}(()) = \{0_V\}$, establishing $\operatorname{span}(L') = \operatorname{span}(v_1)$.
- **General Case $m \ge 2$:** By [[Proof that Span is the Smallest Containing Subspace|the smallest-subspace characterization of span]], $\operatorname{span}(v_1, \dots, v_m)$ is a subspace of $V$ containing all entries of $v_1, \dots, v_m$ and therefore containing every entry of $L'$. Because $\operatorname{span}(L')$ is the [[Proof that Span is the Smallest Containing Subspace|smallest subspace containing all entries of $L'$]], it follows that:
$$
\begin{gather}
\operatorname{span}(L') \subseteq \operatorname{span}(v_1, \dots, v_m) \tag{5}
\end{gather}
$$
Conversely, [[Proof that Span is the Smallest Containing Subspace|the smallest-subspace characterization of span]] establishes that $\operatorname{span}(L')$ is a subspace of $V$ containing $v_j$ for every $j \in \{1, \dots, m\} \setminus \{k\}$. For the removed vector $v_k$:
  - If $k = 1$, then by hypothesis $v_1 \in \operatorname{span}(()) = \{0_V\}$, so $v_1 = 0_V$, and [[Proof of the Subspace Criterion|the subspace criterion]] guarantees $0_V \in \operatorname{span}(L')$.
  - If $k \ge 2$, then every vector $v_1, \dots, v_{k-1}$ lies in $L' \subseteq \operatorname{span}(L')$, so [[Proof that Span is the Smallest Containing Subspace|the smallest-subspace property of span]] yields $\operatorname{span}(v_1, \dots, v_{k-1}) \subseteq \operatorname{span}(L')$; by hypothesis, $v_k \in \operatorname{span}(v_1, \dots, v_{k-1}) \subseteq \operatorname{span}(L')$.

Hence $\operatorname{span}(L')$ contains every vector $v_1, \dots, v_m$. Applying [[Proof that Span is the Smallest Containing Subspace|the smallest-subspace property of span]] once more gives:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_m) \subseteq \operatorname{span}(L') \tag{6}
\end{gather}
$$
Combining step 5 and step 6 establishes $\operatorname{span}(L') = \operatorname{span}(v_1, \dots, v_m)$.
$$\textbf{Q.E.D.}$$