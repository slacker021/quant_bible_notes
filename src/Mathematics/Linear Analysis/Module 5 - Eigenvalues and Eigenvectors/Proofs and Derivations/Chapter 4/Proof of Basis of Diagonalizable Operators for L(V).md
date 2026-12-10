---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with its [[Proof of Algebraic Properties of Fn|coordinate space structure]] and the standard basis $(e_1, e_2)$—where the four operators $D_{1, 1}(x, y) := (x, 0)$, $D_{2, 2}(x, y) := (0, y)$, $D_{1, 2}(x, y) := (x + y, 0)$, and $D_{2, 1}(x, y) := (0, x + y)$ each admit an explicit eigenbasis and collectively form a basis of $\mathcal{L}(\mathbb{F}^2)$—supplies an explicit non-degenerate witness.

---
### Boundary Cases ($\dim V = 0$ and $\dim V = 1$)
1. **Zero-Dimensional Space ($n = 0$):** Here $V = \{0_V\}$ and $\mathcal{L}(V) = \{0_{\mathcal{L}(\{0_V\})}\}$ has [[Proof of Dimension of the Space of Linear Maps|dimension]] $0^2 = 0$. Its basis is the empty list $()$, which vacuously consists of diagonalizable operators.
2. **One-Dimensional Space ($n = 1$):** Here [[Proof of Dimension of the Space of Linear Maps|$\dim \mathcal{L}(V) = 1^2 = 1$]], and $I_V \neq 0_{\mathcal{L}(V)}$ has matrix $(1_{\mathbb{F}})$ with respect to any [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $(v_1)$ of $V$, so $I_V$ is diagonalizable and the singleton list $(I_V)$ is a [[Proof that a Linearly Independent List of Full Dimension is a Basis|basis of $\mathcal{L}(V)$]].

---
### General Case ($\dim V = n \ge 2$)
Assume $n := \dim V \ge 2$, and fix a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $v_1, \dots, v_n$ of $V$. For each pair $(j, k) \in \{1, \dots, n\} \times \{1, \dots, n\}$, invoke the [[Proof of the Linear Map Lemma|Linear Map Lemma]] to define the unique matrix-unit operator $E_{j, k} \in \mathcal{L}(V)$ satisfying:
$$
\begin{gather}
E_{j, k}(v_r) := \begin{cases} v_j & \text{if } r = k, \\ 0_V & \text{if } r \neq k \end{cases} \qquad \text{for every } r \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
Under the [[Proof of Matrix-Representation Isomorphism|matrix-representation isomorphism]] $\mathcal{M} : \mathcal{L}(V) \to \mathbb{F}^{n, n}$ sending $S \mapsto \mathcal{M}\big(S, (v_1, \dots, v_n)\big)$, step 1 maps $E_{j, k}$ to the matrix whose $(j, k)$-entry is $1_{\mathbb{F}}$ and all other entries are $0_{\mathbb{F}}$. Because those $n^2$ matrices form the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|standard basis]] of $\mathbb{F}^{n, n}$, the list $\{E_{j, k} : 1 \le j, k \le n\}$ is a basis of $\mathcal{L}(V)$ and [[Proof of Dimension of the Space of Linear Maps|$\dim \mathcal{L}(V) = n^2$]].

Now define $n^2$ operators $D_{j, k} \in \mathcal{L}(V)$ for $j, k \in \{1, \dots, n\}$ by:
$$
\begin{gather}
D_{j, k} := \begin{cases} E_{j, j} & \text{if } j = k, \\ E_{j, k} + E_{j, j} & \text{if } j \neq k. \end{cases} \tag{2}
\end{gather}
$$

1. **Each $D_{j, k}$ is Diagonalizable:**
   - For $j = k$: by step 1 and step 2, $D_{j, j}(v_j) = v_j = 1_{\mathbb{F}} v_j$ and $D_{j, j}(v_r) = 0_V = 0_{\mathbb{F}} v_r$ for $r \neq j$. Thus $v_1, \dots, v_n$ is a basis of $V$ consisting of eigenvectors of $D_{j, j}$, so $D_{j, j}$ is [[Proof of Equivalent Geometric Characterizations of Diagonalizability|diagonalizable]].
   - For $j \neq k$: by step 1 and step 2, $D_{j, k}$ satisfies:
$$
\begin{gather}
D_{j, k}(v_j) = v_j, \qquad D_{j, k}(v_k - v_j) = (v_j + 0_V) - v_j = 0_V, \qquad D_{j, k}(v_r) = 0_V \;\; (r \notin \{j, k\}). \tag{3}
\end{gather}
     Consider the list $B^{(j, k)}$ of $n$ vectors obtained from $v_1, \dots, v_n$ by replacing $v_k$ with $v_k - v_j$ while keeping all other basis vectors unchanged. Every vector in $B^{(j, k)}$ is nonzero (since $v_1, \dots, v_n$ is linearly independent and $j \neq k$ implies $v_k - v_j \neq 0_V$) and is an eigenvector of $D_{j, k}$ by step 3 (for eigenvalue $1_{\mathbb{F}}$ at $v_j$, and eigenvalue $0_{\mathbb{F}}$ at $v_k - v_j$ and at each $v_r$ with $r \notin \{j, k\}$). Moreover, $\operatorname{span}(B^{(j, k)})$ contains $v_j$, $v_k = (v_k - v_j) + v_j$, and every $v_r$ ($r \notin \{j, k\}$), so [[Proof that Span is the Smallest Containing Subspace|minimality of the span]] gives $\operatorname{span}(B^{(j, k)}) = \operatorname{span}(v_1, \dots, v_n) = V$. Because $B^{(j, k)}$ is a spanning list of $V$ of length $n = \dim V$, it [[Proof that a Spanning List of Full Dimension is a Basis|is a basis]] of $V$. By the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|eigenbasis characterization of diagonalizability]], $D_{j, k}$ is diagonalizable.

2. **The List $\{D_{j, k} : 1 \le j, k \le n\}$ Is a Basis of $\mathcal{L}(V)$:**
   By step 2, every basis element $E_{j, k}$ lies in $\operatorname{span}\big(\{D_{a, b} : 1 \le a, b \le n\}\big)$:
   - $E_{j, j} = D_{j, j}$ for every $j \in \{1, \dots, n\}$;
   - $E_{j, k} = D_{j, k} - D_{j, j}$ for all $j \neq k$ in $\{1, \dots, n\}$.
   Because $\operatorname{span}\big(\{D_{a, b} : 1 \le a, b \le n\}\big)$ is a subspace of $\mathcal{L}(V)$ containing the spanning basis $\{E_{j, k} : 1 \le j, k \le n\}$, [[Proof that Span is the Smallest Containing Subspace|minimality of the span]] forces $\operatorname{span}\big(\{D_{a, b} : 1 \le a, b \le n\}\big) = \mathcal{L}(V)$. Because this spanning list has length $n^2 = \dim \mathcal{L}(V)$, it [[Proof that a Spanning List of Full Dimension is a Basis|is a basis]] of $\mathcal{L}(V)$ consisting entirely of diagonalizable operators.
$$\textbf{Q.E.D.}$$