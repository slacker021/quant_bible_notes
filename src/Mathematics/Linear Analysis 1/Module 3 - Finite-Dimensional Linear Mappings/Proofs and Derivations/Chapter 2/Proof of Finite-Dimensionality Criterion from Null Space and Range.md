---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] such that both $\operatorname{null} T$ and $\operatorname{range} T$ are finite-dimensional (being a [[Proof that the Null Space Is a Subspace|subspace]] of $V$ and a [[Proof that the Range Is a Subspace|subspace]] of $W$, respectively). Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ as [[Proof of Algebraic Properties of Fn|coordinate vector spaces]] over $\mathbb{F}$ with $T(x_1, x_2, x_3) := (x_1, x_2)$—where $\operatorname{null} T = \{(0_{\mathbb{F}}, 0_{\mathbb{F}}, x_3) : x_3 \in \mathbb{F}\}$ has dimension $1$ and $\operatorname{range} T = \mathbb{F}^2$ has dimension $2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\operatorname{null} T = \{0_V\}$ or $\operatorname{range} T = \{0_W\}$)
1. **Zero Range ($\operatorname{range} T = \{0_W\}$):** For every $v \in V$, $Tv \in \operatorname{range} T = \{0_W\}$ forces $Tv = 0_W$, so $v \in \operatorname{null} T$. Hence $V = \operatorname{null} T$. Because $\operatorname{null} T$ is finite-dimensional by hypothesis, $V$ is finite-dimensional.
2. **Zero Null Space ($\operatorname{null} T = \{0_V\}$, with $\operatorname{range} T \neq \{0_W\}$):** Because $\operatorname{range} T$ is finite-dimensional, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] yields a basis $w_1, \dots, w_n$ of $\operatorname{range} T$; since $\operatorname{range} T \neq \{0_W\}$ and [[Proof that Span is the Smallest Containing Subspace|the empty list spans only the zero subspace]], necessarily $n \ge 1$. By [[Chapter 2 - Null Spaces and Ranges|definition of the range]], for each $k \in \{1, \dots, n\}$ there exists $v_k \in V$ such that $Tv_k = w_k$. Let $v \in V$ be arbitrary. Because $Tv \in \operatorname{range} T = \operatorname{span}(w_1, \dots, w_n)$, there exist scalars $b_1, \dots, b_n \in \mathbb{F}$ such that $Tv = b_1 w_1 + \cdots + b_n w_n$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]] and additivity of $T$ yields:
$$
\begin{gather}
T\!\left(v - \sum_{k=1}^n b_k v_k\right) = Tv - \sum_{k=1}^n b_k (Tv_k) = Tv - \sum_{k=1}^n b_k w_k = 0_W \tag{1}
\end{gather}
$$
Step 1 places $v - \sum_{k=1}^n b_k v_k \in \operatorname{null} T = \{0_V\}$, forcing $v = \sum_{k=1}^n b_k v_k \in \operatorname{span}(v_1, \dots, v_n)$. Because $v \in V$ was arbitrary and $\operatorname{span}(v_1, \dots, v_n) \subseteq V$ automatically (as $v_1, \dots, v_n \in V$), it follows that $V = \operatorname{span}(v_1, \dots, v_n)$ is spanned by a finite list and is therefore finite-dimensional.

---
### General Case ($\operatorname{null} T \neq \{0_V\}$ and $\operatorname{range} T \neq \{0_W\}$)
Assume henceforth that $\operatorname{null} T \neq \{0_V\}$ and $\operatorname{range} T \neq \{0_W\}$. Because both $\operatorname{null} T$ and $\operatorname{range} T$ are finite-dimensional, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] provides a basis $u_1, \dots, u_m$ of $\operatorname{null} T$ and a basis $w_1, \dots, w_n$ of $\operatorname{range} T$; since both subspaces are nonzero and [[Proof that Span is the Smallest Containing Subspace|the empty list spans only the zero subspace]], necessarily $m \ge 1$ and $n \ge 1$. For each $k \in \{1, \dots, n\}$, because $w_k \in \operatorname{range} T$, the [[Chapter 2 - Null Spaces and Ranges|definition of the range]] yields a preimage vector $v_k \in V$ satisfying:
$$
\begin{gather}
Tv_k = w_k \quad \text{for every } k \in \{1, \dots, n\} \tag{2}
\end{gather}
$$
Consider the combined finite list $u_1, \dots, u_m, v_1, \dots, v_n$ of length $m + n$ in $V$. Because $\operatorname{span}(u_1, \dots, u_m, v_1, \dots, v_n) \subseteq V$ automatically, it suffices to prove $V \subseteq \operatorname{span}(u_1, \dots, u_m, v_1, \dots, v_n)$.

Let $v \in V$ be arbitrary. Because $Tv \in \operatorname{range} T$ and $w_1, \dots, w_n$ spans $\operatorname{range} T$, there exist scalars $b_1, \dots, b_n \in \mathbb{F}$ such that:
$$
\begin{gather}
Tv = b_1 w_1 + \cdots + b_n w_n \tag{3}
\end{gather}
$$
Define $u := v - \sum_{k=1}^n b_k v_k \in V$. Applying additivity of $T$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]], step 2, and step 3 yields:
$$
\begin{align}
Tu &= T\!\left(v - \sum_{k=1}^n b_k v_k\right) \\[2mm]
&= Tv - \sum_{k=1}^n b_k (Tv_k) \\[2mm]
&= Tv - \sum_{k=1}^n b_k w_k = 0_W \tag{4}
\end{align}
$$
Step 4 places $u \in \operatorname{null} T$. Because $u_1, \dots, u_m$ spans $\operatorname{null} T$, there exist scalars $a_1, \dots, a_m \in \mathbb{F}$ such that $u = \sum_{j=1}^m a_j u_j$. Adding $\sum_{k=1}^n b_k v_k$ to $u = v - \sum_{k=1}^n b_k v_k$ gives:
$$
\begin{gather}
v = u + \sum_{k=1}^n b_k v_k = a_1 u_1 + \cdots + a_m u_m + b_1 v_1 + \cdots + b_n v_n \in \operatorname{span}(u_1, \dots, u_m, v_1, \dots, v_n) \tag{5}
\end{gather}
$$
Because $v \in V$ was arbitrary, step 5 establishes $V = \operatorname{span}(u_1, \dots, u_m, v_1, \dots, v_n)$. Since $V$ is spanned by a finite list of vectors, $V$ is finite-dimensional.
$$\textbf{Q.E.D.}$$