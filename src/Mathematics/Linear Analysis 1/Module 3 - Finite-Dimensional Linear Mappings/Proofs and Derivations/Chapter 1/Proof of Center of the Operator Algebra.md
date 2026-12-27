---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator on $V$]]. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over the scalar field]] $\mathbb{F}$ with $T = (1_{\mathbb{F}} + 1_{\mathbb{F}}) I_{\mathbb{F}^2}$—which commutes with every $S \in \mathcal{L}(\mathbb{F}^2)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim V = 0$ and $\dim V = 1$)
1. **Boundary Case $\dim V = 0$:** Here $V = \{0_V\}$. For every $T \in \mathcal{L}(\{0_V\})$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $T(0_V) = 0_V = (0_{\mathbb{F}} I_V)(0_V)$, so $T = 0_{\mathbb{F}} I_V$ holds unconditionally. Likewise, for every $S \in \mathcal{L}(\{0_V\})$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] gives $(ST)(0_V) = 0_V = (TS)(0_V)$, so $ST = TS$ holds unconditionally. Both sides of the equivalence hold identically.
2. **Boundary Case $\dim V = 1$:** By the [[Proof of Scalar-Multiple Classification of Operators on One-Dimensional Spaces|scalar-multiple classification of operators on one-dimensional spaces]], every $T \in \mathcal{L}(V)$ satisfies $T = \lambda I_V$ for some $\lambda \in \mathbb{F}$, so the condition $T = \lambda I_V$ holds unconditionally. Furthermore, for every $S \in \mathcal{L}(V)$ and every $v \in V$, homogeneity of $S$ yields:
$$
\begin{gather}
(ST)(v) = S(\lambda v) = \lambda (S v) = (TS)(v) \tag{1}
\end{gather}
$$
By [[Chapter 4 - Functions and Cardinality|function equality]], step 1 gives $ST = TS$ unconditionally as well. Both sides of the equivalence therefore hold simultaneously.

Assume henceforth that $n := \dim V \ge 2$.

---
### Forward Direction
Assume that $T = \lambda I_V$ for some scalar $\lambda \in \mathbb{F}$. Let $S \in \mathcal{L}(V)$ be arbitrary. Applying [[Proof of Algebraic Properties of Products of Linear Maps|scalar compatibility and identity laws of linear-map products]] yields:
$$
\begin{gather}
ST = S(\lambda I_V) = \lambda (S I_V) = \lambda S = \lambda (I_V S) = (\lambda I_V) S = TS \tag{2}
\end{gather}
$$
Step 2 proves that $ST = TS$ for every $S \in \mathcal{L}(V)$.

---
### Converse Direction
Conversely, assume that $ST = TS$ for every $S \in \mathcal{L}(V)$. Because $V$ is finite-dimensional with $\dim V = n \ge 2$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] and [[Proof of Invariance of Basis Length|invariance of basis length]] furnish a basis $v_1, \dots, v_n$ of $V$.

1. **Diagonal Action on the Basis:** Fix an arbitrary index $k \in \{1, \dots, n\}$. By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], let $P_k \in \mathcal{L}(V)$ be the unique linear operator satisfying $P_k v_k := v_k$ and $P_k v_j := 0_V$ for every $j \in \{1, \dots, n\} \setminus \{k\}$. Because $T v_k \in V$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] yields scalars $a_1, \dots, a_n \in \mathbb{F}$ such that:
$$
\begin{gather}
T v_k = \sum_{j=1}^n a_j v_j \tag{3}
\end{gather}
$$
By hypothesis, $P_k T = T P_k$. Evaluating both sides at $v_k$, applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] to $P_k$, and using [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector-space arithmetic]] ($a_j 0_V = 0_V$) yields:
$$
\begin{align}
\sum_{j=1}^n a_j v_j &= T v_k \\[2mm]
&= T(P_k v_k) = (T P_k)(v_k) = (P_k T)(v_k) \\[2mm]
&= P_k\left(\sum_{j=1}^n a_j v_j\right) = \sum_{j=1}^n a_j (P_k v_j) = a_k v_k \tag{4}
\end{align}
$$
Setting $\lambda_k := a_k \in \mathbb{F}$, step 4 establishes:
$$
\begin{gather}
T v_k = \lambda_k v_k \quad \forall k \in \{1, \dots, n\} \tag{5}
\end{gather}
$$

2. **Equality of Diagonal Scalars:** Fix any index $k \in \{2, \dots, n\}$ (valid because $n \ge 2$). By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], let $S_k \in \mathcal{L}(V)$ be the unique linear operator satisfying $S_k v_1 := v_k$ and $S_k v_j := 0_V$ for all $j \in \{2, \dots, n\}$. By hypothesis, $S_k T = T S_k$. Evaluating at $v_1$ using step 5 and homogeneity of $S_k$ gives:
$$
\begin{align}
\lambda_1 v_k &= \lambda_1 (S_k v_1) \\[2mm]
&= S_k(\lambda_1 v_1) \\[2mm]
&= S_k(T v_1) = (S_k T)(v_1) = (T S_k)(v_1) \\[2mm]
&= T(S_k v_1) = T v_k = \lambda_k v_k \tag{6}
\end{align}
$$
Adding $-( \lambda_k v_k ) = (-\lambda_k) v_k$ via [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector-space arithmetic]] to both sides of step 6 and applying scalar distributivity in $V$ yields:
$$
\begin{gather}
(\lambda_1 - \lambda_k) v_k = 0_V \tag{7}
\end{gather}
$$
Because $(v_k)$ is a length-$1$ sublist of the linearly independent list $v_1, \dots, v_n$, [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]] guarantee $v_k \neq 0_V$. Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector-space arithmetic]] to step 7 therefore forces $\lambda_1 - \lambda_k = 0_{\mathbb{F}}$, whence $\lambda_k = \lambda_1$ for every $k \in \{2, \dots, n\}$.

3. **Conclusion:** Set $\lambda := \lambda_1 \in \mathbb{F}$. By step 5 and $\lambda_k = \lambda$, every basis vector satisfies $T v_k = \lambda v_k = (\lambda I_V)(v_k)$ for all $k \in \{1, \dots, n\}$. By the uniqueness clause of the [[Proof of the Linear Map Lemma|Linear Map Lemma]], $T = \lambda I_V$.
$$\textbf{Q.E.D.}$$
