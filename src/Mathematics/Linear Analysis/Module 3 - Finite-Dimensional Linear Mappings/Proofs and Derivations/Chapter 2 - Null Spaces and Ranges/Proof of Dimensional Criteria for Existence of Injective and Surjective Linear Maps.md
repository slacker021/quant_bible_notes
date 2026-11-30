---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]). Because $V$ and $W$ are finite-dimensional, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]] ensure that $\dim V$ and $\dim W$ are well-defined nonnegative integers. Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $\dim \mathbb{F}^2 = 2$ and the identity operator $I_{\mathbb{F}^2} \in \mathcal{L}(\mathbb{F}^2)$—which is simultaneously injective and surjective—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
There exists an injective linear map $T \in \mathcal{L}(V, W)$ if and only if $\dim V \le \dim W$.

##### Forward Direction
Assume that there exists an injective linear map $T \in \mathcal{L}(V, W)$ ([[Chapter 2 - Null Spaces and Ranges]]). Suppose for contradiction that $\dim V > \dim W$. By [[Proof of Non-Injectivity of Linear Maps to Lower-Dimensional Spaces]], no linear map from $V$ to $W$ can be injective, contradicting the injectivity of $T$. Hence $\dim V \le \dim W$.

##### Converse Direction
Assume conversely that $n := \dim V \le \dim W =: m$.

- **Boundary Case ($\dim V = 0$, including $\dim W = 0$):** Here $n = 0$ and $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification]]. Set $T := 0_{\mathcal{L}(\{0_V\}, W)} \in \mathcal{L}(V, W)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Because $\operatorname{null} T \subseteq V = \{0_V\}$ and $0_V \in \operatorname{null} T$ ([[Proof that the Null Space Is a Subspace]]), $\operatorname{null} T = \{0_V\}$, so [[Proof of Null-Space Criterion for Injectivity]] certifies that $T$ is injective.
- **General Case ($1 \le \dim V \le \dim W$):** Here $1 \le n \le m$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]], choose a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_m$ of $W$. Applying [[Proof of the Linear Map Lemma]] yields a unique linear map $T \in \mathcal{L}(V, W)$ satisfying:
$$
\begin{gather}
Tv_k := w_k \qquad \text{for every } k \in \{1, \dots, n\} \tag{1}
\end{gather}
$$
Let $v \in \operatorname{null} T$ be arbitrary. By [[Proof of the Unique Representation Criterion for a Basis]], there exist unique scalars $c_1, \dots, c_n \in \mathbb{F}$ such that $v = \sum_{k=1}^n c_k v_k$. Applying Proposition 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] and step 1 gives:
$$
\begin{gather}
0_W = Tv = T\!\left(\sum_{k=1}^n c_k v_k\right) = \sum_{k=1}^n c_k (Tv_k) = \sum_{k=1}^n c_k w_k \tag{2}
\end{gather}
$$
Because $w_1, \dots, w_n$ is a sublist of the basis $w_1, \dots, w_m$ of $W$, Proposition 3 of [[Proof of Elementary Characterizations of Linear Independence]] ensures that $w_1, \dots, w_n$ is linearly independent in $W$. Step 2 therefore forces $c_1 = \cdots = c_n = 0_{\mathbb{F}}$, whence $v = \sum_{k=1}^n 0_{\mathbb{F}} v_k = 0_V$ (Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]]). Thus $\operatorname{null} T = \{0_V\}$, and [[Proof of Null-Space Criterion for Injectivity]] certifies that $T$ is injective.

---
# Proposition 2
There exists a surjective linear map $T \in \mathcal{L}(V, W)$ if and only if $\dim V \ge \dim W$.

##### Forward Direction
Assume that there exists a surjective linear map $T \in \mathcal{L}(V, W)$ ([[Chapter 2 - Null Spaces and Ranges]]). Suppose for contradiction that $\dim V < \dim W$. By [[Proof of Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces]], no linear map from $V$ to $W$ can be surjective, contradicting the surjectivity of $T$. Hence $\dim V \ge \dim W$.

##### Converse Direction
Assume conversely that $n := \dim V \ge \dim W =: m$.

- **Boundary Case ($\dim W = 0$, including $\dim V = 0$):** Here $m = 0$ and $W = \{0_W\}$ by [[Proof of Uniqueness of Basis Classification]]. Set $T := 0_{\mathcal{L}(V, \{0_W\})} \in \mathcal{L}(V, W)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Because $0_V \in V$ and $T(0_V) = 0_W$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), $\{0_W\} \subseteq \operatorname{range} T \subseteq W = \{0_W\}$, forcing $\operatorname{range} T = W$. Thus $T$ is surjective ([[Chapter 2 - Null Spaces and Ranges]]).
- **General Case ($\dim V \ge \dim W \ge 1$):** Here $n \ge m \ge 1$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]], choose a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_m$ of $W$. Applying [[Proof of the Linear Map Lemma]] yields a unique linear map $T \in \mathcal{L}(V, W)$ satisfying:
$$
\begin{gather}
Tv_k := w_k \quad (1 \le k \le m), \qquad Tv_k := 0_W \quad (m + 1 \le k \le n) \tag{3}
\end{gather}
$$
(where the second condition is vacuous when $n = m$). By step 3, $w_k = Tv_k \in \operatorname{range} T$ for every $k \in \{1, \dots, m\}$. Because $\operatorname{range} T$ is a subspace of $W$ ([[Proof that the Range Is a Subspace]]) containing the spanning list $w_1, \dots, w_m$ of $W$, [[Proof that Span is the Smallest Containing Subspace]] yields:
$$
\begin{gather}
W = \operatorname{span}(w_1, \dots, w_m) \subseteq \operatorname{range} T \subseteq W \tag{4}
\end{gather}
$$
Step 4 forces $\operatorname{range} T = W$, certifying that $T$ is surjective ([[Chapter 2 - Null Spaces and Ranges]]).
$$\textbf{Q.E.D.}$$