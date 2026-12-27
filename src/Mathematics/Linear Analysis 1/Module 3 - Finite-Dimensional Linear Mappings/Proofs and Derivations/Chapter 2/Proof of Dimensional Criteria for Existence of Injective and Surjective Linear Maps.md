---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$. Because $V$ and $W$ are finite-dimensional, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]] and [[Proof of Invariance of Basis Length|every basis has the same length]], so $\dim V$ and $\dim W$ are well-defined nonnegative integers. Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$—a [[Proof of Algebraic Properties of Fn|vector space]] with $\dim \mathbb{F}^2 = 2$—and the identity operator $I_{\mathbb{F}^2} \in \mathcal{L}(\mathbb{F}^2)$, which is simultaneously injective and surjective, supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
There exists an injective linear map $T \in \mathcal{L}(V, W)$ if and only if $\dim V \le \dim W$.

##### Forward Direction
Assume that there exists an [[Chapter 2 - Null Spaces and Ranges|injective linear map]] $T \in \mathcal{L}(V, W)$. Suppose for contradiction that $\dim V > \dim W$. Because [[Proof of Non-Injectivity of Linear Maps to Lower-Dimensional Spaces|no linear map from a higher-dimensional space to a lower-dimensional space can be injective]], $T$ cannot be injective, a contradiction. Hence $\dim V \le \dim W$.

##### Converse Direction
Assume conversely that $n := \dim V \le \dim W =: m$.

- **Boundary Case ($\dim V = 0$, including $\dim W = 0$):** Here $n = 0$ and $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification|the zero-dimensional space characterization]]. Set $T := 0_{\mathcal{L}(\{0_V\}, W)} \in \mathcal{L}(V, W)$, the [[Chapter 1 - Vector Space of Linear Maps|zero linear map]]. Because $\operatorname{null} T \subseteq V = \{0_V\}$ and $0_V \in \operatorname{null} T$ as [[Proof that the Null Space Is a Subspace|the null space is a subspace]], $\operatorname{null} T = \{0_V\}$, so [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]] certifies that $T$ is injective.
- **General Case ($1 \le \dim V \le \dim W$):** Here $1 \le n \le m$. Since [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|bases exist]] and [[Proof of Invariance of Basis Length|have invariant length]], choose a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_m$ of $W$. By [[Proof of the Linear Map Lemma|the linear map lemma]], there is a unique linear map $T \in \mathcal{L}(V, W)$ satisfying:
$$
\begin{gather}
Tv_k := w_k \qquad \text{for every } k \in \{1, \dots, n\} \tag{1}
\end{gather}
$$
Let $v \in \operatorname{null} T$ be arbitrary. By [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]], there exist unique scalars $c_1, \dots, c_n \in \mathbb{F}$ such that $v = \sum_{k=1}^n c_k v_k$. Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve linear combinations]], step 1 gives:
$$
\begin{gather}
0_W = Tv = T\!\left(\sum_{k=1}^n c_k v_k\right) = \sum_{k=1}^n c_k (Tv_k) = \sum_{k=1}^n c_k w_k \tag{2}
\end{gather}
$$
Because $w_1, \dots, w_n$ is a sublist of the basis $w_1, \dots, w_m$ of $W$, [[Proof of Elementary Characterizations of Linear Independence|any sublist of a linearly independent list is linearly independent]], so $w_1, \dots, w_n$ is linearly independent in $W$. Step 2 therefore forces $c_1 = \cdots = c_n = 0_{\mathbb{F}}$, whence $v = \sum_{k=1}^n 0_{\mathbb{F}} v_k = 0_V$ since [[Proof of Elementary Arithmetic Properties of Vector Spaces|scaling by the zero scalar yields the additive identity]]. Because $v \in \operatorname{null} T$ was arbitrary and $0_V \in \operatorname{null} T$ as [[Proof that the Null Space Is a Subspace|the null space is a subspace]], $\operatorname{null} T = \{0_V\}$, and [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]] certifies that $T$ is injective.

---
# Proposition 2
There exists a surjective linear map $T \in \mathcal{L}(V, W)$ if and only if $\dim V \ge \dim W$.

##### Forward Direction
Assume that there exists a [[Chapter 2 - Null Spaces and Ranges|surjective linear map]] $T \in \mathcal{L}(V, W)$. Suppose for contradiction that $\dim V < \dim W$. Because [[Proof of Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces|no linear map from a lower-dimensional space to a higher-dimensional space can be surjective]], $T$ cannot be surjective, a contradiction. Hence $\dim V \ge \dim W$.

##### Converse Direction
Assume conversely that $n := \dim V \ge \dim W =: m$.

- **Boundary Case ($\dim W = 0$, including $\dim V = 0$):** Here $m = 0$ and $W = \{0_W\}$ by [[Proof of Uniqueness of Basis Classification|the zero-dimensional space characterization]]. Set $T := 0_{\mathcal{L}(V, \{0_W\})} \in \mathcal{L}(V, W)$, the [[Chapter 1 - Vector Space of Linear Maps|zero linear map]]. Because $0_V \in V$ and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve the additive identity]], $T(0_V) = 0_W$ and $\{0_W\} \subseteq \operatorname{range} T \subseteq W = \{0_W\}$, forcing $\operatorname{range} T = W$. Thus $T$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].
- **General Case ($\dim V \ge \dim W \ge 1$):** Here $n \ge m \ge 1$. Since [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|bases exist]] and [[Proof of Invariance of Basis Length|have invariant length]], choose a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_m$ of $W$. By [[Proof of the Linear Map Lemma|the linear map lemma]], there is a unique linear map $T \in \mathcal{L}(V, W)$ satisfying:
$$
\begin{gather}
Tv_k := w_k \quad (1 \le k \le m), \qquad Tv_k := 0_W \quad (m + 1 \le k \le n) \tag{3}
\end{gather}
$$
(where the second condition is vacuous when $n = m$). By step 3, $w_k = Tv_k \in \operatorname{range} T$ for every $k \in \{1, \dots, m\}$. Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $W$ containing the spanning list $w_1, \dots, w_m$ of $W$, and [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], it follows that:
$$
\begin{gather}
W = \operatorname{span}(w_1, \dots, w_m) \subseteq \operatorname{range} T \subseteq W \tag{4}
\end{gather}
$$
Step 4 forces $\operatorname{range} T = W$, certifying that $T$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].
$$\textbf{Q.E.D.}$$