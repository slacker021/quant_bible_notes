---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$ such that $W \neq \{0_W\}$, and let $v_1, \dots, v_m$ be a linearly dependent list of length $m \ge 0$ in $V$. Because the empty list $()$ is linearly independent by definition, linear dependence of $v_1, \dots, v_m$ forces $m \ge 1$. Taking $V = \mathbb{F}$ and $W = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over the scalar field]] $\mathbb{F}$ (where $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ ensures $W \neq \{0_{\mathbb{F}}\}$) with the linearly dependent list $v_1 = 1_{\mathbb{F}}, v_2 = 1_{\mathbb{F}}$ and target vectors $w_1 = 1_{\mathbb{F}}, w_2 = 0_{\mathbb{F}}$ furnishes an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Selection of a Nonzero Target Vector
Because $W \neq \{0_W\}$ and $0_W \in W$ (by [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive identity]]), the complement $W \setminus \{0_W\}$ is non-empty. Choose a nonzero vector:
$$
\begin{gather}
w \in W \setminus \{0_W\} \tag{1}
\end{gather}
$$

---
### Case 1: Some Entry Equals $0_V$
Suppose first that $v_r = 0_V$ for some index $r \in \{1, \dots, m\}$. Define $w_1, \dots, w_m \in W$ by $w_r := w$ from step 1 and $w_k := 0_W$ for every $k \in \{1, \dots, m\} \setminus \{r\}$. If a [[Chapter 1 - Vector Space of Linear Maps|linear map]] $T \in \mathcal{L}(V, W)$ satisfied $T v_k = w_k$ for all $k \in \{1, \dots, m\}$, then [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] would yield:
$$
\begin{gather}
w = w_r = T v_r = T(0_V) = 0_W \tag{2}
\end{gather}
$$
Step 2 contradicts step 1 ($w \neq 0_W$). Hence no $T \in \mathcal{L}(V, W)$ satisfies $T v_k = w_k$ for all $k \in \{1, \dots, m\}$.

---
### Case 2: General Linearly Dependent List ($m \ge 1$)
Suppose more generally (covering all $m \ge 1$) that $v_1, \dots, v_m$ is linearly dependent in $V$. By definition of linear dependence, there exist scalars $a_1, \dots, a_m \in \mathbb{F}$, not all equal to $0_{\mathbb{F}}$, such that:
$$
\begin{gather}
\sum_{k=1}^m a_k v_k = 0_V \tag{3}
\end{gather}
$$
Choose an index $r \in \{1, \dots, m\}$ for which $a_r \neq 0_{\mathbb{F}}$. Define $w_1, \dots, w_m \in W$ by setting $w_r := w$ from step 1 and $w_k := 0_W$ for every $k \in \{1, \dots, m\} \setminus \{r\}$.

Proceed by contradiction and assume that there exists $T \in \mathcal{L}(V, W)$ satisfying $T v_k = w_k$ for each $k \in \{1, \dots, m\}$. Applying $T$ to step 3 via [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations]], and using [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector-space arithmetic]] ($a_k 0_W = 0_W$ for $k \neq r$), yields:
$$
\begin{gather}
0_W = T(0_V) = T\left(\sum_{k=1}^m a_k v_k\right) = \sum_{k=1}^m a_k (T v_k) = \sum_{k=1}^m a_k w_k = a_r w \tag{4}
\end{gather}
$$
Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-product property of scalar multiplication]] to step 4 forces either $a_r = 0_{\mathbb{F}}$ or $w = 0_W$, contradicting both $a_r \neq 0_{\mathbb{F}}$ and step 1. Therefore no linear map $T \in \mathcal{L}(V, W)$ satisfies $T v_k = w_k$ for every $k \in \{1, \dots, m\}$.
$$\textbf{Q.E.D.}$$
