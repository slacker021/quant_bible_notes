---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $v \in V$ be an arbitrary vector. Because [[Chapter 1 - Span and Linear Independence|the span of any list of vectors is a subspace]], each Krylov set $\mathcal{K}_m(T, v) := \operatorname{span}(v, Tv, \dots, T^{m-1}v)$ ($m \ge 1$) is a subspace of $V$, and by [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|the existence and uniqueness of the minimal polynomial]], $T$ possesses a unique minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with $T(x_1, x_2) := (x_2, x_1 + x_2)$ and $v := (1_{\mathbb{F}}, 0_{\mathbb{F}})$—where $v, Tv = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ is a basis of $\mathbb{F}^2$, $\mathcal{K}_m(T, v) = \mathbb{F}^2$ for all $m \ge 2$, and $-v - Tv = -T^2 v$ uniquely determines $p_T(z) = z^2 - z - 1_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all three parts simultaneously.

---
### Parts 1 and 2 (Invariance of $\mathcal{K}_n(T, v)$ and Stabilization for $m \ge n - 1$)
Consider two exhaustive cases for the vector $v \in V$:

1. **Case $v = 0_V$:** By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] and induction on $j \ge 0$, $T^j(0_V) = 0_V$ for every integer $j \ge 0$. Hence $\mathcal{K}_m(T, 0_V) = \operatorname{span}(0_V, \dots, 0_V) = \{0_V\}$ for every integer $m \ge 1$. In particular, $\mathcal{K}_n(T, 0_V) = \{0_V\}$ is [[Proof of Canonical Invariant Subspaces of a Linear Operator|invariant under $T$]], and $\mathcal{K}_{m+1}(T, 0_V) = \{0_V\} = \mathcal{K}_n(T, 0_V)$ for every integer $m \ge n - 1$.

2. **Case $v \neq 0_V$:** Consider the $(n + 1)$-element list $v, Tv, \dots, T^n v$. Because $n + 1 > n = \dim V$, this list is [[Proof of Invariance of Basis Length|linearly dependent]] (as [[Chapter 1 - Span and Linear Independence|spanning lists cannot be shorter than linearly independent lists]]). Because $v \neq 0_V$, the singleton list $v$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]]. By the [[Proof of the Linear Dependence Lemma|Linear Dependence Lemma]], there exists a smallest positive integer $k \in \{1, 2, \dots, n\}$ such that:
$$
\begin{gather}
T^k v \in \operatorname{span}(v, Tv, \dots, T^{k-1}v) = \mathcal{K}_k(T, v). \tag{1}
\end{gather}
   Verify first that $\mathcal{K}_k(T, v)$ is invariant under $T$. Let $u \in \mathcal{K}_k(T, v)$ be arbitrary, so there exist scalars $a_0, \dots, a_{k-1} \in \mathbb{F}$ such that $u = \sum_{j=0}^{k-1} a_j T^j v$. By linearity of $T$:
$$
\begin{gather}
Tu = \sum_{j=0}^{k-1} a_j T^{j+1}v = \begin{cases} a_0 T v & \text{if } k = 1, \\[1.5mm] \sum_{j=0}^{k-2} a_j T^{j+1}v + a_{k-1} T^k v & \text{if } k \ge 2. \end{cases} \tag{2}
\end{gather}
   In step 2, every term $T^{j+1}v$ for $0 \le j \le k - 2$ is one of the generators of $\mathcal{K}_k(T, v)$, and $T^k v \in \mathcal{K}_k(T, v)$ by step 1. Because $\mathcal{K}_k(T, v)$ is a subspace of $V$, step 2 places $Tu \in \mathcal{K}_k(T, v)$. Thus $\mathcal{K}_k(T, v)$ is invariant under $T$.

   Next prove by induction on $j \ge 0$ that $T^j v \in \mathcal{K}_k(T, v)$ for all integers $j \ge 0$: the base case $j = 0$ holds because $v \in \mathcal{K}_k(T, v)$, and if $T^j v \in \mathcal{K}_k(T, v)$, then $T$-invariance of $\mathcal{K}_k(T, v)$ forces $T^{j+1}v = T(T^j v) \in \mathcal{K}_k(T, v)$.

   Now let $m \ge k - 1$ be any integer (in particular, $m = n - 1$ and every $m \ge n - 1$ satisfy $m \ge k - 1$ because $k \le n$). Because every generator of $\mathcal{K}_k(T, v)$ appears in $v, Tv, \dots, T^m v$, $\mathcal{K}_k(T, v) \subseteq \mathcal{K}_{m+1}(T, v)$; conversely, because $T^j v \in \mathcal{K}_k(T, v)$ for all $0 \le j \le m$ and $\mathcal{K}_k(T, v)$ is a subspace, $\mathcal{K}_{m+1}(T, v) \subseteq \mathcal{K}_k(T, v)$. Hence:
$$
\begin{gather}
\mathcal{K}_{m+1}(T, v) = \mathcal{K}_k(T, v) \qquad \text{for every integer } m \ge k - 1. \tag{3}
\end{gather}
   Setting $m = n - 1$ in step 3 gives $\mathcal{K}_n(T, v) = \mathcal{K}_k(T, v)$, proving that $\mathcal{K}_n(T, v)$ is invariant under $T$ (Part 1), and then step 3 yields $\mathcal{K}_{m+1}(T, v) = \mathcal{K}_k(T, v) = \mathcal{K}_n(T, v)$ for every integer $m \ge n - 1$ (Part 2).

---
### Part 3 (Single-Vector Minimal Polynomial Criterion)
Assume that the vector equation:
$$
\begin{gather}
c_0 v + c_1 Tv + \cdots + c_{n-1} T^{n-1}v = -T^n v \tag{4}
\end{gather}
admits a unique solution $(c_0, c_1, \dots, c_{n-1}) \in \mathbb{F}^n$.

First prove that the list $v, Tv, \dots, T^{n-1}v$ is linearly independent in $V$. Suppose $d_0, \dots, d_{n-1} \in \mathbb{F}$ satisfy $\sum_{j=0}^{n-1} d_j T^j v = 0_V$. Adding this equality to step 4 gives:
$$
\begin{gather}
\sum_{j=0}^{n-1} (c_j + d_j) T^j v = -T^n v. \tag{5}
\end{gather}
By uniqueness of the solution to step 4, step 5 forces $c_j + d_j = c_j$, whence $d_j = 0_{\mathbb{F}}$ for every $j \in \{0, \dots, n - 1\}$. Thus $v, Tv, \dots, T^{n-1}v$ is a linearly independent list of length $n = \dim V$, so by [[Chapter 3 - Dimension|Linearly Independent Lists of Full Length Are Bases]] (established via [[Proof of Invariance of Basis Length|invariance of basis length]]), $v, Tv, \dots, T^{n-1}v$ is a basis of $V$.

Define the monic degree-$n$ polynomial $q \in \mathcal{P}(\mathbb{F})$ by $q(z) := c_0 + c_1 z + \cdots + c_{n-1} z^{n-1} + z^n$. By step 4, $q(T)v = 0_V$. For every $k \in \{0, 1, \dots, n - 1\}$, [[Proof of Algebraic Properties of Operator Polynomial Evaluation|commutativity of operator polynomial evaluation]] and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yield:
$$
\begin{gather}
q(T)(T^k v) = T^k\big(q(T)v\big) = T^k(0_V) = 0_V. \tag{6}
\end{gather}
Because $q(T)$ vanishes on every vector of the basis $v, Tv, \dots, T^{n-1}v$ of $V$ by step 6, the [[Proof of the Linear Map Lemma|Linear Map Lemma]] implies $q(T) = 0_{\mathcal{L}(V)}$.

Finally, let $p_T$ be the minimal polynomial of $T$, with $m := \deg p_T \le n$ by the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|degree bound on the minimal polynomial]]. Suppose for contradiction that $m < n$, and write $p_T(z) = \sum_{j=0}^m b_j z^j$ with $b_m = 1_{\mathbb{F}}$. Because $p_T(T) = 0_{\mathcal{L}(V)}$:
$$
\begin{gather}
0_V = p_T(T)v = \sum_{j=0}^m b_j T^j v + \sum_{j=m+1}^{n-1} 0_{\mathbb{F}}\, T^j v, \tag{7}
\end{gather}
where the second sum is empty if $m = n - 1$. Because $b_m = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, step 7 gives a nontrivial linear relation among the basis vectors $v, Tv, \dots, T^{n-1}v$, contradicting their linear independence. Therefore $\deg p_T = n = \deg q$. Because both $p_T$ and $q$ are monic polynomials of the smallest degree annihilating $T$, [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|uniqueness of the minimal polynomial]] gives $p_T = q$.
$$\textbf{Q.E.D.}$$
