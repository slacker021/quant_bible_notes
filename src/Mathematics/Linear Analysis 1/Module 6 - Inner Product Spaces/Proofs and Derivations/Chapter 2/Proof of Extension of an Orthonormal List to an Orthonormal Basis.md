---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with dimension $n := \dim V \ge 0$, [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|\cdot\|$, and let $e_1, \dots, e_m$ ($m \ge 0$) be an [[Chapter 2 - Orthonormal Bases|orthonormal list]] of vectors in $V$. Taking $V = \mathbb{F}^3$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] and $m = 1$ with $e_1 := (1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}})$—which has $\|e_1\| = 1$ and extends to the standard orthonormal basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})$ of $\mathbb{F}^3$—supplies an explicit non-degenerate witness satisfying all hypotheses.

---
### Boundary Cases ($\dim V = 0$ or $m = 0$)
1. **Zero-Dimensional Space ($\dim V = 0$):** By the [[Chapter 3 - Dimension|definition of dimension]], $V$ admits a basis of length $0$—necessarily the empty list $()$—so by the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]], $V = \operatorname{span}(()) = \{0_V\}$. Because [[Proof of Elementary Properties of the Induced Norm|the induced norm satisfies]] $\|0_V\| = 0 \neq 1$, no vector in $V$ has norm $1$, so the only orthonormal list in $V$ is the empty list $()$ ($m = 0$). The empty list is vacuously orthonormal and is a basis of $\{0_V\}$, hence already an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$.
2. **Empty Orthonormal List in Positive Dimension ($\dim V = n \ge 1$ and $m = 0$):** Since [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|every finite-dimensional inner product space has an orthonormal basis]], $V$ possesses an orthonormal basis $u_1, \dots, u_n$, which extends the empty list $()$.

Assume henceforth that $n := \dim V \ge 1$ and $m \ge 1$.

---
### Basis Extension and Gram–Schmidt Preservation ($n \ge 1$, $m \ge 1$)
Since [[Proof of Linear Independence of Orthonormal Lists|every orthonormal list is linearly independent]], the list $e_1, \dots, e_m$ is linearly independent in $V$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending this linearly independent list to a basis]] yields $r \ge 0$ vectors $v_1, \dots, v_r \in V$ (the appended sublist being empty if $r = 0$) extending $e_1, \dots, e_m$ to a basis of $V$. By [[Proof of Invariance of Basis Length|invariance of basis length]], this basis has length $m + r = n = \dim V$ (so $r = n - m \ge 0$ and $m \le n$); denoting this basis by
$$
\begin{gather}
w_1, \dots, w_n := e_1, \dots, e_m, v_1, \dots, v_r, \tag{1}
\end{gather}
$$
it follows in particular that the list in step 1 is [[Chapter 2 - Bases|linearly independent]] of length $n$.

- **Subcase $r = 0$ ($m = n$):** The list $e_1, \dots, e_m$ is already an orthonormal list of length $n = \dim V$, so [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|any full-length orthonormal list is an orthonormal basis]], establishing that $e_1, \dots, e_m$ is an orthonormal basis of $V$.
- **Subcase $r \ge 1$ ($m < n$):** Apply the [[Proof of the Gram-Schmidt Procedure|Gram–Schmidt procedure]] to the linearly independent list $w_1, \dots, w_n$ in step 1 to construct auxiliary orthogonal vectors $f_1, \dots, f_n \in V$ and an orthonormal list $\tilde{e}_1, \dots, \tilde{e}_n$ in $V$ defined inductively by $f_1 := w_1$,
$$
\begin{gather}
f_k := w_k - \sum_{j=1}^{k-1} \frac{\langle w_k, f_j \rangle}{\|f_j\|^2} f_j \quad (2 \le k \le n), \qquad \tilde{e}_k := \frac{f_k}{\|f_k\|} \quad (1 \le k \le n). \tag{2}
\end{gather}
$$
  Prove by strong induction on $k \in \{1, \dots, m\}$ that $f_k = e_k$ and $\tilde{e}_k = e_k$:
  - *Base Case ($k = 1$):* By step 1 and step 2, $f_1 = w_1 = e_1$. Because $e_1, \dots, e_m$ is orthonormal, $\|f_1\| = \|e_1\| = 1$, whence $\tilde{e}_1 = f_1 / \|f_1\| = e_1$.
  - *Inductive Step ($2 \le k \le m$):* Assume $f_j = e_j$ for all $j \in \{1, \dots, k-1\}$. Then $\|f_j\|^2 = \|e_j\|^2 = 1$, and [[Chapter 2 - Orthonormal Bases|orthonormality]] of $e_1, \dots, e_m$ yields $\langle w_k, f_j \rangle = \langle e_k, e_j \rangle = 0_{\mathbb{F}}$ for every $j \in \{1, \dots, k-1\}$. Substituting these values into step 2 produces
$$
\begin{gather}
f_k = e_k - \sum_{j=1}^{k-1} \frac{0_{\mathbb{F}}}{1} e_j = e_k, \tag{3}
\end{gather}
$$
    and since $\|f_k\| = \|e_k\| = 1$, step 2 gives $\tilde{e}_k = f_k / \|f_k\| = e_k$, closing the induction.

Consequently, $\tilde{e}_j = e_j$ for every $j \in \{1, \dots, m\}$, so the Gram–Schmidt output is the orthonormal list
$$
\begin{gather}
e_1, \dots, e_m, \tilde{e}_{m+1}, \dots, \tilde{e}_n \tag{4}
\end{gather}
$$
of length $n = \dim V$ in $V$. Since [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|full-length orthonormal lists are orthonormal bases]], the list in step 4 is an orthonormal basis of $V$ extending $e_1, \dots, e_m$.
$$\textbf{Q.E.D.}$$
