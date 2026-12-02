---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a nilpotent operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), meaning there exists a positive integer $m \ge 1$ such that $N^m = 0_{\mathcal{L}(V)}$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $\dim V = 2$, $N \neq 0_{\mathcal{L}(V)}$, and $N^2 = 0_{\mathcal{L}(V)}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$, so $N^0 = I_V = 0_{\mathcal{L}(V)}$.

---
### Ascending Chain of Null Spaces ($n \ge 1$)
Assume now that $n \ge 1$, and define $N^0 := I_V$. For every integer $k \ge 0$, $\ker N^k$ is a subspace of $V$ ([[Chapter 2 - Null Spaces and Ranges]]) satisfying:
$$
\begin{gather}
\{0_V\} = \ker N^0 \subseteq \ker N^1 \subseteq \ker N^2 \subseteq \cdots \subseteq V. \tag{1}
\end{gather}
$$
Indeed, if $v \in \ker N^k$, then $N^{k+1}v = N(N^k v) = N(0_V) = 0_V$ ([[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), so $v \in \ker N^{k+1}$.

Next, observe that if $\ker N^k = \ker N^{k+1}$ for some integer $k \ge 0$, then $\ker N^{k+1} = \ker N^{k+2}$. To verify this, let $v \in \ker N^{k+2}$; then $N^{k+1}(Nv) = N^{k+2}v = 0_V$, so $Nv \in \ker N^{k+1} = \ker N^k$, which yields $N^{k+1}v = N^k(Nv) = 0_V$ and hence $v \in \ker N^{k+1}$. By induction on $j \ge k$, it follows that:
$$
\begin{gather}
\ker N^k = \ker N^{k+1} \implies \ker N^j = \ker N^k \quad \text{for all } j \ge k. \tag{2}
\end{gather}
$$

---
### Dimension Count and Stabilization
Suppose for the sake of contradiction that $N^n \neq 0_{\mathcal{L}(V)}$, which is equivalent to $\ker N^n \neq V$. If $\ker N^k = \ker N^{k+1}$ held for some $k \in \{0, 1, \dots, n - 1\}$, then step 2 applied with $j := \max\{m, n\}$ would give $\ker N^m = \ker N^k \subseteq \ker N^n \subsetneq V$, contradicting $N^m = 0_{\mathcal{L}(V)}$ (which forces $\ker N^m = V$). Therefore, every inclusion up to index $n$ in step 1 must be strict:
$$
\begin{gather}
\ker N^0 \subsetneq \ker N^1 \subsetneq \ker N^2 \subsetneq \cdots \subsetneq \ker N^n. \tag{3}
\end{gather}
$$
Because a proper subspace of a finite-dimensional vector space has strictly smaller dimension than the ambient subspace ([[Chapter 3 - Dimension]]), step 3 produces the strict integer chain:
$$
\begin{gather}
0 = \dim \ker N^0 < \dim \ker N^1 < \dim \ker N^2 < \cdots < \dim \ker N^n. \tag{4}
\end{gather}
$$
By induction on $k \in \{0, 1, \dots, n\}$, step 4 forces $\dim \ker N^k \ge k$, and in particular $\dim \ker N^n \ge n = \dim V$. Because $\ker N^n \subseteq V$ and $\dim \ker N^n = \dim V$, [[Chapter 3 - Dimension]] forces $\ker N^n = V$, contradicting $\ker N^n \neq V$.

Consequently, $\ker N^n = V$, meaning $N^n v = 0_V$ for all $v \in V$, and hence $N^n = 0_{\mathcal{L}(V)}$.
$$\textbf{Q.E.D.}$$