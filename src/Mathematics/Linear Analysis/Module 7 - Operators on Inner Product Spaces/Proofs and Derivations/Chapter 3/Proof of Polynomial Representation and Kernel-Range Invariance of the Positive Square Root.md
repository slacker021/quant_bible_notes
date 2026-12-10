---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|v\| := \sqrt{\langle v, v \rangle}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|positive operator]]. By the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]] and the [[Proof of Uniqueness of the Positive Square Root|uniqueness of the positive square root]], $T$ possesses a unique positive square root $\sqrt{T} \in \mathcal{L}(V)$, which is self-adjoint ($(\sqrt{T})^* = \sqrt{T}$) and satisfies $(\sqrt{T})^2 = T$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (4x_1, 0)$—which is positive with unique positive square root $\sqrt{T}(x_1, x_2) = (2x_1, 0)$, $\operatorname{null} \sqrt{T} = \operatorname{null} T = \operatorname{span}((0, 1))$, $\operatorname{range} \sqrt{T} = \operatorname{range} T = \operatorname{span}((1, 0))$, and $\sqrt{T} = p(T)$ for $p(z) := \frac{1}{2} z \in \mathcal{P}(\mathbb{R})$—supplies an explicit **Non-Vacuity Witness** satisfying all conclusions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T = \sqrt{T} = 0_{\mathcal{L}(\{0_V\})}$. Then $\operatorname{null} \sqrt{T} = \{0_V\} = \operatorname{null} T$, $\operatorname{range} \sqrt{T} = \{0_V\} = \operatorname{range} T$, and the zero polynomial $p(z) := 0 \in \mathcal{P}(\mathbb{R})$ satisfies $p(T) = 0_{\mathcal{L}(\{0_V\})} = \sqrt{T}$. Assume henceforth that $n := \dim V \ge 1$.

---
### Polynomial Representation ($\exists p \in \mathcal{P}(\mathbb{R})$ with $\sqrt{T} = p(T)$)
Because $T$ is positive, $T$ is self-adjoint (and hence normal when $\mathbb{F} = \mathbb{C}$) and all eigenvalues of $T$ are [[Proof of Equivalent Characterizations of Positive Operators|nonnegative real numbers]]. Applying [[Proof of The Real Spectral Theorem|the real spectral theorem]] (when $\mathbb{F} = \mathbb{R}$) or [[Proof of The Complex Spectral Theorem|the complex spectral theorem]] (when $\mathbb{F} = \mathbb{C}$) yields an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$, with corresponding nonnegative real eigenvalues $\lambda_1, \dots, \lambda_n \ge 0$:
$$
\begin{gather}
Te_k = \lambda_k e_k \qquad \forall k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
As established in [[Proof of Uniqueness of the Positive Square Root|step 4 of the uniqueness proof]], the unique positive square root $\sqrt{T}$ acts on each eigenvector $e_k$ by:
$$
\begin{gather}
\sqrt{T} e_k = \sqrt{\lambda_k} e_k \qquad \forall k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
Let $\{\mu_1, \dots, \mu_m\}$ ($1 \le m \le n$) be the set of distinct values in $\{\lambda_1, \dots, \lambda_n\}$, so $\mu_1, \dots, \mu_m \in \mathbb{R}$ are pairwise distinct and $\mu_j \ge 0$ for every $j \in \{1, \dots, m\}$. Define a polynomial $p \in \mathcal{P}(\mathbb{R})$ with real coefficients as follows:
- If $m = 1$, set $p(z) := \sqrt{\mu_1} \in \mathcal{P}(\mathbb{R})$, which satisfies $p(\mu_1) = \sqrt{\mu_1}$.
- If $m \ge 2$, define the Lagrange interpolation polynomial:
$$
\begin{gather}
p(z) := \sum_{j=1}^m \sqrt{\mu_j} \prod_{\substack{1 \le i \le m \\ i \neq j}} \frac{z - \mu_i}{\mu_j - \mu_i} \in \mathcal{P}(\mathbb{R}). \tag{3}
\end{gather}
$$
Because $\mu_1, \dots, \mu_m \in \mathbb{R}$ are pairwise distinct, every denominator $\mu_j - \mu_i$ ($i \neq j$) in step 3 is a nonzero real number, and every $\sqrt{\mu_j}$ is real; hence $p \in \mathcal{P}(\mathbb{R})$ is well-defined. Evaluating step 3 at any $\mu_r$ ($r \in \{1, \dots, m\}$), the product $\prod_{i \neq j} \frac{\mu_r - \mu_i}{\mu_j - \mu_i}$ equals $0$ when $j \neq r$ (since the factor $i = r$ vanishes) and equals $1$ when $j = r$. Thus $p(\mu_r) = \sqrt{\mu_r}$ for every $r \in \{1, \dots, m\}$, and consequently:
$$
\begin{gather}
p(\lambda_k) = \sqrt{\lambda_k} \qquad \forall k \in \{1, \dots, n\}. \tag{4}
\end{gather}
$$
From step 1, induction on $d \in \mathbb{Z}_{\ge 0}$ gives $T^d e_k = \lambda_k^d e_k$ for all $d \ge 0$ (with $T^0 = I_V$ and $\lambda_k^0 = 1$). Writing $p(z) = \sum_{d=0}^D c_d z^d$ ($c_d \in \mathbb{R}$) and using linearity of $e_k$-evaluation together with steps 2 and 4 yields:
$$
p(T) e_k = \sum_{d=0}^D c_d T^d e_k = \left(\sum_{d=0}^D c_d \lambda_k^d\right) e_k = p(\lambda_k) e_k = \sqrt{\lambda_k} e_k = \sqrt{T} e_k \qquad \forall k \in \{1, \dots, n\}.
$$
Because $p(T)$ and $\sqrt{T}$ agree on every vector of the basis $(e_1, \dots, e_n)$ of $V$, the [[Chapter 1 - Vector Space of Linear Maps|linear map lemma]] implies $\sqrt{T} = p(T)$ for $p \in \mathcal{P}(\mathbb{R})$.

---
### Kernel Invariance ($\operatorname{null} \sqrt{T} = \operatorname{null} T$)
Let $v \in \operatorname{null} \sqrt{T}$, so $\sqrt{T} v = 0_V$. Applying $\sqrt{T}$ gives $Tv = \sqrt{T}(\sqrt{T} v) = \sqrt{T}(0_V) = 0_V$, so $v \in \operatorname{null} T$. Hence $\operatorname{null} \sqrt{T} \subseteq \operatorname{null} T$.

Conversely, let $v \in \operatorname{null} T$, so $Tv = 0_V$. Using self-adjointness of $\sqrt{T}$ ($(\sqrt{T})^* = \sqrt{T}$) and $(\sqrt{T})^2 = T$:
$$
\|\sqrt{T} v\|^2 = \langle \sqrt{T} v, \sqrt{T} v \rangle = \langle (\sqrt{T})^* \sqrt{T} v, v \rangle = \langle \sqrt{T} \sqrt{T} v, v \rangle = \langle Tv, v \rangle = \langle 0_V, v \rangle = 0.
$$
By [[Chapter 1 - Inner Products and Norms|positive-definiteness of the norm]], $\|\sqrt{T} v\|^2 = 0$ implies $\sqrt{T} v = 0_V$, so $v \in \operatorname{null} \sqrt{T}$. Thus $\operatorname{null} T \subseteq \operatorname{null} \sqrt{T}$, establishing $\operatorname{null} \sqrt{T} = \operatorname{null} T$.

---
### Range Invariance ($\operatorname{range} \sqrt{T} = \operatorname{range} T$)
Let $w \in \operatorname{range} T$, so $w = Tv$ for some $v \in V$. Then $w = \sqrt{T}(\sqrt{T} v) \in \operatorname{range} \sqrt{T}$, which shows that $\operatorname{range} T$ is a subspace of $\operatorname{range} \sqrt{T}$.

Because $V$ is finite-dimensional, the [[Chapter 3 - Null Spaces and Ranges|Fundamental Theorem of Linear Maps]] applies to both $\sqrt{T}$ and $T$. Combining this with the kernel equality $\operatorname{null} \sqrt{T} = \operatorname{null} T$ established above gives:
$$
\dim \operatorname{range} \sqrt{T} = \dim V - \dim \operatorname{null} \sqrt{T} = \dim V - \dim \operatorname{null} T = \dim \operatorname{range} T.
$$
Because $\operatorname{range} T \subseteq \operatorname{range} \sqrt{T}$ and both subspaces have the same finite dimension, $\operatorname{range} \sqrt{T} = \operatorname{range} T$.
$$\textbf{Q.E.D.}$$