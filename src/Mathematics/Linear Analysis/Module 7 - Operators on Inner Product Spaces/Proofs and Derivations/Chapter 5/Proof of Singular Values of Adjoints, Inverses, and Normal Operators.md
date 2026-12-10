---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, [[Chapter 1 - Inner Products and Norms|inner products]] $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$. Taking $V = W = \mathbb{C}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]] and the invertible normal operator $T(z_1, z_2) := (2 i z_1, -3 z_2)$—for which $T$ has eigenvalues $2i, -3$, $T$ and $T^*(w_1, w_2) = (-2 i w_1, -3 w_2)$ both have singular values $3, 2$ (matching $|-3|, |2i|$), and $T^{-1}(w_1, w_2) = (-\frac{i}{2} w_1, -\frac{1}{3} w_2)$ has singular values $\frac{1}{2}, \frac{1}{3}$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all three results simultaneously.

---
### Part 1: Positive Singular Values of the Adjoint $T^*$
Let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. If $T = 0_{\mathcal{L}(V, W)}$, then [[Proof of Algebraic Properties of the Adjoint|$T^* = 0_{\mathcal{L}(W, V)}$]], so both $T^* T = 0_{\mathcal{L}(V)}$ and $(T^*)^* T^* = T T^* = 0_{\mathcal{L}(W)}$ have $0$ as their sole eigenvalue (whenever $\dim V \ge 1$ or $\dim W \ge 1$), and neither $T$ nor $T^*$ has any positive singular values.

Assume now that $T \neq 0_{\mathcal{L}(V, W)}$, so $T$ has positive singular values $s_1 \ge \dots \ge s_m > 0$ with $m := \dim \operatorname{range} T \ge 1$. Then there exist orthonormal lists $(e_1, \dots, e_m)$ in $V$ and $(f_1, \dots, f_m)$ in $W$ such that:
$$
Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \qquad (\forall v \in V).
$$
By the [[Proof of Singular Value Decomposition of the Adjoint and the Pseudoinverse|singular value decomposition of the adjoint]], the adjoint $T^* \in \mathcal{L}(W, V)$ satisfies:
$$
\begin{gather}
T^* w = \sum_{k=1}^m s_k \langle w, f_k \rangle_W e_k \qquad (\forall w \in W). \tag{1}
\end{gather}
$$
Because $s_1 \ge \dots \ge s_m > 0$, $(f_1, \dots, f_m)$ is an orthonormal list in $W$, and $(e_1, \dots, e_m)$ is an orthonormal list in $V$, the [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD|uniqueness of singular values from an SVD]] applied to step 1 implies that $s_1, \dots, s_m$ are precisely the positive singular values of $T^*$. Hence $T$ and $T^*$ have the exact same positive singular values.

---
### Part 2: Singular Values of the Inverse $T^{-1}$
Suppose $T \in \mathcal{L}(V, W)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]] and has singular values $s_1 \ge \dots \ge s_n \ge 0$, where $n := \dim V$. Because $T$ is invertible, $T$ is [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|bijective]], so $\dim W = \dim \operatorname{range} T = \dim V = n$ by the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] and $\operatorname{null} T = \{0_V\}$. If $n = 0$, then $V = \{0_V\}$, $W = \{0_W\}$, and both $T$ and $T^{-1}$ have the empty list of singular values. Assume henceforth that $n \ge 1$.

Because $\operatorname{null} T = \{0_V\}$, the [[Proof of Zero-Operator Equivalence for the Adjoint and Gram Products|zero-operator equivalence for Gram products]] (or the relation $\operatorname{null}(T^* T) = \operatorname{null} T$) gives $\operatorname{null}(T^* T) = \{0_V\}$, so $0$ is not an eigenvalue of $T^* T$. Thus all $n$ singular values of $T$ are positive: $s_1 \ge \dots \ge s_n > 0$. Let
$$
Tv = \sum_{k=1}^n s_k \langle v, e_k \rangle_V f_k \qquad (\forall v \in V)
$$
be a singular value decomposition of $T$, with orthonormal lists $(e_1, \dots, e_n)$ in $V$ and $(f_1, \dots, f_n)$ in $W$. Because $T$ is invertible, the [[Proof of Algebraic Properties of the Pseudoinverse|algebraic properties of the pseudoinverse]] give $T^{-1} = T^\dagger$. Applying the [[Proof of Singular Value Decomposition of the Adjoint and the Pseudoinverse|singular value decomposition of the pseudoinverse]] therefore yields, for every $w \in W$:
$$
\begin{gather}
T^{-1} w = T^\dagger w = \sum_{k=1}^n \frac{1}{s_k} \langle w, f_k \rangle_W e_k = \sum_{j=1}^n \frac{1}{s_{n+1-j}} \langle w, f_{n+1-j} \rangle_W e_{n+1-j}. \tag{2}
\end{gather}
$$
Since $s_1 \ge \dots \ge s_n > 0$, the reciprocals satisfy $\frac{1}{s_n} \ge \dots \ge \frac{1}{s_1} > 0$, while $(f_n, \dots, f_1)$ and $(e_n, \dots, e_1)$ remain orthonormal lists in $W$ and $V$, respectively. By the [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD|uniqueness of singular values from an SVD]] applied to step 2, the positive singular values of $T^{-1}$ are $\frac{1}{s_n}, \dots, \frac{1}{s_1}$. Because there are $n = \dim W$ positive singular values and the total number of singular values of $T^{-1} \in \mathcal{L}(W, V)$ equals $\dim W = n$, the singular values of $T^{-1}$ are $\frac{1}{s_n}, \dots, \frac{1}{s_1}$.

---
### Part 3: Singular Values of Self-Adjoint and Complex Normal Operators
Suppose $T \in \mathcal{L}(V)$ is either self-adjoint (with $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$) or normal with $\mathbb{F} = \mathbb{C}$, and let $n := \dim V$. If $n = 0$, the list of eigenvalues and the list of singular values are both empty. Assume henceforth that $n \ge 1$.

If $T$ is self-adjoint, the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] for $\mathbb{F} = \mathbb{R}$ or the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] for $\mathbb{F} = \mathbb{C}$ (since every self-adjoint operator is normal) applies to $T$; if $\mathbb{F} = \mathbb{C}$ and $T$ is normal, the Complex Spectral Theorem applies directly to $T$. In either case, there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$, with
$$
T e_k = \lambda_k e_k \qquad (\forall k \in \{1, \dots, n\}),
$$
where each eigenvalue $\lambda$ of $T$ appears in $(\lambda_1, \dots, \lambda_n)$ exactly $\dim E(\lambda, T)$ times by the [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution|orthogonal direct-sum decomposition into eigenspaces]].

Because $T$ is normal in both cases, the [[Proof of Null Space, Shift, and Eigenvector Properties of Normal Operators|eigenvector properties of normal operators]] imply that $e_k$ is also an eigenvector of $T^*$ with eigenvalue $\overline{\lambda_k}$, so $T^* e_k = \overline{\lambda_k} e_k$ for all $k \in \{1, \dots, n\}$. Consequently, for each $k \in \{1, \dots, n\}$:
$$
\begin{gather}
T^* T e_k = T^*(\lambda_k e_k) = \lambda_k T^* e_k = \lambda_k \overline{\lambda_k} e_k = |\lambda_k|^2 e_k. \tag{3}
\end{gather}
$$
Thus $(e_1, \dots, e_n)$ is an orthonormal basis of $V$ consisting of eigenvectors of the positive operator $T^* T$, with corresponding eigenvalues $|\lambda_1|^2, \dots, |\lambda_n|^2$.

Let $\mu \in \mathbb{R}$ be any eigenvalue of $T^* T$. Any vector $v \in E(\mu, T^* T)$ has the [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] $v = \sum_{k=1}^n \langle v, e_k \rangle_V e_k$ in the orthonormal basis $(e_1, \dots, e_n)$. Applying $T^* T$ via step 3 gives:
$$
\sum_{k=1}^n |\lambda_k|^2 \langle v, e_k \rangle_V e_k = T^* T v = \mu v = \sum_{k=1}^n \mu \langle v, e_k \rangle_V e_k.
$$
By [[Proof of Linear Independence of Orthonormal Lists|linear independence of orthonormal lists]], $(|\lambda_k|^2 - \mu) \langle v, e_k \rangle_V = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, n\}$, so $\langle v, e_k \rangle_V = 0_{\mathbb{F}}$ whenever $|\lambda_k|^2 \neq \mu$. Conversely, step 3 shows that $e_k \in E(\mu, T^* T)$ whenever $|\lambda_k|^2 = \mu$. Hence
$$
E(\mu, T^* T) = \operatorname{span}\{e_k : k \in \{1, \dots, n\} \text{ and } |\lambda_k|^2 = \mu\},
$$
whose dimension equals $|\{k \in \{1, \dots, n\} : |\lambda_k|^2 = \mu\}|$. Taking nonnegative square roots $\sqrt{|\lambda_k|^2} = |\lambda_k|$ and sorting into decreasing order therefore yields the singular values of $T$.
$$\textbf{Q.E.D.}$$