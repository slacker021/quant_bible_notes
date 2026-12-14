---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar [[Chapter 1 - Formal Vector Fields|field]], let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with additive identity $0_V \in V$, [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and induced norm $\|v\| := \sqrt{\langle v, v \rangle}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Recall that $T$ is called a positive operator if $T$ is [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]] ($T^* = T$) and $\langle Tv, v \rangle \ge 0$ for all $v \in V$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (4x_1, x_2)$—which is self-adjoint with $\langle T(x_1, x_2), (x_1, x_2) \rangle = 4x_1^2 + x_2^2 \ge 0$, has eigenvalues $4, 1 \ge 0$, has diagonal matrix $\operatorname{diag}(4, 1)$ in the standard orthonormal basis, and satisfies $T = R^2 = R^* R$ for the positive (hence self-adjoint) operator $R(x_1, x_2) := (2x_1, x_2)$—supplies an explicit **Non-Vacuity Witness** satisfying all six conditions (a)–(f) simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T = 0_{\mathcal{L}(\{0_V\})}$. Then $T^* = T$, $\langle T 0_V, 0_V \rangle = 0 \ge 0$, $T$ has no eigenvalues (so all eigenvalues of $T$ are vacuously nonnegative), the matrix of $T$ with respect to the empty orthonormal basis $()$ is the empty $0$-by-$0$ diagonal matrix, and $R := 0_{\mathcal{L}(\{0_V\})}$ is a positive (hence self-adjoint) square root of $T$ satisfying $T = R^* R$. Thus all six conditions (a)–(f) hold simultaneously. Assume henceforth that $n := \dim V \ge 1$.

---
### (a) $\implies$ (b): Positivity Implies Self-Adjointness and Nonnegative Eigenvalues
Suppose $T$ is a positive operator. By definition, $T$ is self-adjoint ($T^* = T$). Let $\lambda \in \mathbb{F}$ be an eigenvalue of $T$, and let $v \in V \setminus \{0_V\}$ be a corresponding eigenvector ($Tv = \lambda v$). Because $v \neq 0_V$, positive-definiteness of the inner product gives $\langle v, v \rangle = \|v\|^2 > 0$. Using $\langle Tv, v \rangle \ge 0$ yields:
$$
\begin{gather}
0 \le \langle Tv, v \rangle = \langle \lambda v, v \rangle = \lambda \langle v, v \rangle. \tag{1}
\end{gather}
$$
Dividing step 1 by $\langle v, v \rangle > 0$ gives $\lambda \in \mathbb{R}$ and $\lambda \ge 0$. Thus every eigenvalue of $T$ is nonnegative.

---
### (b) $\implies$ (c): Self-Adjointness with Nonnegative Eigenvalues Implies Diagonal Matrix in an Orthonormal Basis
Suppose $T$ is self-adjoint and all eigenvalues of $T$ are nonnegative. Because $V$ is finite-dimensional with $n \ge 1$:
- If $\mathbb{F} = \mathbb{R}$, $T$ is self-adjoint on a finite-dimensional real inner product space, so all preconditions of [[Proof of The Real Spectral Theorem|the real spectral theorem]] hold, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$.
- If $\mathbb{F} = \mathbb{C}$, $T^* = T$ implies $T^* T = T^2 = T T^*$, so $T$ is normal on a finite-dimensional complex inner product space; thus all preconditions of [[Proof of The Complex Spectral Theorem|the complex spectral theorem]] hold, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$.

For each $k \in \{1, \dots, n\}$, let $\lambda_k \in \mathbb{F}$ be the eigenvalue of $T$ corresponding to $e_k$ ($Te_k = \lambda_k e_k$). By hypothesis, $\lambda_k \ge 0$ for all $k \in \{1, \dots, n\}$. By [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|the basis-image-coordinates characterization of operator matrices]], the matrix $\mathcal{M}(T, (e_1, \dots, e_n))$ is the diagonal matrix with diagonal entries $\lambda_1, \dots, \lambda_n \ge 0$.

---
### (c) $\implies$ (d): Nonnegative Diagonal Matrix Implies Existence of a Positive Square Root
Suppose there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $\mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal with nonnegative real diagonal entries $\lambda_1, \dots, \lambda_n \ge 0$. By [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|the basis-image-coordinates characterization of operator matrices]],
$$
\begin{gather}
Te_k = \lambda_k e_k \qquad \forall k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
Because $\lambda_k \ge 0$ in $\mathbb{R}$ for every $k \in \{1, \dots, n\}$, each nonnegative real square root $\sqrt{\lambda_k} \in \mathbb{R} \subseteq \mathbb{F}$ is well-defined. Because $(e_1, \dots, e_n)$ is a basis of $V$, the [[Chapter 1 - Vector Space of Linear Maps|linear map lemma]] guarantees the existence of a unique operator $R \in \mathcal{L}(V)$ satisfying:
$$
\begin{gather}
Re_k = \sqrt{\lambda_k} e_k \qquad \forall k \in \{1, \dots, n\}. \tag{3}
\end{gather}
$$
First, to verify that $R$ is self-adjoint, observe from step 3 and [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|the basis-image-coordinates characterization of operator matrices]] that $\mathcal{M}(R, (e_1, \dots, e_n)) = \operatorname{diag}(\sqrt{\lambda_1}, \dots, \sqrt{\lambda_n})$. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$ and each $\sqrt{\lambda_k} \in \mathbb{R}$ satisfies $\overline{\sqrt{\lambda_k}} = \sqrt{\lambda_k}$, [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|the matrix representation of the adjoint in orthonormal bases]] gives:
$$
\begin{gather}
\mathcal{M}(R^*, (e_1, \dots, e_n)) = \mathcal{M}(R, (e_1, \dots, e_n))^* = \operatorname{diag}(\overline{\sqrt{\lambda_1}}, \dots, \overline{\sqrt{\lambda_n}}) = \operatorname{diag}(\sqrt{\lambda_1}, \dots, \sqrt{\lambda_n}) = \mathcal{M}(R, (e_1, \dots, e_n)). \tag{4}
\end{gather}
$$
By [[Chapter 3 - Matrices|injectivity of the matrix representation map]] $S \mapsto \mathcal{M}(S, (e_1, \dots, e_n))$, step 4 implies $R^* = R$, so $R$ is self-adjoint.

Second, to verify that $\langle Rv, v \rangle \ge 0$ for every $v \in V$, expand an arbitrary $v \in V$ in the orthonormal basis $(e_1, \dots, e_n)$ as $v = \sum_{k=1}^n c_k e_k$, where $c_k := \langle v, e_k \rangle \in \mathbb{F}$ [[Chapter 2 - Orthonormal Bases|via Fourier expansion in an orthonormal basis]]. By linearity of $R$ and step 3, $Rv = \sum_{k=1}^n c_k \sqrt{\lambda_k} e_k$. Using sesquilinearity of the inner product and the orthonormality relation $\langle e_k, e_j \rangle = \delta_{kj}$:
$$
\begin{gather}
\langle Rv, v \rangle = \left\langle \sum_{k=1}^n c_k \sqrt{\lambda_k} e_k, \, \sum_{j=1}^n c_j e_j \right\rangle = \sum_{k=1}^n \sum_{j=1}^n c_k \overline{c_j} \sqrt{\lambda_k} \langle e_k, e_j \rangle = \sum_{k=1}^n \sqrt{\lambda_k} |c_k|^2 \ge 0, \tag{5}
\end{gather}
$$
because $\sqrt{\lambda_k} \ge 0$ and $|c_k|^2 \ge 0$ for every $k \in \{1, \dots, n\}$. Combining $R^* = R$ with step 5 establishes that $R$ is a positive operator.

Finally, for every $k \in \{1, \dots, n\}$, steps 2 and 3 yield:
$$
R^2 e_k = R(\sqrt{\lambda_k} e_k) = \sqrt{\lambda_k} Re_k = (\sqrt{\lambda_k})^2 e_k = \lambda_k e_k = Te_k.
$$
Because $R^2$ and $T$ agree on every vector of the basis $(e_1, \dots, e_n)$, the linear map lemma yields $R^2 = T$. Hence $R$ is a positive square root of $T$.

---
### (d) $\implies$ (e): Positive Square Root Implies Self-Adjoint Square Root
Suppose $T$ has a positive square root $R \in \mathcal{L}(V)$ ($R$ is positive and $R^2 = T$). By definition of a positive operator, $R$ is self-adjoint. Thus $R$ is a self-adjoint square root of $T$.

---
### (e) $\implies$ (f): Self-Adjoint Square Root Implies Gram Factorization $T = R^* R$
Suppose $T$ has a self-adjoint square root $R \in \mathcal{L}(V)$, so $R^* = R$ and $R^2 = T$. Substituting $R = R^*$ gives $T = R^2 = R^* R$.

---
### (f) $\implies$ (a): Gram Factorization $T = R^* R$ Implies Positivity
Suppose there exists $R \in \mathcal{L}(V)$ such that $T = R^* R$. By [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]],
$$
T^* = (R^* R)^* = R^* (R^*)^* = R^* R = T,
$$
so $T$ is self-adjoint. Moreover, for every $v \in V$, the defining property of the adjoint and [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]] yield:
$$
\langle Tv, v \rangle = \langle R^* R v, v \rangle = \langle Rv, (R^*)^* v \rangle = \langle Rv, Rv \rangle = \|Rv\|^2 \ge 0.
$$
Because $T$ is self-adjoint and $\langle Tv, v \rangle \ge 0$ for all $v \in V$, $T$ is a positive operator.
$$\textbf{Q.E.D.}$$