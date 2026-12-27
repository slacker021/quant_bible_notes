---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with $\dim V = 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V) = \mathcal{L}(V, V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}$ over $\mathbb{F}$ (a vector space by [[Proof of Algebraic Properties of Fn|the algebraic properties of coordinate spaces]], with $\dim \mathbb{F} = 1$ and basis $(1_{\mathbb{F}})$) and $T(x) := (1_{\mathbb{F}} + 1_{\mathbb{F}}) x$—which satisfies $T v = \lambda v$ for all $v \in \mathbb{F}$ with $\lambda = 1_{\mathbb{F}} + 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Basis Construction and Scalar Extraction
Because $\dim V = 1$, $V$ is finite-dimensional. By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional spaces]] and the [[Proof of Invariance of Basis Length|invariance of basis length]], $V$ possesses a basis of length $1$, denoted $(v_1)$ for some vector $v_1 \in V$. (Note that $v_1 \neq 0_V$ by [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]], which is essential for uniqueness below.)

Because $T v_1 \in V = \operatorname{span}(v_1)$, the definition of span yields a scalar $\lambda \in \mathbb{F}$ such that:
$$
\begin{gather}
T v_1 = \lambda v_1 \tag{1}
\end{gather}
$$

---
### Verification for Arbitrary Vectors
Let $v \in V$ be arbitrary. Because $(v_1)$ spans $V$, there exists a scalar $c \in \mathbb{F}$ satisfying $v = c v_1$. Applying [[Chapter 1 - Vector Space of Linear Maps|homogeneity of the linear operator]] $T$, step 1, scalar associativity in $V$, and commutativity of multiplication in $\mathbb{F}$ ($c \lambda = \lambda c$) yields:
$$
\begin{align}
T v &= T(c v_1) \\[2mm]
&= c (T v_1) \\[2mm]
&= c (\lambda v_1) \\[2mm]
&= (c \lambda) v_1 \\[2mm]
&= (\lambda c) v_1 \\[2mm]
&= \lambda (c v_1) \\[2mm]
&= \lambda v \tag{2}
\end{align}
$$
Because $v \in V$ is arbitrary, step 2 proves that $T v = \lambda v$ for all $v \in V$, i.e., $T = \lambda I_V$.

To verify uniqueness of $\lambda$, suppose $\mu \in \mathbb{F}$ also satisfies $T v = \mu v$ for all $v \in V$. Evaluating at $v_1$ gives $\lambda v_1 = T v_1 = \mu v_1$, whence $(\lambda - \mu) v_1 = 0_V$. Since $v_1 \neq 0_V$, [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector-space arithmetic]] forces $\lambda - \mu = 0_{\mathbb{F}}$, i.e., $\lambda = \mu$.
$$\textbf{Q.E.D.}$$
