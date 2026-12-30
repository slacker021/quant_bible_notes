---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$ and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]). Taking $V = \mathbb{C}^2$ ($n = 2$) with the Euclidean inner product, operators $S(z_1, z_2) := (z_1, 2z_2)$ and $T(z_1, z_2) := (3z_1, i z_2)$, and unitary operators $U(z_1, z_2) := (i z_2, z_1)$ and $W := I_{\mathbb{C}^2}$—where $\langle S, T \rangle_{\mathrm{HS}} = \operatorname{tr}(S T^*) = 3 - 2i$, $\|S\|_{\mathrm{HS}} = \sqrt{5}$, $\|T\|_{\mathrm{HS}} = \|U T W\|_{\mathrm{HS}} = \sqrt{10}$, $|\operatorname{tr}(S T^*)| = \sqrt{13} \le \sqrt{50}$, $|\operatorname{tr}(T)| = \sqrt{10} \le \sqrt{20}$, and $\|T\|_{\mathrm{op}} = 3 \le \sqrt{10} \le 3\sqrt{2}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

For $S, T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]), define
$$
\begin{gather}
\langle S, T \rangle_{\mathrm{HS}} := \operatorname{tr}(S T^*), \qquad \|T\|_{\mathrm{HS}} := \sqrt{\langle T, T \rangle_{\mathrm{HS}}}, \tag{1}
\end{gather}
$$
where $T^* \in \mathcal{L}(V)$ is the adjoint of $T$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]).

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$. For all $S, T \in \mathcal{L}(V)$ and all unitary operators $U, W \in \mathcal{L}(V)$, it follows that $S = T = U = W = 0_{\mathcal{L}(V)}$, whence $\langle S, T \rangle_{\mathrm{HS}} = \operatorname{tr}(0_{\mathcal{L}(V)}) = 0_{\mathbb{F}}$ (satisfying all five inner-product axioms and second-slot conjugate-linearity on $\{0_{\mathcal{L}(V)}\}$). Every empty orthonormal-basis sum, double matrix sum, and singular-value sum equals $0$, giving $\operatorname{tr}(T) = 0_{\mathbb{F}}$, $\langle S, T \rangle_{\mathrm{HS}} = 0_{\mathbb{F}}$, and $\|T\|_{\mathrm{HS}}^2 = \operatorname{tr}(T T^*) = \operatorname{tr}(T^* T) = 0$. Moreover, $\|0_{\mathcal{L}(V)}\|_{\mathrm{op}} = \max\{\|0_V\|\} = 0$ ([[Chapter 6 - Consequences of Singular Value Decomposition]]), so every inequality in Item 4 reduces to $0 \le 0$ and $\|U T W\|_{\mathrm{HS}} = 0 = \|T\|_{\mathrm{HS}}$. Assume henceforth that $n \ge 1$.

---
# Part 1
Let $\mathcal{E} = (e_1, \dots, e_n)$ be any orthonormal basis of $V$ ([[Chapter 2 - Orthonormal Bases]]), and let $A := \mathcal{M}(S, \mathcal{E})$ and $B := \mathcal{M}(T, \mathcal{E})$. For any operator $X \in \mathcal{L}(V)$, the orthonormal-basis entry formula gives $\mathcal{M}(X, \mathcal{E})_{j, k} = \langle X e_k, e_j \rangle$ for all $j, k \in \{1, \dots, n\}$ ([[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]]). Applying [[Proof of Equality of Operator Trace and Matrix Trace]] therefore yields
$$
\begin{gather}
\operatorname{tr}(X) = \sum_{k=1}^n \mathcal{M}(X, \mathcal{E})_{k, k} = \sum_{k=1}^n \langle X e_k, e_k \rangle. \tag{2}
\end{gather}
$$
In particular, setting $X = T$ in step 2 establishes $\operatorname{tr}(T) = \sum_{k=1}^n \langle T e_k, e_k \rangle$.

By cyclic invariance of the trace ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]), step 2 applied to $X = T^* S$, and the definition of the adjoint ([[Chapter 1 - Self-Adjoint and Normal Operators]]),
$$
\begin{gather}
\langle S, T \rangle_{\mathrm{HS}} = \operatorname{tr}(S T^*) = \operatorname{tr}(T^* S) = \sum_{k=1}^n \langle T^* S e_k, e_k \rangle = \sum_{k=1}^n \langle S e_k, T e_k \rangle. \tag{3}
\end{gather}
$$
Expanding $S e_k$ and $T e_k$ in the orthonormal basis $\mathcal{E}$ via Parseval's identity ([[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]]) gives
$$
\begin{gather}
\langle S e_k, T e_k \rangle = \sum_{j=1}^n \langle S e_k, e_j \rangle \overline{\langle T e_k, e_j \rangle} = \sum_{j=1}^n A_{j, k} \overline{B_{j, k}}, \tag{4}
\end{gather}
$$
and substituting step 4 into step 3 yields
$$
\begin{gather}
\langle S, T \rangle_{\mathrm{HS}} = \sum_{j=1}^n \sum_{k=1}^n A_{j, k} \overline{B_{j, k}}. \tag{5}
\end{gather}
$$
Because $\operatorname{tr}(S T^*)$ does not depend on any choice of basis, step 3 establishes that $\sum_{k=1}^n \langle S e_k, T e_k \rangle$ is invariant across all orthonormal bases of $V$.

---
# Part 2
The five defining axioms of an inner product ([[Chapter 1 - Inner Products and Norms]]) are verified for $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$:

- **Positivity:** Setting $S = T$ in step 3 and step 5 (so $A = B$ and $B_{j, k}\overline{B_{j, k}} = |B_{j, k}|^2$) gives
  $$
  \begin{gather}
  \langle T, T \rangle_{\mathrm{HS}} = \operatorname{tr}(T T^*) = \operatorname{tr}(T^* T) = \sum_{k=1}^n \|T e_k\|^2 = \sum_{j=1}^n \sum_{k=1}^n |B_{j, k}|^2 \ge 0. \tag{6}
  \end{gather}
  $$
- **Definiteness:** If $T = 0_{\mathcal{L}(V)}$, then $\|T e_k\| = 0$ for every $k$, so step 6 yields $\langle T, T \rangle_{\mathrm{HS}} = 0_{\mathbb{F}}$. Conversely, if $\langle T, T \rangle_{\mathrm{HS}} = 0_{\mathbb{F}}$, then because $\|T e_k\|^2 \ge 0$ for every $k \in \{1, \dots, n\}$, step 6 forces $\|T e_k\|^2 = 0$ for every $k \in \{1, \dots, n\}$, whence $T e_k = 0_V$ for every $k \in \{1, \dots, n\}$ by definiteness of the norm on $V$ ([[Chapter 1 - Inner Products and Norms]]). Because $\mathcal{E}$ spans $V$ ([[Chapter 2 - Bases]]), linearity of $T$ implies $T = 0_{\mathcal{L}(V)}$.

- **Additivity in the First Slot:** For $S_1, S_2, T \in \mathcal{L}(V)$, distributivity of composition ([[Chapter 1 - Vector Space of Linear Maps]]) and linearity of the trace ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]) yield
  $$
  \begin{gather}
  \langle S_1 + S_2, T \rangle_{\mathrm{HS}} = \operatorname{tr}\big((S_1 + S_2) T^*\big) = \operatorname{tr}(S_1 T^* + S_2 T^*) = \operatorname{tr}(S_1 T^*) + \operatorname{tr}(S_2 T^*) = \langle S_1, T \rangle_{\mathrm{HS}} + \langle S_2, T \rangle_{\mathrm{HS}}. \tag{7}
  \end{gather}
  $$
- **Homogeneity in the First Slot:** For $S, T \in \mathcal{L}(V)$ and $\alpha \in \mathbb{F}$, linearity of the trace ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]) yields
  $$
  \begin{gather}
  \langle \alpha S, T \rangle_{\mathrm{HS}} = \operatorname{tr}\big((\alpha S) T^*\big) = \operatorname{tr}\big(\alpha (S T^*)\big) = \alpha \operatorname{tr}(S T^*) = \alpha \langle S, T \rangle_{\mathrm{HS}}. \tag{8}
  \end{gather}
  $$
- **Conjugate Symmetry:** Using $(T S^*)^* = (S^*)^* T^* = S T^*$ ([[Proof of Algebraic Properties of the Adjoint]]) and the adjoint trace identity in [[Proof of Trace of Nilpotent, Projection, Dual, and Adjoint Operators]],
  $$
  \begin{gather}
  \overline{\langle T, S \rangle_{\mathrm{HS}}} = \overline{\operatorname{tr}(T S^*)} = \operatorname{tr}\big((T S^*)^*\big) = \operatorname{tr}(S T^*) = \langle S, T \rangle_{\mathrm{HS}}. \tag{9}
  \end{gather}
  $$

Steps 6 through 9 confirm that $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$ is an inner product on $\mathcal{L}(V)$—hence linear in $S$ and conjugate-linear in $T$ by the elementary algebraic properties of an inner product ([[Chapter 1 - Inner Products and Norms]])—and that $\|\cdot\|_{\mathrm{HS}}$ is its induced norm.

---
# Part 3
Step 6 establishes $\|T\|_{\mathrm{HS}}^2 = \operatorname{tr}(T T^*) = \operatorname{tr}(T^* T) = \sum_{k=1}^n \|T e_k\|^2 = \sum_{j=1}^n \sum_{k=1}^n |B_{j, k}|^2$ for every orthonormal basis $\mathcal{E} = (e_1, \dots, e_n)$ of $V$. Let $s_1(T) \ge s_2(T) \ge \cdots \ge s_n(T) \ge 0$ be the singular values of $T$ ([[Chapter 5 - Singular Value Decomposition]]), and let $m \in \{0, \dots, n\}$ be the number of positive singular values.

If $m = 0$, then every eigenvalue of the self-adjoint operator $T^* T$ equals $0$, so the spectral theorem ([[Chapter 2 - The Spectral Theorem]]) forces $T^* T = 0_{\mathcal{L}(V)}$. Then $\|T v\|^2 = \langle T^* T v, v \rangle = 0$ for all $v \in V$, giving $T = 0_{\mathcal{L}(V)}$ and $\|T\|_{\mathrm{HS}}^2 = 0 = \sum_{k=1}^n s_k(T)^2$.

If $m \ge 1$, then by [[Proof of Singular Value Decomposition for Linear Maps]], there exist orthonormal lists $(u_1, \dots, u_m)$ and $(f_1, \dots, f_m)$ in $V$ such that $T v = \sum_{k=1}^m s_k(T) \langle v, u_k \rangle f_k$ for every $v \in V$. Extending $(u_1, \dots, u_m)$ to an orthonormal basis $\mathcal{U} = (u_1, \dots, u_n)$ of $V$ ([[Proof of Extension of an Orthonormal List to an Orthonormal Basis]]), it follows that $T u_k = s_k(T) f_k$ for $1 \le k \le m$ and $T u_k = 0_V$ (with $s_k(T) = 0$) for $m < k \le n$. Applying step 6 with the orthonormal basis $\mathcal{U}$ yields
$$
\begin{gather}
\|T\|_{\mathrm{HS}}^2 = \sum_{k=1}^n \|T u_k\|^2 = \sum_{k=1}^m \|s_k(T) f_k\|^2 + \sum_{k=m+1}^n \|0_V\|^2 = \sum_{k=1}^m s_k(T)^2 \|f_k\|^2 = \sum_{k=1}^n s_k(T)^2. \tag{10}
\end{gather}
$$
In both cases ($m = 0$ and $m \ge 1$), $\|T\|_{\mathrm{HS}}^2 = \sum_{k=1}^n s_k(T)^2$.

---
# Part 4
Let $S, T \in \mathcal{L}(V)$, and let $U, W \in \mathcal{L}(V)$ be unitary operators ([[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization]]).

- **Cauchy–Schwarz Inequality:** Because $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$ is an inner product on $\mathcal{L}(V)$ by Part 2, applying [[Proof of the Cauchy-Schwarz Inequality]] yields
  $$
  \begin{gather}
  |\operatorname{tr}(S T^*)| = |\langle S, T \rangle_{\mathrm{HS}}| \le \|S\|_{\mathrm{HS}}\, \|T\|_{\mathrm{HS}}. \tag{11}
  \end{gather}
  $$
- **Trace Upper Bound:** Replacing $(S, T)$ by $(T, I_V)$ in step 11, using $I_V^* = I_V$ ([[Proof of Algebraic Properties of the Adjoint]]) and $\|I_V\|_{\mathrm{HS}}^2 = \operatorname{tr}(I_V I_V^*) = \operatorname{tr}(I_V) = n \cdot 1_{\mathbb{F}}$ ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]), yields
  $$
  \begin{gather}
  |\operatorname{tr}(T)| = |\operatorname{tr}(T I_V^*)| \le \|T\|_{\mathrm{HS}}\, \|I_V\|_{\mathrm{HS}} = \sqrt{n}\, \|T\|_{\mathrm{HS}}. \tag{12}
  \end{gather}
  $$
- **Norm Equivalence:** By [[Proof of Alternative Characterizations of the Operator Norm]], $\|T\|_{\mathrm{op}} = s_1(T)$, the largest singular value of $T$. Because $s_1(T) \ge s_2(T) \ge \cdots \ge s_n(T) \ge 0$, combining with step 10 gives
  $$
  \begin{gather}
  \|T\|_{\mathrm{op}}^2 = s_1(T)^2 \le \sum_{k=1}^n s_k(T)^2 = \|T\|_{\mathrm{HS}}^2 \le \sum_{k=1}^n s_1(T)^2 = n\, s_1(T)^2 = n\, \|T\|_{\mathrm{op}}^2. \tag{13}
  \end{gather}
  $$
  Taking nonnegative square roots across step 13 produces $\|T\|_{\mathrm{op}} \le \|T\|_{\mathrm{HS}} \le \sqrt{n}\, \|T\|_{\mathrm{op}}$.

- **Unitary Invariance:** Because $U$ and $W$ are unitary, [[Proof of Equivalent Characterizations of Unitary Operators]] gives $U^* U = I_V$ and $W W^* = I_V$. Applying $(U T W)^* = W^* T^* U^*$ ([[Proof of Algebraic Properties of the Adjoint]]), associativity of composition, and cyclic invariance of the trace ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]) yields
  $$
  \begin{gather}
  \|U T W\|_{\mathrm{HS}}^2 = \operatorname{tr}\big((U T W)(U T W)^*\big) = \operatorname{tr}(U T W W^* T^* U^*) = \operatorname{tr}(U T T^* U^*) = \operatorname{tr}(U^* U T T^*) = \operatorname{tr}(T T^*) = \|T\|_{\mathrm{HS}}^2. \tag{14}
  \end{gather}
  $$
  Taking nonnegative square roots yields $\|U T W\|_{\mathrm{HS}} = \|T\|_{\mathrm{HS}}$.
$$\textbf{Q.E.D.}$$
