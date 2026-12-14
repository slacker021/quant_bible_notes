---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and induced norm $\|v\| := \sqrt{\langle v, v \rangle}$, and let $I \in \mathcal{L}(V)$ denote the [[Chapter 1 - Vector Space of Linear Maps|identity operator]]. Recall that an operator $A \in \mathcal{L}(V)$ is called *skew-adjoint* (or *skew*) if $A^* = -A$, and an operator $U \in \mathcal{L}(V)$ is called *unitary* if $U$ is an [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|invertible isometry]], i.e., $U$ is invertible and $\|Uv\| = \|v\|$ for all $v \in V$.

Taking $V = \mathbb{C}^2$ with the Euclidean inner product (or $V = \mathbb{R}^2$ for the real cases):
- The operator $T_1(z_1, z_2) := (-z_2, z_1)$ is unitary with $\ker(T_1 - I) = \{0_{\mathbb{C}^2}\}$, and $(T_1 + I)(T_1 - I)^{-1}(z_1, z_2) = (z_2, -z_1)$ is skew-adjoint;
- Over $\mathbb{F} = \mathbb{C}$, the operator $T_2(z_1, z_2) := (z_1, 2z_2)$ is self-adjoint, and $(T_2 + iI)(T_2 - iI)^{-1}(z_1, z_2) = \left(\frac{1+i}{1-i} z_1, \frac{2+i}{2-i} z_2\right) = \left(i z_1, \frac{3+4i}{5} z_2\right)$ is unitary without eigenvalue $1$;
- The operator $B(z_1, z_2) := (-z_2, z_1)$ is skew-adjoint, and $(I - B)(I + B)^{-1}(z_1, z_2) = (z_2, -z_1)$ is unitary without eigenvalue $-1$.

This supplies an explicit **Non-Vacuity Witness** satisfying the hypotheses of all three parts simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ with $I = 0_{\mathcal{L}(V)}$. Every operator $S \in \mathcal{L}(V)$ equals $0_{\mathcal{L}(V)}$, which is simultaneously unitary, self-adjoint, and skew-adjoint, and admits no eigenvalues. In all three parts, the inverses $(T - I)^{-1}$, $(T - iI)^{-1}$, and $(I + B)^{-1}$ equal $0_{\mathcal{L}(V)}$, and all claimed properties hold. Assume henceforth that $\dim V \ge 1$.

---
### Part 1: Cayley Transform of a Unitary Operator Without Eigenvalue $1$
Suppose $T \in \mathcal{L}(V)$ is unitary and $1$ is not an eigenvalue of $T$. Because $1$ is not an eigenvalue of $T$, $\ker(T - I) = \{0_V\}$, so $T - I$ is injective. Because $V$ is finite-dimensional, injectivity implies that [[Chapter 3 - Invertibility and Isomorphisms|$T - I$ is invertible]]. Define
$$
B := (T + I)(T - I)^{-1} \in \mathcal{L}(V).
$$
Observe first that $T + I$ and $(T - I)^{-1}$ commute: expanding $(T - I)(T + I) = T^2 - I = (T + I)(T - I)$ and multiplying on both the left and the right by $(T - I)^{-1}$ yields
$$
\begin{gather}
(T + I)(T - I)^{-1} = (T - I)^{-1}(T + I). \tag{1}
\end{gather}
$$
Because $T$ is unitary, $T$ is invertible and $\|Tv\| = \|v\|$ for all $v \in V$. In particular, for the operator $I - T^* T$, which is [[Proof of Algebraic Properties of the Adjoint|self-adjoint]], every $v \in V$ satisfies
$$
\langle (I - T^* T)v, v \rangle = \langle v, v \rangle - \langle T^* T v, v \rangle = \|v\|^2 - \langle Tv, Tv \rangle = \|v\|^2 - \|Tv\|^2 = 0.
$$
By [[Proof of Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators|quadratic-form vanishing for self-adjoint operators]], $I - T^* T = 0_{\mathcal{L}(V)}$, so $T^* T = I$. Multiplying on the right by $T^{-1}$ gives
$$
\begin{gather}
T^* = T^{-1}. \tag{2}
\end{gather}
$$
Applying the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] (linearity, product reversal, and $(P^{-1})^* = (P^*)^{-1}$ for the invertible operator $P = T - I$) together with step 2 gives
$$
\begin{gather}
B^* = \big((T + I)(T - I)^{-1}\big)^* = \big((T - I)^{-1}\big)^* (T + I)^* = (T^* - I)^{-1}(T^* + I) = (T^{-1} - I)^{-1}(T^{-1} + I). \tag{3}
\end{gather}
$$
Factoring $T^{-1}$ from both factors on the right-hand side of step 3 yields $T^{-1} - I = -T^{-1}(T - I)$ and $T^{-1} + I = T^{-1}(T + I)$. Since $-T^{-1}$ and $T - I$ are both invertible, $(-T^{-1}(T - I))^{-1} = -(T - I)^{-1} T$. Substituting these identities into step 3 and using step 1 gives
$$
B^* = \big(-(T - I)^{-1} T\big) \big(T^{-1}(T + I)\big) = -(T - I)^{-1}(T + I) = -(T + I)(T - I)^{-1} = -B.
$$
Thus $B = (T + I)(T - I)^{-1}$ is skew-adjoint.

Furthermore, if $\mathbb{F} = \mathbb{C}$, let $A := iB = i(T + I)(T - I)^{-1}$. By [[Proof of Algebraic Properties of the Adjoint|conjugate homogeneity of the adjoint]],
$$
A^* = (iB)^* = \overline{i}\, B^* = (-i)(-B) = iB = A,
$$
so $i(T + I)(T - I)^{-1}$ is self-adjoint.

---
### Part 2: Complex Cayley Transform of a Self-Adjoint Operator
Suppose $\mathbb{F} = \mathbb{C}$ and $T \in \mathcal{L}(V)$ is self-adjoint ($T^* = T$). Since $T$ is self-adjoint, [[Proof of Reality of Eigenvalues of Self-Adjoint Operators|every eigenvalue of $T$ is real]]. Because $i \notin \mathbb{R}$ and $-i \notin \mathbb{R}$, neither $i$ nor $-i$ is an eigenvalue of $T$, so $\ker(T - iI) = \{0_V\}$ and $\ker(T + iI) = \{0_V\}$. Since $V$ is finite-dimensional, both $T - iI$ and $T + iI$ are [[Chapter 3 - Invertibility and Isomorphisms|invertible]]. Define
$$
U := (T + iI)(T - iI)^{-1} \in \mathcal{L}(V).
$$
From $(T - iI)(T + iI) = T^2 + I = (T + iI)(T - iI)$, multiplying on both sides by $(T - iI)^{-1}$ gives
$$
\begin{gather}
(T + iI)(T - iI)^{-1} = (T - iI)^{-1}(T + iI). \tag{4}
\end{gather}
$$
Applying the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] and using $T^* = T$ yields $(T - iI)^* = T^* + iI = T + iI$ and $(T + iI)^* = T^* - iI = T - iI$, whence
$$
U^* = \big((T - iI)^{-1}\big)^* (T + iI)^* = (T + iI)^{-1}(T - iI).
$$
Using the commutativity of $T - iI$ and $T + iI$ together with step 4 gives
$$
\begin{gather}
U^* U = (T + iI)^{-1}(T - iI)(T + iI)(T - iI)^{-1} = (T + iI)^{-1}(T + iI)(T - iI)(T - iI)^{-1} = I, \tag{5}
\end{gather}
$$
and
$$
U U^* = (T - iI)^{-1}(T + iI)(T + iI)^{-1}(T - iI) = (T - iI)^{-1}(T - iI) = I.
$$
Thus $U$ is invertible with $U^{-1} = U^*$. Moreover, by step 5, for every $v \in V$,
$$
\|Uv\|^2 = \langle Uv, Uv \rangle = \langle U^* U v, v \rangle = \langle Iv, v \rangle = \|v\|^2,
$$
so $\|Uv\| = \|v\|$ for all $v \in V$. Hence $U$ is an invertible isometry, i.e., $U$ is unitary.

Finally, suppose for contradiction that $1$ is an eigenvalue of $U$, so there exists $v \in V \setminus \{0_V\}$ such that $Uv = v$. Set $w := (T - iI)^{-1} v$. Because $(T - iI)^{-1}$ is invertible and $v \neq 0_V$, $w \neq 0_V$ and $(T - iI)w = v$. Then
$$
(T + iI)w = (T + iI)(T - iI)^{-1} v = Uv = v = (T - iI)w.
$$
Subtracting $Tw$ from both sides yields $iw = -iw$, so $2iw = 0_V$. Since $2i \neq 0$, multiplying by $(2i)^{-1}$ gives $w = 0_V$, contradicting $w \neq 0_V$. Therefore $1$ is not an eigenvalue of $U$.

---
### Part 3: Cayley Transform of a Skew-Adjoint Operator
Suppose $B \in \mathcal{L}(V)$ is skew-adjoint ($B^* = -B$). For every $v \in V$, expanding $\|(I + B)v\|^2$ and using $\langle v, Bv \rangle = \langle B^* v, v \rangle = \langle -Bv, v \rangle = -\langle Bv, v \rangle$ gives
$$
\begin{gather}
\|(I + B)v\|^2 = \langle v + Bv, v + Bv \rangle = \|v\|^2 - \langle Bv, v \rangle + \langle Bv, v \rangle + \|Bv\|^2 = \|v\|^2 + \|Bv\|^2 \ge \|v\|^2. \tag{6}
\end{gather}
$$
If $(I + B)v = 0_V$, then step 6 yields $0 = \|(I + B)v\|^2 \ge \|v\|^2 \ge 0$, so $\|v\| = 0$ and $v = 0_V$. Thus $\ker(I + B) = \{0_V\}$. Replacing $B$ by $-B$ (which is also skew-adjoint) in step 6 likewise yields $\|(I - B)v\|^2 = \|v\|^2 + \|Bv\|^2 \ge \|v\|^2$, so $\ker(I - B) = \{0_V\}$. Because $V$ is finite-dimensional, both $I + B$ and $I - B$ are [[Chapter 3 - Invertibility and Isomorphisms|invertible]]. Define
$$
W := (I - B)(I + B)^{-1} \in \mathcal{L}(V).
$$
From $(I + B)(I - B) = I - B^2 = (I - B)(I + B)$, multiplying on both sides by $(I + B)^{-1}$ gives
$$
\begin{gather}
(I - B)(I + B)^{-1} = (I + B)^{-1}(I - B). \tag{7}
\end{gather}
$$
Using the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] and $B^* = -B$ gives $(I + B)^* = I + B^* = I - B$ and $(I - B)^* = I - B^* = I + B$, whence
$$
W^* = \big((I + B)^{-1}\big)^* (I - B)^* = (I - B)^{-1}(I + B).
$$
Combining this with commutativity of $I + B$ and $I - B$ and step 7 gives
$$
\begin{gather}
W^* W = (I - B)^{-1}(I + B)(I - B)(I + B)^{-1} = (I - B)^{-1}(I - B)(I + B)(I + B)^{-1} = I, \tag{8}
\end{gather}
$$
and
$$
W W^* = (I + B)^{-1}(I - B)(I - B)^{-1}(I + B) = (I + B)^{-1}(I + B) = I.
$$
Thus $W$ is invertible with $W^{-1} = W^*$, and by step 8 every $v \in V$ satisfies
$$
\|Wv\|^2 = \langle Wv, Wv \rangle = \langle W^* W v, v \rangle = \langle Iv, v \rangle = \|v\|^2,
$$
so $\|Wv\| = \|v\|$. Hence $W$ is an invertible isometry, i.e., $W$ is unitary.

Finally, suppose for contradiction that $-1$ is an eigenvalue of $W$, so there exists $v \in V \setminus \{0_V\}$ such that $Wv = -v$. Set $w := (I + B)^{-1} v$. Because $(I + B)^{-1}$ is invertible and $v \neq 0_V$, $w \neq 0_V$ and $(I + B)w = v$. Then
$$
(I - B)w = (I - B)(I + B)^{-1} v = Wv = -v = -(I + B)w = -w - Bw.
$$
Adding $Bw$ to both sides yields $w = -w$, so $2w = 0_V$. Since $2 \neq 0$ in $\mathbb{F}$ (both $\mathbb{R}$ and $\mathbb{C}$ have characteristic $0$), $w = 0_V$, contradicting $w \neq 0_V$. Therefore $-1$ is not an eigenvalue of $W$.
$$\textbf{Q.E.D.}$$
