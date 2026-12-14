---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identity $0_V \in V$, let $B := \{v \in V : \|v\|_V < 1\}$ denote the open unit ball in $V$, and let $T \in \mathcal{L}(V)$ be an invertible operator. Recall that for any orthonormal basis $(f_1, \dots, f_n)$ of $V$ and positive real numbers $s_1, \dots, s_n > 0$, the ellipsoid with principal axes $s_1 f_1, \dots, s_n f_n$ is
$$
\mathcal{E}(s_1 f_1, \dots, s_n f_n) := \left\{v \in V : \sum_{k=1}^n \frac{|\langle v, f_k \rangle_V|^2}{s_k^2} < 1\right\}.
$$
Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (2x_1, 3x_2)$ gives $T(B) = \{(y_1, y_2) \in \mathbb{R}^2 : y_1^2/4 + y_2^2/9 < 1\} = \mathcal{E}(2e_1, 3e_2)$ for the standard basis $(e_1, e_2)$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($n = 0$)
If $n = \dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]], $B = \{0_V\}$, and the empty-sum convention yields $\mathcal{E}() = \{0_V\}$ as the unique ellipsoid in $V$. Because $T 0_V = 0_V$, $T(B) = \{0_V\} = \mathcal{E}()$ and $T(\mathcal{E}()) = \{0_V\} = \mathcal{E}()$. Assume henceforth that $n \ge 1$.

---
### Image of the Unit Ball $B$
Because $T \in \mathcal{L}(V)$ is invertible on the $n$-dimensional space $V$, [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values|the rank-singular-value characterization]] implies that $T$ has exactly $n$ positive singular values $s_1 \ge \dots \ge s_n > 0$. By [[Proof of Singular Value Decomposition for Linear Maps|the singular value decomposition]], there exist orthonormal bases $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ of $V$ such that
$$
\begin{gather}
Tv = \sum_{k=1}^n s_k \langle v, e_k \rangle_V f_k \qquad \forall v \in V. \tag{1}
\end{gather}
$$
To prove $T(B) \subseteq \mathcal{E}(s_1 f_1, \dots, s_n f_n)$, let $v \in B$, so $\|v\|_V < 1$. By step 1 and orthonormality of $(f_1, \dots, f_n)$, $\langle Tv, f_k \rangle_V = s_k \langle v, e_k \rangle_V$ for every $k \in \{1, \dots, n\}$. Dividing by $s_k > 0$ and applying [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Parseval's identity]] for $(e_1, \dots, e_n)$ yields
$$
\sum_{k=1}^n \frac{|\langle Tv, f_k \rangle_V|^2}{s_k^2} = \sum_{k=1}^n |\langle v, e_k \rangle_V|^2 = \|v\|_V^2 < 1,
$$
whence $Tv \in \mathcal{E}(s_1 f_1, \dots, s_n f_n)$.

To prove $\mathcal{E}(s_1 f_1, \dots, s_n f_n) \subseteq T(B)$, let $w \in \mathcal{E}(s_1 f_1, \dots, s_n f_n)$, and define
$$
v := \sum_{k=1}^n \frac{\langle w, f_k \rangle_V}{s_k} e_k \in V.
$$
By orthonormality of $(e_1, \dots, e_n)$ and the defining inequality of $\mathcal{E}(s_1 f_1, \dots, s_n f_n)$,
$$
\|v\|_V^2 = \sum_{k=1}^n \frac{|\langle w, f_k \rangle_V|^2}{s_k^2} < 1,
$$
so $\|v\|_V < 1$ and $v \in B$. Applying step 1 to $v$ and invoking [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] in the orthonormal basis $(f_1, \dots, f_n)$ produces
$$
Tv = \sum_{k=1}^n s_k \langle v, e_k \rangle_V f_k = \sum_{k=1}^n s_k \left(\frac{\langle w, f_k \rangle_V}{s_k}\right) f_k = \sum_{k=1}^n \langle w, f_k \rangle_V f_k = w,
$$
so $w \in T(B)$. Thus $T(B) = \mathcal{E}(s_1 f_1, \dots, s_n f_n)$, which is an ellipsoid in $V$.

---
### Image of an Arbitrary Ellipsoid $\mathcal{E}$
Let $\mathcal{E} = \mathcal{E}(r_1 g_1, \dots, r_n g_n)$ be an arbitrary ellipsoid in $V$, where $(g_1, \dots, g_n)$ is an orthonormal basis of $V$ and $r_1, \dots, r_n > 0$. Define $S \in \mathcal{L}(V)$ by
$$
Sv := \sum_{k=1}^n r_k \langle v, g_k \rangle_V g_k \qquad \forall v \in V.
$$
If $Sv = 0_V$, then orthonormality of $(g_1, \dots, g_n)$ gives $r_k \langle v, g_k \rangle_V = 0$ for every $k \in \{1, \dots, n\}$; because $r_k > 0$, $\langle v, g_k \rangle_V = 0$ for all $k$, so $v = \sum_{k=1}^n \langle v, g_k \rangle_V g_k = 0_V$. Because $V$ is finite-dimensional, injectivity of $S$ implies that $S$ is invertible.

Furthermore, for every $v \in B$, orthonormality of $(g_1, \dots, g_n)$ and Parseval's identity give $\langle Sv, g_k \rangle_V = r_k \langle v, g_k \rangle_V$ and
$$
\sum_{k=1}^n \frac{|\langle Sv, g_k \rangle_V|^2}{r_k^2} = \sum_{k=1}^n |\langle v, g_k \rangle_V|^2 = \|v\|_V^2 < 1,
$$
so $S(B) \subseteq \mathcal{E}$. Conversely, for every $w \in \mathcal{E}$, setting $v := \sum_{k=1}^n \frac{\langle w, g_k \rangle_V}{r_k} g_k$ yields $\|v\|_V^2 = \sum_{k=1}^n \frac{|\langle w, g_k \rangle_V|^2}{r_k^2} < 1$ (so $v \in B$) and $Sv = \sum_{k=1}^n \langle w, g_k \rangle_V g_k = w$, whence $\mathcal{E} \subseteq S(B)$. Thus $S(B) = \mathcal{E}$.

Because $T$ and $S$ are invertible operators in $\mathcal{L}(V)$, their composition $TS \in \mathcal{L}(V)$ is invertible, and
$$
T(\mathcal{E}) = T(S(B)) = (TS)(B).
$$
Applying the unit-ball result established above to the invertible operator $TS$ shows that $T(\mathcal{E})$ is an ellipsoid in $V$.
$$\textbf{Q.E.D.}$$
