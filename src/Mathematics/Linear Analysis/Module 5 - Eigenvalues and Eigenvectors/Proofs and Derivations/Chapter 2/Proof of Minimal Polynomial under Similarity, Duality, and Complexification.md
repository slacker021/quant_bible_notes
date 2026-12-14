---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] $p_T \in \mathcal{P}(\mathbb{F})$. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{R}^2$ over $\mathbb{R}$ with $T(x_1, x_2) := (-x_2, x_1)$ and $S(x_1, x_2) := (x_1 + x_2, x_2)$—where $p_T(z) = z^2 + 1$, $p_{S^{-1}TS}(z) = z^2 + 1$, $p_{T'}(z) = z^2 + 1$, and $p_{T_{\mathbb{C}}}(z) = z^2 + 1$—supplies an explicit non-degenerate witness satisfying all three parts simultaneously.

---
### Part 1 (Similarity and Product Commutation Invariance)
Let $S \in \mathcal{L}(V)$ be invertible with [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|inverse]] $S^{-1} \in \mathcal{L}(V)$. Because $(S^{-1})^{-1} = S$, applying [[Proof of Algebraic Properties of Operator Polynomial Evaluation|similarity of operator polynomial evaluation]] (with $S^{-1}$ in place of $S$) to any polynomial $q \in \mathcal{P}(\mathbb{F})$ yields:
$$
\begin{gather}
q(S^{-1}TS) = S^{-1} q(T) S. \tag{1}
\end{gather}
Setting $q = p_T$ in step 1 and using $p_T(T) = 0_{\mathcal{L}(V)}$ gives $p_T(S^{-1}TS) = S^{-1} 0_{\mathcal{L}(V)} S = 0_{\mathcal{L}(V)}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $S^{-1}TS$, $p_{S^{-1}TS}$ divides $p_T$ in $\mathcal{P}(\mathbb{F})$. Conversely, setting $q = p_{S^{-1}TS}$ in step 1 and multiplying on the left by $S$ and on the right by $S^{-1}$ gives:
$$
\begin{gather}
p_{S^{-1}TS}(T) = S \, p_{S^{-1}TS}(S^{-1}TS) \, S^{-1} = S \, 0_{\mathcal{L}(V)} \, S^{-1} = 0_{\mathcal{L}(V)}. \tag{2}
\end{gather}
By step 2 and the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T$, $p_T$ divides $p_{S^{-1}TS}$ in $\mathcal{P}(\mathbb{F})$. Because both $p_T$ and $p_{S^{-1}TS}$ are monic polynomials that divide each other, they have the same degree and their ratio is a monic polynomial of degree $0$, namely [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|$1_{\mathbb{F}}$]]; hence $p_{S^{-1}TS} = p_T$.

Now let $A, B \in \mathcal{L}(V)$ be such that at least one of $A, B$ is invertible:
- If $A$ is invertible, then $BA = A^{-1}(AB)A$ by [[Proof of Algebraic Properties of Products of Linear Maps|associativity of composition]], so similarity invariance gives $p_{BA} = p_{A^{-1}(AB)A} = p_{AB}$.
- If $B$ is invertible, then $AB = B^{-1}(BA)B$, so similarity invariance gives $p_{AB} = p_{B^{-1}(BA)B} = p_{BA}$.

---
### Part 2 (Duality Invariance: $p_{T'} = p_T$)
Because $V$ is finite-dimensional, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] ensures that $V'$ is finite-dimensional, so $T' \in \mathcal{L}(V')$ possesses a well-defined minimal polynomial $p_{T'} \in \mathcal{P}(\mathbb{F})$.

First prove by induction on $k \ge 0$ that $(T^k)' = (T')^k$ in $\mathcal{L}(V')$:
- *Base Case ($k = 0$):* $(T^0)' = I_V' = I_{V'} = (T')^0$ by the [[Proof of Algebraic Properties of Dual Maps|dual of the identity operator]].
- *Inductive Step:* Assume $(T^k)' = (T')^k$ for a fixed $k \ge 0$. Using $T^{k+1} = T^k T$ (by [[Proof of Exponent Laws for Linear Operators|operator exponent laws]]) and the [[Proof of Algebraic Properties of Dual Maps|dual of a composition]]:
$$
\begin{gather}
(T^{k+1})' = (T^k T)' = T' (T^k)' = T' (T')^k = (T')^{k+1}. \tag{3}
\end{gather}
Now let $q(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{F})$ be arbitrary. Using [[Proof of Algebraic Properties of Dual Maps|linearity of the dual map]] together with step 3 gives:
$$
\begin{gather}
\big(q(T)\big)' = \left(\sum_{k=0}^m a_k T^k\right)' = \sum_{k=0}^m a_k (T^k)' = \sum_{k=0}^m a_k (T')^k = q(T'). \tag{4}
\end{gather}
Taking $q = p_T$ in step 4 and using $p_T(T) = 0_{\mathcal{L}(V)}$ (whose dual map is $(0_{\mathcal{L}(V)})'(\varphi) = \varphi \circ 0_{\mathcal{L}(V)} = 0_{V'}$ for all $\varphi \in V'$, hence $0_{\mathcal{L}(V')}$) gives $p_T(T') = (p_T(T))' = 0_{\mathcal{L}(V')}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T'$, $p_{T'}$ divides $p_T$.

Conversely, setting $q = p_{T'}$ in step 4 gives $(p_{T'}(T))' = p_{T'}(T') = 0_{\mathcal{L}(V')}$. Consequently, for every $v \in V$ and every $\varphi \in V'$:
$$
\begin{gather}
\varphi\big(p_{T'}(T)v\big) = \big((p_{T'}(T))'(\varphi)\big)(v) = 0_{V'}(v) = 0_{\mathbb{F}}. \tag{5}
\end{gather}
If $p_{T'}(T)v \neq 0_V$ for some $v \in V$, then [[Proof of Separation by Linear Functionals and Null-Space Proportionality|separation by linear functionals]] would produce a linear functional $\varphi \in V'$ with $\varphi(p_{T'}(T)v) \neq 0_{\mathbb{F}}$, contradicting step 5. Hence $p_{T'}(T)v = 0_V$ for every $v \in V$, so $p_{T'}(T) = 0_{\mathcal{L}(V)}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T$, $p_T$ divides $p_{T'}$. Because $p_T$ and $p_{T'}$ are monic polynomials dividing each other, $p_{T'} = p_T$.

---
### Part 3 (Complexification Invariance: $p_{T_{\mathbb{C}}} = p_T$ When $\mathbb{F} = \mathbb{R}$)
Assume $\mathbb{F} = \mathbb{R}$. Because [[Proof of Complex Vector Space Structure of Complexification|$V_{\mathbb{C}}$ is a complex vector space]] of [[Proof of Basis Preservation under Complexification|the same finite dimension]] and [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification|$T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$]], $p_{T_{\mathbb{C}}} \in \mathcal{P}(\mathbb{C})$ exists.

For any $A, B \in \mathcal{L}(V)$, $a, b \in \mathbb{R}$, and $u, v \in V$, the [[Chapter 2 - Null Spaces and Ranges|definition of complexification]] gives:
$$
\begin{align}
(AB)_{\mathbb{C}}(u + iv) &= ABu + iABv = A_{\mathbb{C}}(Bu + iBv) = (A_{\mathbb{C}} B_{\mathbb{C}})(u + iv), \tag{6} \\[2mm]
(aA + bB)_{\mathbb{C}}(u + iv) &= (aAu + bBu) + i(aAv + bBv) = (a A_{\mathbb{C}} + b B_{\mathbb{C}})(u + iv). \tag{7}
\end{align}
$$
Moreover, $(I_V)_{\mathbb{C}}(u + iv) = u + iv = I_{V_{\mathbb{C}}}(u + iv)$. By step 6 and induction on $k \ge 0$, $(T^k)_{\mathbb{C}} = (T_{\mathbb{C}})^k$ for all $k \ge 0$; combining this with step 7 shows that $(q(T))_{\mathbb{C}} = q(T_{\mathbb{C}})$ for every $q \in \mathcal{P}(\mathbb{R})$ (viewing $q$ with real coefficients as an element of $\mathcal{P}(\mathbb{C})$). Taking $q = p_T$ yields:
$$
\begin{gather}
p_T(T_{\mathbb{C}}) = \big(p_T(T)\big)_{\mathbb{C}} = (0_{\mathcal{L}(V)})_{\mathbb{C}} = 0_{\mathcal{L}(V_{\mathbb{C}})}. \tag{8}
\end{gather}
By step 8 and the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T_{\mathbb{C}}$ over $\mathbb{C}$, $p_{T_{\mathbb{C}}}$ divides $p_T$ in $\mathcal{P}(\mathbb{C})$, which implies $\deg p_{T_{\mathbb{C}}} \le \deg p_T$.

Conversely, let $m := \deg p_{T_{\mathbb{C}}} \ge 0$ and write $p_{T_{\mathbb{C}}}(z) = \sum_{k=0}^m (a_k + i b_k) z^k$ with $a_k, b_k \in \mathbb{R}$, $a_m = 1$, and $b_m = 0$ (since $p_{T_{\mathbb{C}}}$ is monic). Define $r, s \in \mathcal{P}(\mathbb{R})$ by $r(z) := \sum_{k=0}^m a_k z^k$ (which is monic of degree $m$) and $s(z) := \sum_{k=0}^m b_k z^k$. For every $u \in V$, $(T_{\mathbb{C}})^k(u + i0_V) = T^k u + i0_V$ for all $k \ge 0$, so [[Proof of Complex Vector Space Structure of Complexification|complex scalar multiplication]] in $V_{\mathbb{C}}$ gives:
$$
\begin{gather}
0_V + i0_V = p_{T_{\mathbb{C}}}(T_{\mathbb{C}})(u + i0_V) = \sum_{k=0}^m (a_k + i b_k)(T^k u + i0_V) = \left(\sum_{k=0}^m a_k T^k u\right) + i\left(\sum_{k=0}^m b_k T^k u\right) = r(T)u + i\, s(T)u. \tag{9}
\end{gather}
By ordered pair equality in $V_{\mathbb{C}}$, step 9 forces $r(T)u = 0_V$ for all $u \in V$, hence $r(T) = 0_{\mathcal{L}(V)}$. Because $r \in \mathcal{P}(\mathbb{R})$ is monic of degree $m$, the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T$ over $\mathbb{R}$ implies $p_T \mid r$, so $\deg p_T \le \deg r = m = \deg p_{T_{\mathbb{C}}}$.

Combining $\deg p_{T_{\mathbb{C}}} \le \deg p_T$ and $\deg p_T \le \deg p_{T_{\mathbb{C}}}$ gives $\deg p_T = \deg p_{T_{\mathbb{C}}}$. Because $p_{T_{\mathbb{C}}}$ divides $p_T$ in $\mathcal{P}(\mathbb{C})$ and both polynomials are monic of equal degree, $p_T = c\, p_{T_{\mathbb{C}}}$ for a nonzero scalar $c \in \mathbb{C}$, and comparing leading coefficients forces $c = 1_{\mathbb{C}}$, establishing $p_{T_{\mathbb{C}}} = p_T$.
$$\textbf{Q.E.D.}$$
