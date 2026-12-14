---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $R, S, T, U \in \mathcal{L}(V)$ be [[Chapter 1 - Vector Space of Linear Maps|linear operators]] on $V$, and let $c_1, c_2 \in \mathbb{F}$. For Part 5, suppose additionally that $V$ is finite-dimensional with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 0$ and [[Chapter 2 - Bases|ordered basis]] $v_1, \dots, v_n$ (empty when $n = 0$). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (with its [[Proof of Algebraic Properties of Fn|standard vector space structure]]) with standard basis $(e_1, e_2)$, $R(x_1, x_2) := (x_2, 0_{\mathbb{F}})$, $S(x_1, x_2) := (0_{\mathbb{F}}, x_1)$, $T(x_1, x_2) := (x_1, 2x_2)$, $U(x_1, x_2) := (x_1 + x_2, x_2)$, $c_1 := 1_{\mathbb{F}}$, and $c_2 := 1_{\mathbb{F}} + 1_{\mathbb{F}}$—where $[R, S](x_1, x_2) = (x_1, -x_2) \neq 0_{\mathbb{F}^2}$, $[S, R] = -[R, S]$, $[R, [S, T]] + [S, [T, R]] + [T, [R, S]] = 0_{\mathcal{L}(\mathbb{F}^2)}$, and $\mathcal{M}([R, S]) = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & -1_{\mathbb{F}} \end{pmatrix} = [\mathcal{M}(R), \mathcal{M}(S)]$—supplies an explicit non-degenerate witness satisfying all five parts simultaneously.

---
### Part 1 (Bilinearity)
By the [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of operator products]] and the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of $\mathcal{L}(V)$]], all operator products and linear combinations below lie in $\mathcal{L}(V)$, operator multiplication distributes over operator addition from both left and right, and scalar multiplication satisfies $A(c B) = c(AB) = (cA)B$ for all $A, B \in \mathcal{L}(V)$ and $c \in \mathbb{F}$. Computing $[c_1 R + c_2 S, T]$ and $[R, c_1 S + c_2 T]$ directly gives:
$$
\begin{align}
[c_1 R + c_2 S, T] &= (c_1 R + c_2 S)T - T(c_1 R + c_2 S) \nonumber \\[2mm]
&= c_1 RT + c_2 ST - c_1 TR - c_2 TS \nonumber \\[2mm]
&= c_1(RT - TR) + c_2(ST - TS) = c_1[R, T] + c_2[S, T], \tag{1} \\[3.5mm]
[R, c_1 S + c_2 T] &= R(c_1 S + c_2 T) - (c_1 S + c_2 T)R \nonumber \\[2mm]
&= c_1 RS + c_2 RT - c_1 SR - c_2 TR \nonumber \\[2mm]
&= c_1(RS - SR) + c_2(RT - TR) = c_1[R, S] + c_2[R, T]. \tag{2}
\end{align}
$$
Step 1 and step 2 establish bilinearity of the commutator bracket.

---
### Part 2 (Alternating Property and Antisymmetry)
By definition of the commutator bracket and [[Proof of Elementary Arithmetic Properties of Vector Spaces|additive inverses]] in the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space $\mathcal{L}(V)$]]:
$$
\begin{gather}
[S, S] = SS - SS = 0_{\mathcal{L}(V)} \qquad \text{and} \qquad [S, T] = ST - TS = -(TS - ST) = -[T, S]. \tag{3}
\end{gather}
$$
Step 3 establishes both identities.

---
### Part 3 (Leibniz Derivation Identities)
Applying [[Proof of Algebraic Properties of Products of Linear Maps|associativity and distributivity of operator multiplication]] together with additive cancellation of $TSU - TSU = 0_{\mathcal{L}(V)}$ and $SUT - SUT = 0_{\mathcal{L}(V)}$ yields:
$$
\begin{align}
[S, TU] &= S(TU) - (TU)S = (STU - TSU) + (TSU - TUS) \nonumber \\[2mm]
&= (ST - TS)U + T(SU - US) = [S, T]U + T[S, U], \tag{4} \\[3.5mm]
[ST, U] &= (ST)U - U(ST) = (STU - SUT) + (SUT - UST) \nonumber \\[2mm]
&= S(TU - UT) + (SU - US)T = S[T, U] + [S, U]T. \tag{5}
\end{align}
$$
Step 4 and step 5 establish both Leibniz derivation rules.

---
### Part 4 (Jacobi Identity)
Expanding each nested commutator using Part 1 (step 1 and step 2) and [[Proof of Algebraic Properties of Products of Linear Maps|associativity of operator multiplication]] gives:
$$
\begin{align}
[R, [S, T]] &= [R, ST - TS] = [R, ST] - [R, TS] = RST - STR - RTS + TSR, \tag{6} \\[2mm]
[S, [T, R]] &= [S, TR - RT] = [S, TR] - [S, RT] = STR - TRS - SRT + RTS, \tag{7} \\[2mm]
[T, [R, S]] &= [T, RS - SR] = [T, RS] - [T, SR] = TRS - RST - TSR + SRT. \tag{8}
\end{align}
$$
Summing step 6, step 7, and step 8 and regrouping matching operator products with opposite signs in the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space $\mathcal{L}(V)$]] produces:
$$
\begin{align}
[R, [S, T]] + [S, [T, R]] + [T, [R, S]] &= (RST - RST) + (STR - STR) + (TRS - TRS) \nonumber \\[2mm]
&\quad + (TSR - TSR) + (RTS - RTS) + (SRT - SRT) \nonumber \\[2mm]
&= 0_{\mathcal{L}(V)}. \tag{9}
\end{align}
$$
Step 9 establishes the Jacobi identity.

---
### Part 5 (Matrix Correspondence)
If $n = \dim V = 0$, then $V = \{0_V\}$, so $[S, T] = 0_{\mathcal{L}(\{0_V\})}$ and $\mathcal{M}(S) = \mathcal{M}(T) = \mathcal{M}([S, T])$ is the unique [[Chapter 3 - Upper-Triangular Matrices|empty $0$-by-$0$ matrix]], whence $\mathcal{M}([S, T]) = [\mathcal{M}(S), \mathcal{M}(T)]$ holds unconditionally.

Suppose now that $n \ge 1$ and $v_1, \dots, v_n$ is a basis of $V$. Applying [[Proof of Linearity of Matrix Representation|linearity of the matrix representation]] and the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]] with respect to $(v_1, \dots, v_n)$ yields:
$$
\begin{align}
\mathcal{M}\big([S, T], (v_1, \dots, v_n)\big) &= \mathcal{M}\big(ST - TS, (v_1, \dots, v_n)\big) \nonumber \\[2mm]
&= \mathcal{M}\big(ST, (v_1, \dots, v_n)\big) - \mathcal{M}\big(TS, (v_1, \dots, v_n)\big) \nonumber \\[2mm]
&= \mathcal{M}(S)\mathcal{M}(T) - \mathcal{M}(T)\mathcal{M}(S) = [\mathcal{M}(S), \mathcal{M}(T)], \tag{10}
\end{align}
$$
where $\mathcal{M}(S) := \mathcal{M}\big(S, (v_1, \dots, v_n)\big)$ and $\mathcal{M}(T) := \mathcal{M}\big(T, (v_1, \dots, v_n)\big)$. Step 10 completes the proof.
$$\textbf{Q.E.D.}$$
