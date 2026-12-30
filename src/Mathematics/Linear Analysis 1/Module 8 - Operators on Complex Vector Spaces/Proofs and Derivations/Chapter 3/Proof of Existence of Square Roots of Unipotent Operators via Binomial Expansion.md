---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $N \in \mathcal{L}(V)$ be a [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators|nilpotent operator]] on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]) with index of nilpotency $r \ge 1$, so that $N^r = 0_{\mathcal{L}(V)}$. Using the convention $N^0 := I_V$, and noting that $k! \neq 0_{\mathbb{F}}$ for every integer $k \ge 1$ because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero, the generalized binomial coefficients $\binom{1/2}{k} \in \mathbb{Q} \subseteq \mathbb{F}$ ($k \ge 0$), the truncated binomial polynomial $q_{1/2} \in \mathcal{P}(\mathbb{F})$ ([[Chapter 1 - Polynomials and Factorization]]), and the operator $R := q_{1/2}(N) = \sum_{k=0}^{r-1} \binom{1/2}{k} N^k \in \mathcal{L}(V)$ are all well-defined. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $N(0_{\mathbb{F}}, 1_{\mathbb{F}}) = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_{\mathbb{F}^2}$ and $N^2 = 0_{\mathcal{L}(V)}$, giving index $r = 2$—supplies an explicit non-degenerate witness: $R = I_V + \frac{1}{2}N$ satisfies $R^2 = I_V + N + \frac{1}{4}N^2 = I_V + N$, is invertible with $R^{-1} = I_V - \frac{1}{2}N$, and commutes with every operator in $\mathcal{L}(V)$ that commutes with $N$.

---
# Case 1
Suppose $r = 1$. Then $N = N^1 = 0_{\mathcal{L}(V)}$ and $q_{1/2}(z) = \binom{1/2}{0} z^0 = 1_{\mathbb{F}}$, so $R = q_{1/2}(N) = I_V$. Consequently, $R^2 = I_V^2 = I_V = I_V + 0_{\mathcal{L}(V)} = I_V + N$, $R = I_V$ is invertible in $\mathcal{L}(V)$ with $R^{-1} = I_V$, and every $T \in \mathcal{L}(V)$ satisfies $TR = T I_V = T = I_V T = RT$.

---
# Case 2
Assume henceforth that $r \ge 2$. Expanding $q_{1/2}(z)^2$ via polynomial multiplication gives
$$
\begin{gather}
q_{1/2}(z)^2 = \sum_{s=0}^{2r-2} d_s z^s, \qquad d_s := \sum_{\substack{j + k = s \\ 0 \le j, k \le r-1}} \binom{1/2}{j}\binom{1/2}{k}. \tag{1}
\end{gather}
$$
For every integer $s$ with $0 \le s \le r - 1$, each pair of nonnegative integers $(j, k)$ satisfying $j + k = s$ automatically satisfies $0 \le j \le s \le r - 1$ and $0 \le k \le s \le r - 1$; hence
$$
\begin{gather}
d_s = \sum_{j=0}^{s} \binom{1/2}{j}\binom{1/2}{s-j} \qquad (0 \le s \le r - 1). \tag{2}
\end{gather}
$$

To evaluate the sum in step 2, define for each integer $s \ge 0$ the polynomials $P_s, S_s \in \mathcal{P}(\mathbb{F})$ by
$$
\begin{gather}
P_s(x) := \sum_{j=0}^{s} \binom{x}{j}\binom{x}{s-j}, \qquad S_s(x) := \binom{2x}{s}, \tag{3}
\end{gather}
$$
where $\binom{x}{0} := 1_{\mathbb{F}}$ and $\binom{x}{j} := \frac{x(x - 1_{\mathbb{F}})\cdots(x - (j-1)1_{\mathbb{F}})}{j!}$ for $j \ge 1$. By [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]], each product $\binom{x}{j}\binom{x}{s-j}$ has degree $j + (s - j) = s$, and $\binom{2x}{s}$ has degree $s$, so both $P_s$ and $S_s$ belong to $\mathcal{P}_s(\mathbb{F})$. For each integer $t \in \{s, s + 1, \dots, 2s\}$, all three quantities $\binom{t}{j}$, $\binom{t}{s-j}$ ($0 \le j \le s$), and $\binom{2t}{s}$ coincide with the ordinary binomial coefficients; comparing the coefficient of $z^s$ on both sides of $(1_{\mathbb{F}} + z)^t(1_{\mathbb{F}} + z)^t = (1_{\mathbb{F}} + z)^{2t}$ (via coefficient uniqueness from [[Proof of Structure and Dimensionality of Polynomial Spaces]]) yields the Vandermonde identity $P_s(t) = S_s(t)$. Because $s, s + 1, \dots, 2s$ are $s + 1$ distinct scalars in $\mathbb{F}$, [[Proof of Finite-Point Polynomial Identity Principle]] implies $P_s = S_s$ identically in $\mathcal{P}_s(\mathbb{F})$. Evaluating at $x = \frac{1}{2}$ yields
$$
\begin{gather}
\sum_{j=0}^{s} \binom{1/2}{j}\binom{1/2}{s-j} = \binom{1_{\mathbb{F}}}{s} = \begin{cases} 1_{\mathbb{F}} & \text{if } s \in \{0, 1\}, \\ 0_{\mathbb{F}} & \text{if } s \ge 2. \end{cases} \tag{4}
\end{gather}
$$
(For $s \ge 2$, the factor $1_{\mathbb{F}} - 1_{\mathbb{F}} = 0_{\mathbb{F}}$ appears in the numerator of $\binom{1_{\mathbb{F}}}{s}$.)

Because $r \ge 2$, the indices $s = 0$ and $s = 1$ both satisfy $0 \le s \le r - 1 \le 2r - 2$. Combining steps 1, 2, and 4 shows that $d_0 = 1_{\mathbb{F}}$, $d_1 = 1_{\mathbb{F}}$, and $d_s = 0_{\mathbb{F}}$ for every integer $s$ with $2 \le s \le r - 1$. Defining $g(z) := \sum_{s=r}^{2r-2} d_s z^{s-r} \in \mathcal{P}(\mathbb{F})$ (a nonempty sum since $r \ge 2$ implies $2r - 2 \ge r$) therefore yields
$$
\begin{gather}
q_{1/2}(z)^2 = 1_{\mathbb{F}} + z + z^r g(z). \tag{5}
\end{gather}
$$
Evaluating step 5 at $N$ via Parts 1 and 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] (which hold on arbitrary vector spaces) and substituting $N^r = 0_{\mathcal{L}(V)}$ yields
$$
\begin{gather}
R^2 = \big(q_{1/2}(N)\big)^2 = I_V + N + N^r g(N) = I_V + N + 0_{\mathcal{L}(V)} g(N) = I_V + N. \tag{6}
\end{gather}
$$
Hence $R$ is a square root of $I_V + N$.

To establish invertibility of $R$, apply Proposition 2 of [[Proof of Invertibility of Unipotent Perturbations of Nilpotent Operators]] to $N$ with $\lambda = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$: the operator $I_V + N$ is invertible in $\mathcal{L}(V)$ with inverse $U := u(N)$, where $u(z) := \sum_{k=0}^{r-1} (-1_{\mathbb{F}})^k z^k \in \mathcal{P}(\mathbb{F})$. Because both $R = q_{1/2}(N)$ and $U = u(N)$ are polynomials in $N$, Part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] gives $RU = UR$. Combining this commutation with step 6 and associativity of operator composition ([[Proof of Algebraic Properties of Products of Linear Maps]]) yields
$$
\begin{gather}
R(RU) = R^2 U = (I_V + N)U = I_V, \qquad (RU)R = R(UR) = R(RU) = I_V. \tag{7}
\end{gather}
$$
By [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]], step 7 proves that $R$ is invertible in $\mathcal{L}(V)$ with $R^{-1} = RU$.

Finally, let $T \in \mathcal{L}(V)$ satisfy $TN = NT$. Induction on $k \ge 0$ shows that $TN^k = N^k T$: for $k = 0$, $TN^0 = T I_V = T = I_V T = N^0 T$; and if $TN^k = N^k T$ holds for a fixed integer $k \ge 0$, then associativity of composition ([[Proof of Algebraic Properties of Products of Linear Maps]]), the exponent law $N^{k+1} = N N^k$ ([[Proof of Exponent Laws for Linear Operators]]), and $TN = NT$ give
$$
\begin{gather}
TN^{k+1} = T(N N^k) = (TN)N^k = (NT)N^k = N(TN^k) = N(N^k T) = N^{k+1} T. \tag{8}
\end{gather}
$$
Applying distributivity and scalar homogeneity of operator composition ([[Proof of Algebraic Properties of Products of Linear Maps]], extended inductively to finite sums) together with step 8 yields
$$
\begin{gather}
TR = T\left(\sum_{k=0}^{r-1} \binom{1/2}{k} N^k\right) = \sum_{k=0}^{r-1} \binom{1/2}{k} TN^k = \sum_{k=0}^{r-1} \binom{1/2}{k} N^k T = \left(\sum_{k=0}^{r-1} \binom{1/2}{k} N^k\right)T = RT. \tag{9}
\end{gather}
$$
Thus $R$ commutes with every operator in $\mathcal{L}(V)$ that commutes with $N$.
$$\textbf{Q.E.D.}$$
