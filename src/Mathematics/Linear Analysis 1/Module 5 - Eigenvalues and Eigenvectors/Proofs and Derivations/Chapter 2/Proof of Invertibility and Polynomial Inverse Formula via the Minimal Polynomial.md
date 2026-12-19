---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] $p_T \in \mathcal{P}(\mathbb{F})$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $T(x_1, x_2) := (x_1 + x_2, 2x_2)$—where $p_T(z) = z^2 - 3z + 2$ has constant term $2 \neq 0_{\mathbb{F}}$, $T^{-1} = -\frac{1}{2}(-3I_{\mathbb{F}^2} + T)$, $p_{T^{-1}}(z) = z^2 - \frac{3}{2}z + \frac{1}{2}$, and $I_{\mathbb{F}^2} = \frac{3}{2}T - \frac{1}{2}T^2 \in \operatorname{span}(T, T^2)$—supplies an explicit non-degenerate witness satisfying all three parts simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]], so $T = I_{\{0_V\}} = 0_{\mathcal{L}(V)}$ is invertible (with $T^{-1} = I_{\{0_V\}}$), $p_T = 1_{\mathbb{F}}$ has constant term $p_T(0_{\mathbb{F}}) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, and the empty list spanning $\operatorname{span}() = \{0_{\mathcal{L}(V)}\} = \{I_V\}$ contains $I_V$. Thus Parts 1 and 3 hold when $\dim V = 0$, while Part 2 explicitly assumes $\dim V \ge 1$. Assume henceforth that $n := \dim V \ge 1$.

---
### Part 1 (Constant-Term Criterion for Non-Invertibility)
Because $V$ is finite-dimensional, the [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces|equivalent conditions for eigenvalues on finite-dimensional spaces]] (applied at $\lambda = 0_{\mathbb{F}}$) and part (a) of the [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|identification of eigenvalues with zeros of the minimal polynomial]] yield the chain of equivalences:
$$
\begin{align}
T \text{ is not invertible} &\iff 0_{\mathbb{F}} \text{ is an eigenvalue of } T \nonumber \\[2mm]
&\iff p_T(0_{\mathbb{F}}) = 0_{\mathbb{F}}. \tag{1}
\end{align}
Because $p_T(0_{\mathbb{F}})$ equals the constant term of $p_T$, step 1 establishes Part 1.

---
### Part 2 (Explicit Polynomial Formula for $T^{-1}$ and $p_{T^{-1}}$)
Assume $T$ is invertible and $n = \dim V \ge 1$. Because $V \neq \{0_V\}$, $I_V \neq 0_{\mathcal{L}(V)}$, so $m := \deg p_T \ge 1$. By Part 1, the constant term $c_0 := p_T(0_{\mathbb{F}})$ satisfies $c_0 \neq 0_{\mathbb{F}}$. Write:
$$
\begin{gather}
p_T(z) = c_0 + c_1 z + \cdots + c_{m-1} z^{m-1} + c_m z^m, \qquad \text{with } c_m = 1_{\mathbb{F}}. \tag{2}
\end{gather}
Define $S \in \mathcal{L}(V)$ by:
$$
\begin{gather}
S := -\frac{1}{c_0}\left(c_1 I_V + c_2 T + \cdots + c_{m-1} T^{m-2} + T^{m-1}\right) = -\frac{1}{c_0} \sum_{k=1}^m c_k T^{k-1}. \tag{3}
\end{gather}
Using [[Proof of Algebraic Properties of Products of Linear Maps|distributivity of composition]], part 1 of the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]], step 2, and $p_T(T) = 0_{\mathcal{L}(V)}$:
$$
\begin{align}
T S = S T &= -\frac{1}{c_0} \sum_{k=1}^m c_k T^k = -\frac{1}{c_0}\big(p_T(T) - c_0 I_V\big) \nonumber \\[2mm]
&= -\frac{1}{c_0}\big(0_{\mathcal{L}(V)} - c_0 I_V\big) = I_V. \tag{4}
\end{align}
By step 4 and the [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|uniqueness of operator inverses]], $T^{-1} = S$, establishing the polynomial inverse formula in step 3.

Next define $q \in \mathcal{P}(\mathbb{F})$ by:
$$
\begin{gather}
q(z) := c_0^{-1}\big(c_m + c_{m-1} z + \cdots + c_1 z^{m-1} + c_0 z^m\big) = c_0^{-1}\sum_{j=0}^m c_{m-j} z^j. \tag{5}
\end{gather}
Because $c_0^{-1} c_0 = 1_{\mathbb{F}}$, $q$ is monic of degree $m$. Applying part 2 of the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]] ($(T^{-1})^j T^m = T^{m-j}$) and step 2 gives:
$$
\begin{align}
q(T^{-1}) T^m &= c_0^{-1}\sum_{j=0}^m c_{m-j} (T^{-1})^j T^m = c_0^{-1}\sum_{j=0}^m c_{m-j} T^{m-j} \nonumber \\[2mm]
&= c_0^{-1} p_T(T) = 0_{\mathcal{L}(V)}. \tag{6}
\end{align}
Multiplying step 6 on the right by $(T^{-1})^m$ and using $T^m (T^{-1})^m = I_V$ (by part 2 of the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]]) yields $q(T^{-1}) = 0_{\mathcal{L}(V)}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T^{-1}$, $p_{T^{-1}}$ divides $q$, so $\deg p_{T^{-1}} \le \deg q = m = \deg p_T$. Reversing the roles of $T$ and $T^{-1}$ (using $(T^{-1})^{-1} = T$ from the [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|algebraic laws of operator inverses]]) gives $\deg p_T \le \deg p_{T^{-1}}$. Hence $\deg p_{T^{-1}} = m = \deg q$. Because $p_{T^{-1}}$ and $q$ are both monic polynomials of the same degree with $p_{T^{-1}} \mid q$, $p_{T^{-1}} = q$, matching step 5.

---
### Part 3 (Span Characterization of Invertibility)
1. **Forward Direction ($T$ invertible $\implies I_V \in \operatorname{span}(T, T^2, \dots, T^n)$):**
   Assume $T$ is invertible. By the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|degree bound of the minimal polynomial]], $m := \deg p_T \le n$. Multiplying step 3 on the left by $T$ and using $T T^{-1} = I_V$ yields:
$$
\begin{gather}
I_V = T T^{-1} = -\frac{1}{c_0} \sum_{k=1}^m c_k T^k \in \operatorname{span}(T, T^2, \dots, T^m) \subseteq \operatorname{span}(T, T^2, \dots, T^n). \tag{7}
\end{gather}
2. **Converse Direction ($I_V \in \operatorname{span}(T, T^2, \dots, T^n) \implies T$ invertible):**
   Assume $I_V \in \operatorname{span}(T, T^2, \dots, T^n)$, so there exist scalars $b_1, \dots, b_n \in \mathbb{F}$ such that:
$$
\begin{gather}
I_V = \sum_{k=1}^n b_k T^k. \tag{8}
\end{gather}
   Define $B := \sum_{k=1}^n b_k T^{k-1} \in \mathcal{L}(V)$. By [[Proof of Algebraic Properties of Products of Linear Maps|distributivity of composition]] and step 8, $TB = BT = \sum_{k=1}^n b_k T^k = I_V$. By the [[Chapter 4 - Invertibility and Isomorphisms|definition of invertibility]], $T$ is invertible (with inverse $B$).
$$\textbf{Q.E.D.}$$
