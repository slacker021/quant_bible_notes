---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a [[Chapter 3 - Dimension|finite-dimensional vector space]] over $\mathbb{F}$, let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] $p_T \in \mathcal{P}(\mathbb{F})$, and let $q \in \mathcal{P}(\mathbb{F})$ be an [[Chapter 1 - Polynomials and Factorization|arbitrary polynomial]]. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with $T(x_1, x_2) := (x_1, 2x_2)$ and $q(z) := (z - 1_{\mathbb{F}})(z - 2)(z + 3)$—where $p_T(z) = (z - 1_{\mathbb{F}})(z - 2)$, $q = p_T \cdot (z + 3)$, and $q(T) = 0_{\mathcal{L}(\mathbb{F}^2)}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Forward Direction ($q(T) = 0_{\mathcal{L}(V)} \implies p_T \mid q$)
Assume $q(T) = 0_{\mathcal{L}(V)}$. Because $p_T$ is monic, $p_T \neq 0_{\mathcal{P}(\mathbb{F})}$. Applying the [[Proof of the Division Algorithm for Polynomials|division algorithm for polynomials]] to divide $q$ by $p_T$ yields polynomials $s, r \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
q = p_T s + r \qquad \text{and} \qquad \deg r < \deg p_T, \tag{1}
\end{gather}
where $\deg 0_{\mathcal{P}(\mathbb{F})} := -\infty$ by [[Chapter 1 - Polynomials and Factorization|convention]]. Evaluating step 1 at $T$ via [[Proof of Algebraic Properties of Operator Polynomial Evaluation|linearity and multiplicativity of operator polynomial evaluation]] and using $q(T) = 0_{\mathcal{L}(V)}$ and $p_T(T) = 0_{\mathcal{L}(V)}$ gives:
$$
\begin{gather}
0_{\mathcal{L}(V)} = q(T) = p_T(T) s(T) + r(T) = 0_{\mathcal{L}(V)} s(T) + r(T) = r(T), \tag{2}
\end{gather}
where $0_{\mathcal{L}(V)} s(T) = 0_{\mathcal{L}(V)}$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] applied to $0_{\mathcal{L}(V)}$.

Suppose for the sake of contradiction that $r \neq 0_{\mathcal{P}(\mathbb{F})}$. Let $d := \deg r \ge 0$, and let $a \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ be the [[Proof of Structure and Dimensionality of Polynomial Spaces|leading coefficient]] of $r$. Then $a^{-1} r \in \mathcal{P}(\mathbb{F})$ is a monic polynomial of degree $d < \deg p_T$ satisfying, by [[Proof of Algebraic Properties of Operator Polynomial Evaluation|linearity of operator polynomial evaluation]] and step 2:
$$
\begin{gather}
(a^{-1} r)(T) = a^{-1} r(T) = a^{-1} 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}, \tag{3}
\end{gather}
contradicting the definition of $p_T$ as a monic polynomial of smallest degree annihilating $T$. Therefore $r = 0_{\mathcal{P}(\mathbb{F})}$, so step 1 reduces to $q = p_T s$, proving that $q$ is a polynomial multiple of $p_T$.

---
### Converse Direction ($p_T \mid q \implies q(T) = 0_{\mathcal{L}(V)}$)
Assume $q$ is a polynomial multiple of $p_T$, so there exists $s \in \mathcal{P}(\mathbb{F})$ such that $q = p_T s$. Applying [[Proof of Algebraic Properties of Operator Polynomial Evaluation|multiplicativity of operator polynomial evaluation]], $p_T(T) = 0_{\mathcal{L}(V)}$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields:
$$
\begin{gather}
q(T) = (p_T s)(T) = p_T(T) s(T) = 0_{\mathcal{L}(V)} s(T) = 0_{\mathcal{L}(V)}, \tag{4}
\end{gather}
completing the equivalence.
$$\textbf{Q.E.D.}$$
