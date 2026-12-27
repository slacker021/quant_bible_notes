---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $U$ be a subspace of $V$. Because every subspace of a finite-dimensional vector space is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]], $U$ is finite-dimensional, and the annihilator $U^0$ is a [[Proof that the Annihilator Is a Subspace|subspace]] of $V'$. Taking $V = \mathbb{F}^3$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ with $U = \{(x_1, x_2, 0_{\mathbb{F}}) : x_1, x_2 \in \mathbb{F}\}$—where $\dim V = 3$, $\dim U = 2$, $U^0 = \operatorname{span}(\varphi_3)$ for $\varphi_3(x_1, x_2, x_3) := x_3$, and $\dim U^0 = 1 = 3 - 2 = \dim V - \dim U$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($U = \{0_V\}$ and $U = V$)
1. **Zero Subspace ($U = \{0_V\}$, including $V = \{0_V\}$):** Here $\dim U = 0$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] and $U^0 = \{0_V\}^0 = V'$ (because $\varphi(0_V) = 0_{\mathbb{F}}$ for all $\varphi \in V'$ since linear maps [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preserve zero]]). Because $V'$ is finite-dimensional with $\dim V' = \dim V$ by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension formula for the dual space]], it follows that $\dim U^0 = \dim V' = \dim V = \dim V - 0 = \dim V - \dim U$.
2. **Full Ambient Space ($U = V$):** Here $\dim U = \dim V$, and $0_{V'} \in V^0$ (as $V^0$ is a subspace of $V'$), while any $\varphi \in V^0$ satisfies $\varphi(v) = 0_{\mathbb{F}} = 0_{V'}(v)$ for all $v \in V$, so $\varphi = 0_{V'}$ by [[Chapter 4 - Functions and Cardinality|function equality]]; thus $V^0 = \{0_{V'}\}$. Hence $\dim V^0 = 0 = \dim V - \dim V = \dim V - \dim U$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]].

---
### Proof via the Dual of the Inclusion Map $i$
Define the inclusion map $i : U \to V$ by $i(u) := u$ for every $u \in U$. Because the vector space operations on $U$ are the [[Proof of the Subspace Criterion|restrictions]] of those on $V$, for all $u_1, u_2 \in U$ and $\lambda \in \mathbb{F}$:
$$
\begin{gather}
i(u_1 + u_2) = u_1 + u_2 = i(u_1) + i(u_2) \qquad \text{and} \qquad i(\lambda u_1) = \lambda u_1 = \lambda i(u_1) \tag{1}
\end{gather}
$$
Step 1 verifies that $i$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]], so $i \in \mathcal{L}(U, V)$. Its [[Proof of Algebraic Properties of Dual Maps|dual map]] $i'$ therefore belongs to $\mathcal{L}(V', U')$.

Because $V$ is finite-dimensional, $V'$ is finite-dimensional with $\dim V' = \dim V$ by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension formula for the dual space]]. Applying the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $i' \in \mathcal{L}(V', U')$ guarantees that $\operatorname{null} i'$ and $\operatorname{range} i'$ are finite-dimensional and satisfy:
$$
\begin{gather}
\dim \operatorname{range} i' + \dim \operatorname{null} i' = \dim V' = \dim V \tag{2}
\end{gather}
$$

1. **Identification of $\operatorname{null} i' = U^0$:** Let $\varphi \in V'$ be arbitrary. By definition of $i'$, $i'(\varphi) = \varphi \circ i \in U'$. Using [[Chapter 4 - Functions and Cardinality|function equality]] and $i(u) = u$:
$$
\begin{gather}
\varphi \in \operatorname{null} i' \iff i'(\varphi) = 0_{U'} \iff (\varphi \circ i)(u) = 0_{\mathbb{F}}\ \forall u \in U \iff \varphi(u) = 0_{\mathbb{F}}\ \forall u \in U \iff \varphi \in U^0 \tag{3}
\end{gather}
$$
   Step 3 proves $\operatorname{null} i' = U^0$.
2. **Identification of $\operatorname{range} i' = U'$:** By definition, $\operatorname{range} i' \subseteq U'$. Conversely, let $\psi \in U' = \mathcal{L}(U, \mathbb{F})$ be arbitrary. Because $V$ is finite-dimensional and $U$ is a subspace of $V$, $\psi$ [[Proof of Extension of Linear Maps from Subspaces|extends]] to a linear functional $\varphi \in \mathcal{L}(V, \mathbb{F}) = V'$ such that $\varphi(u) = \psi(u)$ for every $u \in U$. Thus $(i'(\varphi))(u) = (\varphi \circ i)(u) = \varphi(u) = \psi(u)$ for all $u \in U$, whence function equality gives $i'(\varphi) = \psi$ and $\psi \in \operatorname{range} i'$. Therefore $\operatorname{range} i' = U'$.

Because $U$ is finite-dimensional, $\dim U' = \dim U$ by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension formula for the dual space]], so $\dim \operatorname{range} i' = \dim U' = \dim U$. Substituting this and $\operatorname{null} i' = U^0$ (from step 3) into step 2 yields:
$$
\begin{gather}
\dim U + \dim U^0 = \dim V \tag{4}
\end{gather}
$$
Subtracting the finite integer $\dim U$ from both sides of step 4 establishes $\dim U^0 = \dim V - \dim U$.
$$\textbf{Q.E.D.}$$