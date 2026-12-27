---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ satisfying $\dim V > 1$, and let $\varphi \in \mathcal{L}(\mathcal{L}(V), \mathbb{F})$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] in the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space of linear maps]] satisfying $\varphi(ST) = \varphi(S)\varphi(T)$ for all $S, T \in \mathcal{L}(V)$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (a vector space by [[Proof of Algebraic Properties of Fn|algebraic properties of coordinate spaces]], with $\dim \mathbb{F}^2 = 2 > 1$) with the zero functional $\varphi := 0_{\mathcal{L}(\mathcal{L}(\mathbb{F}^2), \mathbb{F})}$—which satisfies $\varphi(ST) = 0_{\mathbb{F}} = 0_{\mathbb{F}} \cdot 0_{\mathbb{F}} = \varphi(S)\varphi(T)$ for all $S, T \in \mathcal{L}(\mathbb{F}^2)$—supplies an explicit non-vacuous witness satisfying all hypotheses simultaneously. (Note that the hypothesis $\dim V > 1$ is essential: when $\dim V = 1$, every operator has the form $\lambda I_V$ by the [[Proof of Scalar-Multiple Classification of Operators on One-Dimensional Spaces|scalar-multiple classification of operators on one-dimensional spaces]], and the nonzero map $\lambda I_V \mapsto \lambda$ is both linear and multiplicative.)

---
### Two-Sided Ideal Structure of $\operatorname{null} \varphi$
By the [[Proof that the Null Space Is a Subspace|subspace property of the null space]], $\operatorname{null} \varphi$ is a subspace of $\mathcal{L}(V)$. To verify that $\operatorname{null} \varphi$ is a two-sided ideal of the [[Chapter 1 - Vector Space of Linear Maps|operator algebra]] $\mathcal{L}(V)$, let $E \in \operatorname{null} \varphi$ and $T \in \mathcal{L}(V)$ be arbitrary. By the [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]], both $TE$ and $ET$ belong to $\mathcal{L}(V)$. Because $\varphi(E) = 0_{\mathbb{F}}$ by [[Chapter 2 - Null Spaces and Ranges|definition of the null space]] and $\varphi$ is multiplicative:
$$
\begin{gather}
\varphi(TE) = \varphi(T)\varphi(E) = \varphi(T) \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}, \qquad \varphi(ET) = \varphi(E)\varphi(T) = 0_{\mathbb{F}} \cdot \varphi(T) = 0_{\mathbb{F}} \tag{1}
\end{gather}
$$
Step 1 places both $TE \in \operatorname{null} \varphi$ and $ET \in \operatorname{null} \varphi$. Therefore $\operatorname{null} \varphi$ is a two-sided ideal of $\mathcal{L}(V)$.

Because $V$ is finite-dimensional, the [[Proof of Simplicity of the Operator Algebra|simplicity of the operator algebra]] applies to the two-sided ideal $\operatorname{null} \varphi \subseteq \mathcal{L}(V)$, forcing:
$$
\begin{gather}
\operatorname{null} \varphi = \{0_{\mathcal{L}(V)}\} \qquad \text{or} \qquad \operatorname{null} \varphi = \mathcal{L}(V) \tag{2}
\end{gather}
$$

---
### Elimination of the Zero Null-Space Case
Suppose for contradiction that $\operatorname{null} \varphi = \{0_{\mathcal{L}(V)}\}$. Put $n := \dim V$, so $n \ge 2$ by hypothesis. By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], let $v_1, \dots, v_n$ be a basis of $V$. Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]], define $S, T \in \mathcal{L}(V)$ uniquely by:
$$
\begin{gather}
Sv_1 := v_1, \qquad Sv_k := 0_V \quad (2 \le k \le n) \tag{3} \\[2mm]
Tv_1 := 0_V, \qquad Tv_2 := v_2, \qquad Tv_k := 0_V \quad (3 \le k \le n) \tag{4}
\end{gather}
$$
(where the third clause in step 4 is vacuous in the boundary case $n = 2$).

Because $v_1, \dots, v_n$ is linearly independent, the [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]] guarantee $v_1 \neq 0_V$ and $v_2 \neq 0_V$. Hence $Sv_1 = v_1 \neq 0_V$ and $Tv_2 = v_2 \neq 0_V$, so $S \neq 0_{\mathcal{L}(V)}$ and $T \neq 0_{\mathcal{L}(V)}$. Meanwhile, evaluating $ST \in \mathcal{L}(V)$ (via the [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]]) on every basis vector $v_1, \dots, v_n$ via step 3, step 4, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields:
$$
\begin{gather}
(ST)v_1 = S(Tv_1) = S(0_V) = 0_V, \qquad (ST)v_2 = S(Tv_2) = Sv_2 = 0_V, \qquad (ST)v_k = S(0_V) = 0_V \quad (3 \le k \le n) \tag{5}
\end{gather}
$$
Because $ST$ and $0_{\mathcal{L}(V)}$ agree on the basis $v_1, \dots, v_n$ by step 5, the uniqueness clause of the [[Proof of the Linear Map Lemma|Linear Map Lemma]] forces $ST = 0_{\mathcal{L}(V)}$. Applying the multiplicativity of $\varphi$ and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields:
$$
\begin{gather}
\varphi(S)\varphi(T) = \varphi(ST) = \varphi(0_{\mathcal{L}(V)}) = 0_{\mathbb{F}} \tag{6}
\end{gather}
$$
Because $\mathbb{F}$ is a field, step 6 forces either $\varphi(S) = 0_{\mathbb{F}}$ or $\varphi(T) = 0_{\mathbb{F}}$. Thus either $S \in \operatorname{null} \varphi \setminus \{0_{\mathcal{L}(V)}\}$ or $T \in \operatorname{null} \varphi \setminus \{0_{\mathcal{L}(V)}\}$, directly contradicting $\operatorname{null} \varphi = \{0_{\mathcal{L}(V)}\}$.

---
### Conclusion
Because the first alternative in step 2 is impossible, necessarily $\operatorname{null} \varphi = \mathcal{L}(V)$. Hence $\varphi(T) = 0_{\mathbb{F}} = 0_{\mathcal{L}(\mathcal{L}(V), \mathbb{F})}(T)$ for every $T \in \mathcal{L}(V)$. By [[Chapter 4 - Functions and Cardinality|function equality]], $\varphi = 0_{\mathcal{L}(\mathcal{L}(V), \mathbb{F})}$.
$$\textbf{Q.E.D.}$$