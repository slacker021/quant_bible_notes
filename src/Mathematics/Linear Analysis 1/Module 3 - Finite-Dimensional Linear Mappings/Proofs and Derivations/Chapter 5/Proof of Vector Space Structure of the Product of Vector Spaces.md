---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \in \mathbb{N}$ be a positive integer, and let $V_1, \dots, V_m$ be vector spaces over $\mathbb{F}$ with respective [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_{V_1} \in V_1, \dots, 0_{V_m} \in V_m$. Let $V_1 \times \cdots \times V_m$ denote the [[Chapter 3 - Cartesian Products and Relations|Cartesian product]] equipped with the [[Chapter 5 - Products and Quotients of Vector Spaces|componentwise addition and scalar multiplication]]. Taking $m = 2$, $V_1 = \mathbb{F}$, and $V_2 = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ with vectors $u = (1_{\mathbb{F}}, (1_{\mathbb{F}}, 0_{\mathbb{F}}))$ and $v = (0_{\mathbb{F}}, (0_{\mathbb{F}}, 1_{\mathbb{F}}))$ in $V_1 \times V_2$—where $u + v = (1_{\mathbb{F}}, (1_{\mathbb{F}}, 1_{\mathbb{F}}))$ and $(1_{\mathbb{F}} + 1_{\mathbb{F}})u = (1_{\mathbb{F}} + 1_{\mathbb{F}}, (1_{\mathbb{F}} + 1_{\mathbb{F}}, 0_{\mathbb{F}}))$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Closure of Operations and Boundary Cases
Before verifying the [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|six vector space axioms]], note that the operations on $V_1 \times \cdots \times V_m$ take values in $V_1 \times \cdots \times V_m$: for arbitrary $u = (u_1, \dots, u_m)$ and $v = (v_1, \dots, v_m)$ in $V_1 \times \cdots \times V_m$ and any $\lambda \in \mathbb{F}$, each coordinate $u_k + v_k$ and $\lambda v_k$ belongs to $V_k$ because $+ : V_k \times V_k \to V_k$ and $\cdot : \mathbb{F} \times V_k \to V_k$ are [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|closed operations]] on $V_k$. Consequently, because each ordered $m$-tuple uniquely determines its coordinates and the coordinate operations are well-defined functions, addition $+ : (V_1 \times \cdots \times V_m) \times (V_1 \times \cdots \times V_m) \to V_1 \times \cdots \times V_m$ and scalar multiplication $\cdot : \mathbb{F} \times (V_1 \times \cdots \times V_m) \to V_1 \times \cdots \times V_m$ are well-defined mappings.

In the boundary case $m = 1$, elements of the single-factor product are $1$-tuples $(v_1)$ with $v_1 \in V_1$, and componentwise operations reduce to $(u_1) + (v_1) = (u_1 + v_1)$ and $\lambda(v_1) = (\lambda v_1)$. In the boundary case where $V_k = \{0_{V_k}\}$ for some indices $k \in \{1, \dots, m\}$ (or for all $k \in \{1, \dots, m\}$), the $k$-th entry of every element of $V_1 \times \cdots \times V_m$ is $0_{V_k}$; when $V_k = \{0_{V_k}\}$ for all $k$, the product is the singleton $\{(0_{V_1}, \dots, 0_{V_m})\}$, and every axiom holds at that single tuple.

---
### Verification of the Six Vector Space Axioms
Let $u = (u_1, \dots, u_m)$, $v = (v_1, \dots, v_m)$, and $w = (w_1, \dots, w_m)$ be arbitrary elements of $V_1 \times \cdots \times V_m$, and let $a, b \in \mathbb{F}$ be arbitrary scalars. By [[Chapter 3 - Cartesian Products and Relations|equality of ordered tuples]], two ordered $m$-tuples in $V_1 \times \cdots \times V_m$ are equal if and only if they agree in every coordinate $k \in \{1, \dots, m\}$.

1. **Commutativity:** Applying [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|commutativity of addition]] in each vector space $V_k$ ($1 \le k \le m$) yields:
$$
\begin{gather}
u + v = (u_1 + v_1, \dots, u_m + v_m) = (v_1 + u_1, \dots, v_m + u_m) = v + u \tag{1}
\end{gather}
$$
2. **Associativity:** Applying associativity of addition and associativity of scalar multiplication in each vector space $V_k$ ($1 \le k \le m$) yields:
$$
\begin{align}
(u + v) + w &= ((u_1 + v_1) + w_1, \dots, (u_m + v_m) + w_m) \\[2mm]
&= (u_1 + (v_1 + w_1), \dots, u_m + (v_m + w_m)) = u + (v + w) \tag{2} \\[3mm]
(ab)v &= ((ab)v_1, \dots, (ab)v_m) = (a(bv_1), \dots, a(bv_m)) = a(bv) \tag{3}
\end{align}
$$
3. **Additive Identity:** Define $0_{V_1 \times \cdots \times V_m} := (0_{V_1}, \dots, 0_{V_m}) \in V_1 \times \cdots \times V_m$, where $0_{V_k}$ is the unique additive identity of $V_k$ for each $k \in \{1, \dots, m\}$. By the additive identity axiom in each $V_k$:
$$
\begin{gather}
v + (0_{V_1}, \dots, 0_{V_m}) = (v_1 + 0_{V_1}, \dots, v_m + 0_{V_m}) = (v_1, \dots, v_m) = v \tag{4}
\end{gather}
$$
   Step 4 verifies that $(0_{V_1}, \dots, 0_{V_m})$ is an additive identity of $V_1 \times \cdots \times V_m$.
4. **Additive Inverse:** For $v = (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$, let $-v_k \in V_k$ denote the [[Proof of Uniqueness of Additive Identity and Inverses|unique additive inverse]] of $v_k$ in $V_k$ for each $k \in \{1, \dots, m\}$, and set $w' := (-v_1, \dots, -v_m) \in V_1 \times \cdots \times V_m$. Applying the defining property $v_k + (-v_k) = 0_{V_k}$ in each coordinate gives:
$$
\begin{gather}
v + w' = (v_1 + (-v_1), \dots, v_m + (-v_m)) = (0_{V_1}, \dots, 0_{V_m}) = 0_{V_1 \times \cdots \times V_m} \tag{5}
\end{gather}
$$
   Step 5 verifies that $w' = (-v_1, \dots, -v_m)$ is an additive inverse of $v$ in $V_1 \times \cdots \times V_m$.
5. **Multiplicative Identity:** Applying the multiplicative identity axiom $1_{\mathbb{F}} v_k = v_k$ in each $V_k$ ($1 \le k \le m$) yields:
$$
\begin{gather}
1_{\mathbb{F}} v = (1_{\mathbb{F}} v_1, \dots, 1_{\mathbb{F}} v_m) = (v_1, \dots, v_m) = v \tag{6}
\end{gather}
$$
6. **Distributive Properties:** Applying vector distributivity and scalar distributivity in each $V_k$ ($1 \le k \le m$) yields:
$$
\begin{align}
a(u + v) &= (a(u_1 + v_1), \dots, a(u_m + v_m)) \\[2mm]
&= (au_1 + av_1, \dots, au_m + av_m) = au + av \tag{7} \\[3mm]
(a + b)v &= ((a + b)v_1, \dots, (a + b)v_m) \\[2mm]
&= (av_1 + bv_1, \dots, av_m + bv_m) = av + bv \tag{8}
\end{align}
$$

Steps 1 through 8 verify all [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|six vector space axioms]]. Therefore $V_1 \times \cdots \times V_m$ is a vector space over $\mathbb{F}$, with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $(0_{V_1}, \dots, 0_{V_m})$ and unique additive inverse $-v = (-v_1, \dots, -v_m)$ for every $v = (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$.
$$\textbf{Q.E.D.}$$
