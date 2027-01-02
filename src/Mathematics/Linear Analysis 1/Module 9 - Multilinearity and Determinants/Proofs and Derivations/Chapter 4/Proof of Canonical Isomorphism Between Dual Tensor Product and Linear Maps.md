---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be finite-dimensional nonzero vector spaces over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimensions]] $m := \dim V \ge 1$ and $n := \dim W \ge 1$. Let $V' := \mathcal{L}(V, \mathbb{F})$ denote the [[Chapter 6 - Duality|dual space]] of $V$, and let $V' \otimes W$ denote the [[Chapter 4 - Tensor Products|tensor product]] of $V'$ and $W$.

Taking $V = W = \mathbb{F}^2$ with standard basis $(e_1, e_2)$ and dual basis $(\varphi_1, \varphi_2)$ supplies an explicit **Non-Vacuity Witness**: for $\varphi = \varphi_1 + 2\varphi_2 \in (\mathbb{F}^2)'$ and $w = (3, -1) \in \mathbb{F}^2$, the map $\Phi(\varphi \otimes w) \in \mathcal{L}(\mathbb{F}^2)$ sends $(x_1, x_2) \mapsto (x_1 + 2x_2)(3, -1)$, which has one-dimensional range $\operatorname{span}((3, -1))$, and $\dim((\mathbb{F}^2)' \otimes \mathbb{F}^2) = 4 = \dim \mathcal{L}(\mathbb{F}^2)$.

---
### Construction of the Canonical Map $\Phi$
Define $\Gamma : V' \times W \to \mathcal{L}(V, W)$ by
$$
\Gamma(\varphi, w)(v) := \varphi(v) w \qquad (\varphi \in V',\; w \in W,\; v \in V). \tag{1}
$$
First, verify that $\Gamma(\varphi, w) \in \mathcal{L}(V, W)$ for every $(\varphi, w) \in V' \times W$. For any $u, v \in V$ and $\lambda \in \mathbb{F}$, linearity of $\varphi$ yields
$$
\Gamma(\varphi, w)(u + \lambda v) = \varphi(u + \lambda v) w = \bigl(\varphi(u) + \lambda \varphi(v)\bigr) w = \varphi(u) w + \lambda \varphi(v) w = \Gamma(\varphi, w)(u) + \lambda \Gamma(\varphi, w)(v),
$$
so $\Gamma(\varphi, w)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] from $V$ to $W$.

Next, verify that $\Gamma$ is bilinear:
- For $\varphi_1, \varphi_2 \in V'$, $\lambda \in \mathbb{F}$, $w \in W$, and $v \in V$,
  $$
  \Gamma(\varphi_1 + \lambda \varphi_2, w)(v) = (\varphi_1 + \lambda \varphi_2)(v) w = \varphi_1(v) w + \lambda \varphi_2(v) w = \bigl(\Gamma(\varphi_1, w) + \lambda \Gamma(\varphi_2, w)\bigr)(v),
  $$
  so $\varphi \mapsto \Gamma(\varphi, w)$ is linear.
- For $\varphi \in V'$, $w_1, w_2 \in W$, $\lambda \in \mathbb{F}$, and $v \in V$,
  $$
  \Gamma(\varphi, w_1 + \lambda w_2)(v) = \varphi(v)(w_1 + \lambda w_2) = \varphi(v) w_1 + \lambda \varphi(v) w_2 = \bigl(\Gamma(\varphi, w_1) + \lambda \Gamma(\varphi, w_2)\bigr)(v),
  $$
  so $w \mapsto \Gamma(\varphi, w)$ is linear.

Because $V'$ is finite-dimensional and nonzero ($\dim V' = \dim V = m \ge 1$ by [[Chapter 6 - Duality|duality]]), $W$ is finite-dimensional and nonzero, and $\mathcal{L}(V, W)$ is a vector space over $\mathbb{F}$, the [[Chapter 4 - Tensor Products|universal property of the tensor product]] yields a unique linear map $\Phi := \widehat{\Gamma} : V' \otimes W \to \mathcal{L}(V, W)$ such that
$$
\Phi(\varphi \otimes w) = \Gamma(\varphi, w) \qquad (\varphi \in V',\; w \in W), \tag{2}
$$
meaning that $\Phi(\varphi \otimes w)(v) = \varphi(v) w$ for all $v \in V$. Because step 1 makes no reference to any bases of $V$ or $W$ and step 2 uniquely characterizes $\Phi$ independently of any basis choice, the linear map $\Phi$ is canonical.

---
### Rank Bound on Simple Tensors
Fix $\varphi \in V'$ and $w \in W$. By step 1 and step 2, every vector in $\operatorname{range} \Phi(\varphi \otimes w)$ has the form $\varphi(v) w$ for some $v \in V$, so $\operatorname{range} \Phi(\varphi \otimes w) \subseteq \operatorname{span}(w)$.
- If $\varphi = 0$ or $w = 0$, then $\Phi(\varphi \otimes w)(v) = \varphi(v) w = 0$ for all $v \in V$, so $\operatorname{range} \Phi(\varphi \otimes w) = \{0\}$ and $\dim \operatorname{range} \Phi(\varphi \otimes w) = 0$.
- If $\varphi \neq 0$ and $w \neq 0$, then there exists $v_0 \in V$ such that $\varphi(v_0) \neq 0$. Setting $v := \varphi(v_0)^{-1} v_0 \in V$ gives $\Phi(\varphi \otimes w)(v) = \varphi(v_0)^{-1} \varphi(v_0) w = w \in \operatorname{range} \Phi(\varphi \otimes w)$, whence $\operatorname{range} \Phi(\varphi \otimes w) = \operatorname{span}(w)$ and $\dim \operatorname{range} \Phi(\varphi \otimes w) = 1$.

In all cases, $\dim \operatorname{range} \Phi(\varphi \otimes w) \le 1$, so $\Phi(\varphi \otimes w)$ is a linear map in $\mathcal{L}(V, W)$ of rank at most $1$.

---
### Proof that $\Phi$ is an Isomorphism
Let $(e_1, \dots, e_m)$ be a [[Chapter 2 - Bases|basis]] of $V$, let $(\varphi_1, \dots, \varphi_m)$ be the corresponding [[Chapter 6 - Duality|dual basis]] of $V'$ satisfying $\varphi_j(e_r) = \delta_{j,r}$ (where $\delta_{j,r} := 1$ if $j = r$ and $0$ otherwise), and let $(f_1, \dots, f_n)$ be a basis of $W$. By the [[Chapter 4 - Tensor Products|basis theorem for tensor products]], $\{\varphi_j \otimes f_k\}_{j=1,\dots,m;\, k=1,\dots,n}$ is a basis of $V' \otimes W$.

Suppose $z \in \operatorname{null} \Phi$. There exist unique scalars $a_{j,k} \in \mathbb{F}$ ($1 \le j \le m$, $1 \le k \le n$) such that
$$
z = \sum_{k=1}^n \sum_{j=1}^m a_{j,k} (\varphi_j \otimes f_k).
$$
For each $r \in \{1, \dots, m\}$, linearity of $\Phi$ and step 2 give
$$
0 = \Phi(z)(e_r) = \sum_{k=1}^n \sum_{j=1}^m a_{j,k} \Phi(\varphi_j \otimes f_k)(e_r) = \sum_{k=1}^n \sum_{j=1}^m a_{j,k} \varphi_j(e_r) f_k = \sum_{k=1}^n a_{r,k} f_k.
$$
Because $(f_1, \dots, f_n)$ is linearly independent, $a_{r,k} = 0$ for all $k \in \{1, \dots, n\}$. Since $r \in \{1, \dots, m\}$ was arbitrary, $a_{j,k} = 0$ for all $j$ and $k$, so $z = 0$. Therefore $\operatorname{null} \Phi = \{0\}$, which implies that $\Phi$ is [[Chapter 2 - Null Spaces and Ranges|injective]].

Finally, because $\dim V' = \dim V = m$ by [[Chapter 6 - Duality|duality]], the [[Chapter 4 - Tensor Products|dimension formula for tensor products]] and the [[Proof of Dimension of the Space of Linear Maps|dimension formula]] for $\mathcal{L}(V, W)$ give
$$
\dim(V' \otimes W) = (\dim V')(\dim W) = mn = (\dim V)(\dim W) = \dim \mathcal{L}(V, W).
$$
An injective linear map between finite-dimensional vector spaces of equal dimension is [[Chapter 4 - Invertibility and Isomorphisms|bijective]]. Hence $\Phi$ is a canonical linear isomorphism from $V' \otimes W$ onto $\mathcal{L}(V, W)$, and by the uniqueness of $\Phi$ as a linear map satisfying step 2, it is the unique linear isomorphism with this property.
$$
\textbf{Q.E.D.}
$$
