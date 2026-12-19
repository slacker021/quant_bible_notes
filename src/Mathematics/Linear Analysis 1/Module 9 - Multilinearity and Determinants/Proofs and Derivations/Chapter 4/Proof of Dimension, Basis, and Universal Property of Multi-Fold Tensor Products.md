---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $m > 1$ be an integer, and let $V_1, \dots, V_m$ be finite-dimensional nonzero vector spaces over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n_k := \dim V_k \ge 1$ for each $k \in \{1, \dots, m\}$. For each $k \in \{1, \dots, m\}$, let $(e^{(k)}_1, \dots, e^{(k)}_{n_k})$ be a [[Chapter 2 - Bases|basis]] of $V_k$. Let $\mathcal{B}(V_1, \dots, V_m)$ denote the vector space of $m$-linear functionals on $V_1 \times \cdots \times V_m$, and let $V_1 \otimes \cdots \otimes V_m := \mathcal{B}(V_1', \dots, V_m')$ denote the $m$-fold [[Chapter 4 - Tensor Products|tensor product]], where $(v_1 \otimes \cdots \otimes v_m)(\varphi_1, \dots, \varphi_m) := \varphi_1(v_1) \cdots \varphi_m(v_m)$ for all $v_k \in V_k$ and $\varphi_k \in V_k'$.

Taking $m = 3$ and $V_1 = V_2 = V_3 = \mathbb{F}^2$ with standard basis $(e_1, e_2)$ supplies an explicit **Non-Vacuity Witness**: $\dim \mathcal{B}(\mathbb{F}^2, \mathbb{F}^2, \mathbb{F}^2) = 2 \cdot 2 \cdot 2 = 8 = \dim(\mathbb{F}^2 \otimes \mathbb{F}^2 \otimes \mathbb{F}^2)$, $\{e_{j_1} \otimes e_{j_2} \otimes e_{j_3}\}_{j_1, j_2, j_3 \in \{1, 2\}}$ is an $8$-element basis of $\mathbb{F}^2 \otimes \mathbb{F}^2 \otimes \mathbb{F}^2$, and the $3$-linear map $\Gamma : (\mathbb{F}^2)^3 \to \mathbb{F}$ defined by $\Gamma(v_1, v_2, v_3) := (v_1)_1 (v_2)_2 (v_3)_1$ induces the unique linear functional $\widehat{\Gamma} \in (\mathbb{F}^2 \otimes \mathbb{F}^2 \otimes \mathbb{F}^2)'$ sending $e_1 \otimes e_2 \otimes e_1 \mapsto 1$ and the remaining seven basis tensors to $0$.

---
### Dimension of $\mathcal{B}(V_1, \dots, V_m)$ (Axler 9.87)
Let $\mathbb{F}^{n_1 \times \dots \times n_m}$ denote the vector space of $m$-indexed arrays $C = (C_{j_1, \dots, j_m})$ with entries in $\mathbb{F}$ for $1 \le j_k \le n_k$ ($1 \le k \le m$), under entrywise addition and scalar multiplication. For each $m$-tuple $(r_1, \dots, r_m)$ with $1 \le r_k \le n_k$, let $E^{(r_1, \dots, r_m)} \in \mathbb{F}^{n_1 \times \dots \times n_m}$ be the array with $(r_1, \dots, r_m)$-entry equal to $1$ and all other entries equal to $0$. Every $C \in \mathbb{F}^{n_1 \times \dots \times n_m}$ has the unique expansion
$$
C = \sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} C_{j_1, \dots, j_m} E^{(j_1, \dots, j_m)},
$$
so $\{E^{(j_1, \dots, j_m)}\}_{j_1=1,\dots,n_1;\,\dots;\, j_m=1,\dots,n_m}$ is a basis of $\mathbb{F}^{n_1 \times \dots \times n_m}$ of length $n_1 \cdots n_m$. Hence $\dim \mathbb{F}^{n_1 \times \dots \times n_m} = n_1 \cdots n_m$.

Define $\mathcal{M} : \mathcal{B}(V_1, \dots, V_m) \to \mathbb{F}^{n_1 \times \dots \times n_m}$ by
$$
\mathcal{M}(\beta)_{j_1, \dots, j_m} := \beta\bigl(e^{(1)}_{j_1}, \dots, e^{(m)}_{j_m}\bigr) \qquad (1 \le j_k \le n_k,\; 1 \le k \le m). \tag{1}
$$
Because vector space operations on $\mathcal{B}(V_1, \dots, V_m)$ are pointwise, $\mathcal{M}(\alpha + \lambda \beta)_{j_1, \dots, j_m} = \alpha(e^{(1)}_{j_1}, \dots, e^{(m)}_{j_m}) + \lambda \beta(e^{(1)}_{j_1}, \dots, e^{(m)}_{j_m}) = \bigl(\mathcal{M}(\alpha) + \lambda \mathcal{M}(\beta)\bigr)_{j_1, \dots, j_m}$ for all $\alpha, \beta \in \mathcal{B}(V_1, \dots, V_m)$ and $\lambda \in \mathbb{F}$, so $\mathcal{M}$ is linear.

Conversely, for each $C \in \mathbb{F}^{n_1 \times \dots \times n_m}$, define $\beta_C : V_1 \times \cdots \times V_m \to \mathbb{F}$ on coordinate expansions $v_k = \sum_{j_k=1}^{n_k} a^{(k)}_{j_k} e^{(k)}_{j_k} \in V_k$ ($1 \le k \le m$) by
$$
\beta_C\!\left(\sum_{j_1=1}^{n_1} a^{(1)}_{j_1} e^{(1)}_{j_1}, \dots, \sum_{j_m=1}^{n_m} a^{(m)}_{j_m} e^{(m)}_{j_m}\right) := \sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} C_{j_1, \dots, j_m} a^{(1)}_{j_1} \cdots a^{(m)}_{j_m}. \tag{2}
$$
Because coordinate expansions in the [[Chapter 2 - Bases|bases]] $(e^{(k)}_1, \dots, e^{(k)}_{n_k})$ are unique, $\beta_C$ is well-defined. Fixing all slots except the $r$-th slot ($1 \le r \le m$), the expression in step 2 is a linear combination of the coordinates $a^{(r)}_1, \dots, a^{(r)}_{n_r}$, which depends linearly on the $r$-th vector argument; hence $\beta_C \in \mathcal{B}(V_1, \dots, V_m)$. Moreover, $\beta_{C + \lambda D} = \beta_C + \lambda \beta_D$ for all $C, D \in \mathbb{F}^{n_1 \times \dots \times n_m}$ and $\lambda \in \mathbb{F}$, so the map $\Psi : \mathbb{F}^{n_1 \times \dots \times n_m} \to \mathcal{B}(V_1, \dots, V_m)$ given by $\Psi(C) := \beta_C$ is linear.

Verify that $\mathcal{M}$ and $\Psi$ are mutual inverses:
- For $C \in \mathbb{F}^{n_1 \times \dots \times n_m}$ and any tuple $(r_1, \dots, r_m)$ with $1 \le r_k \le n_k$, writing $e^{(k)}_{r_k} = \sum_{j_k=1}^{n_k} \delta_{j_k, r_k} e^{(k)}_{j_k}$ in step 2 yields
  $$
  \mathcal{M}(\beta_C)_{r_1, \dots, r_m} = \beta_C\bigl(e^{(1)}_{r_1}, \dots, e^{(m)}_{r_m}\bigr) = \sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} C_{j_1, \dots, j_m} \delta_{j_1, r_1} \cdots \delta_{j_m, r_m} = C_{r_1, \dots, r_m},
  $$
  so $\mathcal{M}(\Psi(C)) = C$.
- For $\beta \in \mathcal{B}(V_1, \dots, V_m)$ and $v_k = \sum_{j_k=1}^{n_k} a^{(k)}_{j_k} e^{(k)}_{j_k} \in V_k$ ($1 \le k \le m$), applying linearity of $\beta$ in each of its $m$ slots in succession gives
  $$
  \beta(v_1, \dots, v_m) = \sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} a^{(1)}_{j_1} \cdots a^{(m)}_{j_m} \beta\bigl(e^{(1)}_{j_1}, \dots, e^{(m)}_{j_m}\bigr) = \beta_{\mathcal{M}(\beta)}(v_1, \dots, v_m),
  $$
  so $\Psi(\mathcal{M}(\beta)) = \beta$.

Therefore $\mathcal{M}$ and $\Psi$ are [[Chapter 4 - Invertibility and Isomorphisms|isomorphisms]] between $\mathcal{B}(V_1, \dots, V_m)$ and $\mathbb{F}^{n_1 \times \dots \times n_m}$, whence
$$
\dim \mathcal{B}(V_1, \dots, V_m) = \dim \mathbb{F}^{n_1 \times \dots \times n_m} = n_1 \cdots n_m = (\dim V_1) \cdots (\dim V_m). \tag{3}
$$

---
### Dimension of $V_1 \otimes \cdots \otimes V_m$ (Axler 9.89)
By definition, $V_1 \otimes \cdots \otimes V_m = \mathcal{B}(V_1', \dots, V_m')$. Because each $V_k$ is finite-dimensional, the [[Chapter 6 - Duality|dual space]] satisfies $\dim V_k' = \dim V_k = n_k \ge 1$ for every $k \in \{1, \dots, m\}$. Applying step 3 to the dual spaces $V_1', \dots, V_m'$ yields
$$
\dim(V_1 \otimes \cdots \otimes V_m) = \dim \mathcal{B}(V_1', \dots, V_m') = (\dim V_1') \cdots (\dim V_m') = (\dim V_1) \cdots (\dim V_m). \tag{4}
$$

---
### Basis of $V_1 \otimes \cdots \otimes V_m$ (Axler 9.90)
For each $k \in \{1, \dots, m\}$, let $(\varphi^{(k)}_1, \dots, \varphi^{(k)}_{n_k})$ be the [[Chapter 6 - Duality|dual basis]] of $V_k'$ corresponding to $(e^{(k)}_1, \dots, e^{(k)}_{n_k})$, so that $\varphi^{(k)}_r\bigl(e^{(k)}_j\bigr) = \delta_{r,j}$ for all $r, j \in \{1, \dots, n_k\}$. Suppose scalars $a_{j_1, \dots, j_m} \in \mathbb{F}$ satisfy
$$
\sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} a_{j_1, \dots, j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr) = 0. \tag{5}
$$
Fix any tuple $(r_1, \dots, r_m)$ with $1 \le r_k \le n_k$. By definition of the tensor product,
$$
\bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr)\bigl(\varphi^{(1)}_{r_1}, \dots, \varphi^{(m)}_{r_m}\bigr) = \varphi^{(1)}_{r_1}\bigl(e^{(1)}_{j_1}\bigr) \cdots \varphi^{(m)}_{r_m}\bigl(e^{(m)}_{j_m}\bigr) = \delta_{r_1, j_1} \cdots \delta_{r_m, j_m},
$$
which equals $1$ if $(j_1, \dots, j_m) = (r_1, \dots, r_m)$ and $0$ otherwise. Evaluating both sides of step 5 at $\bigl(\varphi^{(1)}_{r_1}, \dots, \varphi^{(m)}_{r_m}\bigr)$ yields $a_{r_1, \dots, r_m} = 0$. Since $(r_1, \dots, r_m)$ was arbitrary, all coefficients vanish, so the list
$$
\bigl\{e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr\}_{j_1=1,\dots,n_1;\,\dots;\, j_m=1,\dots,n_m} \tag{6}
$$
is linearly independent in $V_1 \otimes \cdots \otimes V_m$. Because this linearly independent list has length $n_1 \cdots n_m = \dim(V_1 \otimes \cdots \otimes V_m)$ by step 4, it is a [[Chapter 3 - Dimension|basis]] of $V_1 \otimes \cdots \otimes V_m$.

---
### Universal Property for $m$-Linear Maps (Axler 9.92)
First verify that the tensor product map $\tau : V_1 \times \cdots \times V_m \to V_1 \otimes \cdots \otimes V_m$ defined by $\tau(v_1, \dots, v_m) := v_1 \otimes \cdots \otimes v_m$ is $m$-linear. Fix $r \in \{1, \dots, m\}$ and fix $v_k \in V_k$ for all $k \neq r$. For any $u_r, w_r \in V_r$, $\lambda \in \mathbb{F}$, and $(\varphi_1, \dots, \varphi_m) \in V_1' \times \cdots \times V_m'$, linearity of $\varphi_r$ gives
$$
\begin{aligned}
\bigl(v_1 \otimes \cdots \otimes (u_r + \lambda w_r) \otimes \cdots \otimes v_m\bigr)(\varphi_1, \dots, \varphi_m)
&= \varphi_1(v_1) \cdots \varphi_r(u_r + \lambda w_r) \cdots \varphi_m(v_m) \\
&= \varphi_1(v_1) \cdots \varphi_r(u_r) \cdots \varphi_m(v_m) + \lambda \varphi_1(v_1) \cdots \varphi_r(w_r) \cdots \varphi_m(v_m) \\
&= \bigl(v_1 \otimes \cdots \otimes u_r \otimes \cdots \otimes v_m + \lambda (v_1 \otimes \cdots \otimes w_r \otimes \cdots \otimes v_m)\bigr)(\varphi_1, \dots, \varphi_m),
\end{aligned}
$$
so $\tau$ is linear in the $r$-th slot. Thus $\tau$ is $m$-linear.

Let $U$ be a vector space over $\mathbb{F}$.

**Part (a):** Suppose $\Gamma : V_1 \times \cdots \times V_m \to U$ is an $m$-linear map. By the [[Chapter 3 - Linear Maps|linear map lemma]] and the basis in step 6, there exists a unique linear map $\widehat{\Gamma} : V_1 \otimes \cdots \otimes V_m \to U$ such that
$$
\widehat{\Gamma}\bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr) = \Gamma\bigl(e^{(1)}_{j_1}, \dots, e^{(m)}_{j_m}\bigr) \tag{7}
$$
for all $1 \le j_k \le n_k$ ($1 \le k \le m$). Now let $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ be arbitrary, and expand $v_k = \sum_{j_k=1}^{n_k} a^{(k)}_{j_k} e^{(k)}_{j_k}$ for each $k \in \{1, \dots, m\}$. By the $m$-linearity of $\tau$, the linearity of $\widehat{\Gamma}$, step 7, and the $m$-linearity of $\Gamma$,
$$
\begin{aligned}
\widehat{\Gamma}(v_1 \otimes \cdots \otimes v_m)
&= \widehat{\Gamma}\!\left(\sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} a^{(1)}_{j_1} \cdots a^{(m)}_{j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr)\right) \\
&= \sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} a^{(1)}_{j_1} \cdots a^{(m)}_{j_m} \widehat{\Gamma}\bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr) \\
&= \sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} a^{(1)}_{j_1} \cdots a^{(m)}_{j_m} \Gamma\bigl(e^{(1)}_{j_1}, \dots, e^{(m)}_{j_m}\bigr) \\
&= \Gamma(v_1, \dots, v_m).
\end{aligned}
$$
Uniqueness of $\widehat{\Gamma}$ follows from step 6: any linear map $L : V_1 \otimes \cdots \otimes V_m \to U$ satisfying $L(v_1 \otimes \cdots \otimes v_m) = \Gamma(v_1, \dots, v_m)$ for all $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ must agree with $\widehat{\Gamma}$ on every basis element $e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}$, and hence $L = \widehat{\Gamma}$.

**Part (b):** Conversely, suppose $T : V_1 \otimes \cdots \otimes V_m \to U$ is a linear map. Define $T^\# : V_1 \times \cdots \times V_m \to U$ by
$$
T^\#(v_1, \dots, v_m) := T(v_1 \otimes \cdots \otimes v_m) \qquad \bigl((v_1, \dots, v_m) \in V_1 \times \cdots \times V_m\bigr).
$$
For any fixed $r \in \{1, \dots, m\}$ and fixed $v_k \in V_k$ ($k \neq r$), the $m$-linearity of $\tau$ and linearity of $T$ give, for all $u_r, w_r \in V_r$ and $\lambda \in \mathbb{F}$,
$$
\begin{aligned}
T^\#(v_1, \dots, u_r + \lambda w_r, \dots, v_m)
&= T\bigl(v_1 \otimes \cdots \otimes (u_r + \lambda w_r) \otimes \cdots \otimes v_m\bigr) \\
&= T\bigl(v_1 \otimes \cdots \otimes u_r \otimes \cdots \otimes v_m + \lambda (v_1 \otimes \cdots \otimes w_r \otimes \cdots \otimes v_m)\bigr) \\
&= T^\#(v_1, \dots, u_r, \dots, v_m) + \lambda T^\#(v_1, \dots, w_r, \dots, v_m).
\end{aligned}
$$
Thus $T^\#$ is $m$-linear. Uniqueness of $T^\#$ is immediate because its values at every point $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ are prescribed by $T(v_1 \otimes \cdots \otimes v_m)$.
$$
\textbf{Q.E.D.}
$$
