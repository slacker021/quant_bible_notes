---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be [[Chapter 3 - Dimension|finite-dimensional vector spaces]] over $\mathbb{F}$ with additive identities $0_V$ and $0_W$, respectively. Because [[Proof of Dimension of the Vector Space of Bilinear Functionals|the space of bilinear functionals is a vector space]], $V \otimes W := \mathcal{B}(V', W')$ is a vector space over $\mathbb{F}$ under pointwise operations, with zero element $0_{V \otimes W} := 0_{\mathbb{F}^{V' \times W'}}$. For any $v \in V$ and $w \in W$, the elementary tensor $v \otimes w : V' \times W' \to \mathbb{F}$ is defined by
$$
(v \otimes w)(\varphi, \tau) := \varphi(v)\tau(w) \qquad \text{for all } (\varphi, \tau) \in V' \times W'.
$$
To confirm $v \otimes w \in V \otimes W$: for fixed $\tau \in W'$, $\varphi_1, \varphi_2 \in V'$, and $\lambda \in \mathbb{F}$, $(v \otimes w)(\varphi_1 + \lambda \varphi_2, \tau) = \bigl(\varphi_1(v) + \lambda \varphi_2(v)\bigr)\tau(w) = (v \otimes w)(\varphi_1, \tau) + \lambda (v \otimes w)(\varphi_2, \tau)$; for fixed $\varphi \in V'$, $\tau_1, \tau_2 \in W'$, and $\lambda \in \mathbb{F}$, $(v \otimes w)(\varphi, \tau_1 + \lambda \tau_2) = \varphi(v)\bigl(\tau_1(w) + \lambda \tau_2(w)\bigr) = (v \otimes w)(\varphi, \tau_1) + \lambda (v \otimes w)(\varphi, \tau_2)$.

Taking $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$ and $W = \mathbb{F}^2$ with standard basis $(f_1, f_2)$ supplies an explicit **Non-Vacuity Witness**: for the [[Chapter 6 - Duality|dual basis functionals]] $\varphi_1 \in (\mathbb{F}^2)'$ and $\tau_1 \in (\mathbb{F}^2)'$ satisfying $\varphi_1(e_1) = 1$ and $\tau_1(f_1) = 1$, $(e_1 \otimes f_1)(\varphi_1, \tau_1) = 1 \neq 0$, so $e_1 \otimes f_1 \neq 0_{V \otimes W}$, whereas $e_1 \otimes 0_W = 0_{V \otimes W}$.

---
### Bilinearity of Elementary Tensors
Let $v, v_1, v_2 \in V$, $w, w_1, w_2 \in W$, and $\lambda \in \mathbb{F}$, and let $(\varphi, \tau) \in V' \times W'$ be arbitrary.

1. By [[Chapter 1 - Vector Space of Linear Maps|linearity]] of $\varphi \in V'$ and distributivity in $\mathbb{F}$,
   $$
   \begin{aligned}
   \bigl((v_1 + v_2) \otimes w\bigr)(\varphi, \tau)
   &= \varphi(v_1 + v_2)\tau(w) \\
   &= \bigl(\varphi(v_1) + \varphi(v_2)\bigr)\tau(w) \\
   &= \varphi(v_1)\tau(w) + \varphi(v_2)\tau(w) \\
   &= (v_1 \otimes w)(\varphi, \tau) + (v_2 \otimes w)(\varphi, \tau) \\
   &= (v_1 \otimes w + v_2 \otimes w)(\varphi, \tau).
   \end{aligned}
   $$
   Because $(\varphi, \tau) \in V' \times W'$ is arbitrary, $(v_1 + v_2) \otimes w = v_1 \otimes w + v_2 \otimes w$.

2. By linearity of $\tau \in W'$ and distributivity in $\mathbb{F}$,
   $$
   \begin{aligned}
   \bigl(v \otimes (w_1 + w_2)\bigr)(\varphi, \tau)
   &= \varphi(v)\tau(w_1 + w_2) \\
   &= \varphi(v)\bigl(\tau(w_1) + \tau(w_2)\bigr) \\
   &= \varphi(v)\tau(w_1) + \varphi(v)\tau(w_2) \\
   &= (v \otimes w_1)(\varphi, \tau) + (v \otimes w_2)(\varphi, \tau) \\
   &= (v \otimes w_1 + v \otimes w_2)(\varphi, \tau).
   \end{aligned}
   $$
   Because $(\varphi, \tau) \in V' \times W'$ is arbitrary, $v \otimes (w_1 + w_2) = v \otimes w_1 + v \otimes w_2$.

3. By linearity of $\varphi \in V'$ and $\tau \in W'$ and associativity of multiplication in $\mathbb{F}$,
   $$
   \bigl(\lambda(v \otimes w)\bigr)(\varphi, \tau) = \lambda\bigl(\varphi(v)\tau(w)\bigr) = \bigl(\lambda \varphi(v)\bigr)\tau(w) = \varphi(\lambda v)\tau(w) = \bigl((\lambda v) \otimes w\bigr)(\varphi, \tau),
   $$
   and likewise
   $$
   \bigl(\lambda(v \otimes w)\bigr)(\varphi, \tau) = \lambda\bigl(\varphi(v)\tau(w)\bigr) = \varphi(v)\bigl(\lambda \tau(w)\bigr) = \varphi(v)\tau(\lambda w) = \bigl(v \otimes (\lambda w)\bigr)(\varphi, \tau).
   $$
   Because $(\varphi, \tau) \in V' \times W'$ is arbitrary, $\lambda(v \otimes w) = (\lambda v) \otimes w = v \otimes (\lambda w)$.

---
### Zero-Vanishing Criterion for Elementary Tensors
Let $v \in V$ and $w \in W$. Prove that $v \otimes w = 0_{V \otimes W}$ if and only if $v = 0_V$ or $w = 0_W$.

- **Sufficiency ($\Leftarrow$).** Suppose $v = 0_V$. Because every $\varphi \in V'$ satisfies $\varphi(0_V) = 0$ by [[Chapter 1 - Vector Space of Linear Maps|linearity]], for all $(\varphi, \tau) \in V' \times W'$,
  $$
  (0_V \otimes w)(\varphi, \tau) = \varphi(0_V)\tau(w) = 0 \cdot \tau(w) = 0,
  $$
  so $0_V \otimes w = 0_{V \otimes W}$. Similarly, if $w = 0_W$, then for all $(\varphi, \tau) \in V' \times W'$,
  $$
  (v \otimes 0_W)(\varphi, \tau) = \varphi(v)\tau(0_W) = \varphi(v) \cdot 0 = 0,
  $$
  so $v \otimes 0_W = 0_{V \otimes W}$.

- **Necessity ($\Rightarrow$).** Prove the contrapositive: suppose $v \neq 0_V$ and $w \neq 0_W$. Because $(v)$ is a list of length $1$ with nonzero entry, $(v)$ is [[Chapter 1 - Span and Linear Independence|linearly independent]] in $V$. [[Chapter 2 - Bases|Extending]] $(v)$ to a basis of the finite-dimensional space $V$ and applying the [[Chapter 1 - Vector Space of Linear Maps|Linear Map Lemma]] yields a linear functional $\varphi \in V'$ such that $\varphi(v) = 1$. Likewise, $(w)$ is linearly independent in $W$, so extending $(w)$ to a basis of $W$ and applying the Linear Map Lemma yields $\tau \in W'$ such that $\tau(w) = 1$. Therefore
  $$
  (v \otimes w)(\varphi, \tau) = \varphi(v)\tau(w) = 1 \cdot 1 = 1 \neq 0,
  $$
  which shows $v \otimes w \neq 0_{V \otimes W}$.

---
### Linear-Independence Annihilation Criterion
Let $m \ge 1$ be a positive integer, let $(v_1, \dots, v_m)$ be a linearly independent list in $V$, and let $w_1, \dots, w_m \in W$ satisfy
$$
\sum_{k=1}^m v_k \otimes w_k = 0_{V \otimes W}. \tag{1}
$$
Fix an arbitrary index $j \in \{1, \dots, m\}$. Because $(v_1, \dots, v_m)$ is linearly independent in the finite-dimensional vector space $V$, it can be [[Chapter 2 - Bases|extended to a basis]] of $V$. By the [[Chapter 1 - Vector Space of Linear Maps|Linear Map Lemma]], there exists a linear functional $\varphi_j \in V'$ such that
$$
\varphi_j(v_k) = \delta_{j, k} := \begin{cases} 1 & \text{if } k = j, \\ 0 & \text{if } k \neq j \end{cases}
$$
for all $k \in \{1, \dots, m\}$. Now let $\tau \in W'$ be arbitrary. Evaluating both sides of step 1 at $(\varphi_j, \tau) \in V' \times W'$ yields
$$
0 = \left(\sum_{k=1}^m v_k \otimes w_k\right)(\varphi_j, \tau) = \sum_{k=1}^m \varphi_j(v_k)\tau(w_k) = \tau(w_j).
$$
Thus $\tau(w_j) = 0$ for every $\tau \in W'$. If $w_j \neq 0_W$, then by the necessity argument above there would exist $\tau \in W'$ with $\tau(w_j) = 1$, a contradiction. Hence $w_j = 0_W$. Because $j \in \{1, \dots, m\}$ was arbitrary, $w_1 = \cdots = w_m = 0_W$.
$$
\textbf{Q.E.D.}
$$
