---
dg-publish: true
---
Let $n \ge 1$ be a positive integer, and let $\delta : \mathbb{C}^{n,n} \to \mathbb{C}$ be a function on [[Chapter 3 - Matrices|complex matrices]] satisfying:
1. $\delta(AB) = \delta(A)\delta(B)$ for all $A, B \in \mathbb{C}^{n,n}$;
2. $\delta(D) = \prod_{k=1}^n D_{k,k}$ for every diagonal matrix $D \in \mathbb{C}^{n,n}$.

Taking $n = 2$ and $\delta := \det : \mathbb{C}^{2,2} \to \mathbb{C}$ supplies an explicit **Non-Vacuity Witness**: by [[Chapter 3 - Determinants|the multiplicativity and diagonal-product properties of the determinant]], $\det(AB) = (\det A)(\det B)$ for all $A, B \in \mathbb{C}^{2,2}$ and $\det D = D_{1,1} D_{2,2}$ for every diagonal matrix $D \in \mathbb{C}^{2,2}$.

If $n = 1$, every $A \in \mathbb{C}^{1,1}$ is a diagonal matrix, so property (2) immediately gives $\delta(A) = A_{1,1} = \det A$. Assume henceforth that $n \ge 2$.

---
### Similarity Invariance and Non-Invertible Matrices
Since $I_n \in \mathbb{C}^{n,n}$ is diagonal with all diagonal entries equal to $1$, property (2) gives $\delta(I_n) = 1$. For any invertible matrix $P \in \mathbb{C}^{n,n}$, property (1) implies
$$
1 = \delta(I_n) = \delta(P P^{-1}) = \delta(P)\delta(P^{-1}),
$$
so $\delta(P) \neq 0$ and $\delta(P^{-1}) = \delta(P)^{-1}$. Consequently, for every $A \in \mathbb{C}^{n,n}$ and every invertible $P \in \mathbb{C}^{n,n}$,
$$
\delta(P^{-1} A P) = \delta(P^{-1})\delta(A)\delta(P) = \delta(P)^{-1}\delta(P)\delta(A) = \delta(A). \tag{1}
$$

Suppose first that $A \in \mathbb{C}^{n,n}$ is not invertible. If $A = 0$, then $A$ is diagonal and property (2) gives $\delta(A) = 0 = \det A$. Assume now that $A \neq 0$, let $T \in \mathcal{L}(\mathbb{C}^n)$ be the operator whose matrix with respect to the standard basis $e := (e_1, \dots, e_n)$ of $\mathbb{C}^n$ is $A$, and set $r := \dim(\operatorname{range} T)$. Then $1 \le r < n$, since $T \neq 0$ and $T$ is [[Chapter 4 - Invertibility and Isomorphisms|not invertible]] and hence [[Chapter 2 - Null Spaces and Ranges|not surjective]]. By the [[Chapter 2 - Null Spaces and Ranges|Fundamental Theorem of Linear Maps]], $\dim(\operatorname{null} T) = n - r$; choose a basis $(u_{r+1}, \dots, u_n)$ of $\operatorname{null} T$ and [[Chapter 2 - Bases|extend it to a basis]] $u := (u_1, \dots, u_n)$ of $\mathbb{C}^n$. Because $T u_k = 0$ for all $k > r$, the list $(T u_1, \dots, T u_r)$ spans $\operatorname{range} T$ and has length $r = \dim(\operatorname{range} T)$, so it is a basis of $\operatorname{range} T$. Extend it to a basis $w := (w_1, \dots, w_n)$ of $\mathbb{C}^n$ with $w_k := T u_k$ for $k \in \{1, \dots, r\}$. The matrix $\mathcal{M}(T, u, w)$ of $T$ with respect to $u$ and $w$ is the diagonal matrix $E_r := \operatorname{diag}(\underbrace{1, \dots, 1}_{r}, \underbrace{0, \dots, 0}_{n - r})$. Factoring $T = I_{\mathbb{C}^n} \circ T \circ I_{\mathbb{C}^n}$ and applying [[Chapter 3 - Matrices|matrix multiplication of compositions]] gives $A = \mathcal{M}(T, e, e) = P E_r Q$, where $P := \mathcal{M}(I_{\mathbb{C}^n}, w, e)$ and $Q := \mathcal{M}(I_{\mathbb{C}^n}, e, u)$ are invertible by [[Chapter 4 - Invertibility and Isomorphisms|invertibility of change-of-basis matrices]]. Because $r < n$, at least one diagonal entry of $E_r$ is $0$, so property (2) gives $\delta(E_r) = 0$. Property (1) then yields
$$
\delta(A) = \delta(P)\delta(E_r)\delta(Q) = \delta(P) \cdot 0 \cdot \delta(Q) = 0 = \det A,
$$
where $\det A = 0$ holds because $A$ is [[Chapter 3 - Determinants|not invertible]].

---
### Elementary Shear Matrices and Unitriangular Factorization
For distinct indices $j, k \in \{1, \dots, n\}$, let $E_{j,k} \in \mathbb{C}^{n,n}$ denote the matrix whose $(j, k)$-entry is $1$ and all other entries are $0$. Note that $E_{j,k}^2 = 0$ because $j \neq k$.

Fix $j, k \in \{1, \dots, n\}$ with $j \neq k$, and let $c \in \mathbb{C} \setminus \{0\}$. Define the invertible diagonal matrix $D_0 := \operatorname{diag}(d_1, \dots, d_n) \in \mathbb{C}^{n,n}$ by $d_j := c$ and $d_m := 1$ for all $m \neq j$ (in particular, $d_k = 1$). Then $(D_0^{-1} E_{j,k} D_0)_{a,b} = d_a^{-1} (E_{j,k})_{a,b} d_b$ equals $c^{-1} \cdot 1 \cdot 1 = c^{-1}$ at $(a, b) = (j, k)$ and $0$ elsewhere, so
$$
D_0^{-1}(I_n + c E_{j,k})D_0 = I_n + E_{j,k}.
$$
By step 1, $\delta(I_n + c E_{j,k}) = \delta(I_n + E_{j,k})$ for every $c \in \mathbb{C} \setminus \{0\}$. Taking $c = 2$ gives $\delta(I_n + 2 E_{j,k}) = \delta(I_n + E_{j,k})$. On the other hand, since $E_{j,k}^2 = 0$,
$$
(I_n + E_{j,k})^2 = I_n + 2 E_{j,k}, \qquad (I_n + E_{j,k})(I_n - E_{j,k}) = I_n.
$$
Hence $I_n + E_{j,k}$ is invertible, which implies $\delta(I_n + E_{j,k}) \neq 0$, and property (1) gives
$$
\delta(I_n + E_{j,k})^2 = \delta\bigl((I_n + E_{j,k})^2\bigr) = \delta(I_n + 2 E_{j,k}) = \delta(I_n + E_{j,k}).
$$
Dividing by $\delta(I_n + E_{j,k}) \neq 0$ yields $\delta(I_n + E_{j,k}) = 1$. Therefore, for all $j \neq k$ and all $c \in \mathbb{C}$ (including $c = 0$, since $I_n + 0 E_{j,k} = I_n$),
$$
\delta(I_n + c E_{j,k}) = 1. \tag{2}
$$

Now let $\widetilde{U} \in \mathbb{C}^{n,n}$ be any unitriangular matrix, meaning $\widetilde{U}$ is upper-triangular with $\widetilde{U}_{m,m} = 1$ for all $m \in \{1, \dots, n\}$. Proceeding sequentially through columns $k = 2, 3, \dots, n$, and within each column $k$ through rows $j = k - 1, k - 2, \dots, 1$, left-multiplying by $I_n - u_{j,k} E_{j,k}$ (where $u_{j,k}$ is the current $(j, k)$-entry) subtracts $u_{j,k}$ times row $k$ from row $j$. Because row $k$ has $0$ in columns $1, \dots, k - 1$ and $1$ in column $k$, this operation leaves columns $1, \dots, k - 1$ and all rows other than $j$ unchanged, and sets the $(j, k)$-entry to $0$. After $k = n$, the resulting matrix is $I_n$. Thus there exist finitely many matrices $S_1, \dots, S_m$ of the form $I_n + c E_{j,k}$ ($1 \le j < k \le n$, $c \in \mathbb{C}$) such that $S_m \cdots S_1 \widetilde{U} = I_n$. Since $(I_n + c E_{j,k})^{-1} = I_n - c E_{j,k}$ is of the same form, $\widetilde{U} = S_1^{-1} \cdots S_m^{-1}$. Applying property (1) and step 2 gives
$$
\delta(\widetilde{U}) = \prod_{r=1}^m \delta(S_r^{-1}) = 1. \tag{3}
$$

---
### Invertible Matrices via Upper-Triangularization
Suppose finally that $A \in \mathbb{C}^{n,n}$ is invertible. Because the scalar field is $\mathbb{C}$, the operator on $\mathbb{C}^n$ represented by $A$ [[Chapter 3 - Upper-Triangular Matrices|has an upper-triangular matrix in some basis]] of $\mathbb{C}^n$; equivalently, by [[Chapter 4 - Invertibility and Isomorphisms|the change-of-basis formula]], there exists an invertible matrix $P \in \mathbb{C}^{n,n}$ such that $U := P^{-1} A P$ is upper-triangular. Let $\lambda_1, \dots, \lambda_n \in \mathbb{C}$ denote the diagonal entries of $U$. Since $A$ is invertible, $U$ is invertible, so [[Chapter 3 - Determinants|its determinant]] satisfies $\det U = \prod_{k=1}^n \lambda_k \neq 0$ and hence $\lambda_k \neq 0$ for every $k \in \{1, \dots, n\}$.

Let $D := \operatorname{diag}(\lambda_1, \dots, \lambda_n) \in \mathbb{C}^{n,n}$. Then $D$ is invertible with $D^{-1} = \operatorname{diag}(\lambda_1^{-1}, \dots, \lambda_n^{-1})$, and $\widetilde{U} := D^{-1} U$ is upper-triangular with all diagonal entries equal to $1$. Factoring $U = D \widetilde{U}$ and applying step 1, property (1), property (2), step 3, and [[Chapter 3 - Determinants|similarity invariance of the determinant]] yields
$$
\delta(A) = \delta(U) = \delta(D)\delta(\widetilde{U}) = \left(\prod_{k=1}^n \lambda_k\right) \cdot 1 = \det U = \det A.
$$

Thus $\delta(A) = \det A$ for all $A \in \mathbb{C}^{n,n}$.

$$
\textbf{Q.E.D.}
$$
