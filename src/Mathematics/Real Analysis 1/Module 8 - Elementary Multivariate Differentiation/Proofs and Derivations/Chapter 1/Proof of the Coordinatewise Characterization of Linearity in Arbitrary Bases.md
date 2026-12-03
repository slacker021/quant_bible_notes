---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $\{e_1, \dots, e_m\}$ be an ordered basis of $\mathbb{R}^m$, and let $\{\tilde{e}_1, \dots, \tilde{e}_n\}$ be an ordered basis of $\mathbb{R}^n$ ([[Chapter 2 - Bases]]). For any mapping $L : \mathbb{R}^m \to \mathbb{R}^n$ and any vector $h \in \mathbb{R}^m$, [[Proof of the Unique Representation Criterion for a Basis]] guarantees a unique $n$-tuple of real scalars $\bigl(L^1(h), \dots, L^n(h)\bigr) \in \mathbb{R}^n$ satisfying
$$
\begin{gather}
L(h) = \sum_{j=1}^n L^j(h)\tilde{e}_j = L^j(h)\tilde{e}_j, \tag{1}
\end{gather}
$$
thereby defining the coordinate functions $L^1, \dots, L^n : \mathbb{R}^m \to \mathbb{R}$ unambiguously.

# Part 1: Coordinatewise Characterization of Linearity
Suppose first that $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Let $h_1, h_2 \in \mathbb{R}^m$ and $\lambda \in \mathbb{R}$ be arbitrary. By additivity of $L$, step 1, and the vector-space axioms of $\mathbb{R}^n$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]),
$$
\begin{gather}
\sum_{j=1}^n L^j(h_1 + h_2)\tilde{e}_j = L(h_1 + h_2) = L(h_1) + L(h_2) = \sum_{j=1}^n L^j(h_1)\tilde{e}_j + \sum_{j=1}^n L^j(h_2)\tilde{e}_j = \sum_{j=1}^n \bigl(L^j(h_1) + L^j(h_2)\bigr)\tilde{e}_j. \tag{2}
\end{gather}
$$
Similarly, by homogeneity of $L$ and step 1,
$$
\begin{gather}
\sum_{j=1}^n L^j(\lambda h_1)\tilde{e}_j = L(\lambda h_1) = \lambda L(h_1) = \lambda \sum_{j=1}^n L^j(h_1)\tilde{e}_j = \sum_{j=1}^n \bigl(\lambda L^j(h_1)\bigr)\tilde{e}_j. \tag{3}
\end{gather}
$$
Because $\{\tilde{e}_1, \dots, \tilde{e}_n\}$ is a basis of $\mathbb{R}^n$, [[Proof of the Unique Representation Criterion for a Basis]] forces the coefficients of $\tilde{e}_j$ on both sides of step 2 and step 3 to coincide for every $j \in \{1, \dots, n\}$:
$$
\begin{gather}
L^j(h_1 + h_2) = L^j(h_1) + L^j(h_2) \qquad \text{and} \qquad L^j(\lambda h_1) = \lambda L^j(h_1). \tag{4}
\end{gather}
$$
Step 4 confirms additivity and homogeneity of every coordinate function $L^j$, proving that $L^j \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ for each $j \in \{1, \dots, n\}$.

Conversely, suppose that every coordinate function $L^j : \mathbb{R}^m \to \mathbb{R}$ ($j \in \{1, \dots, n\}$) is a linear functional on $\mathbb{R}^m$. Let $h_1, h_2 \in \mathbb{R}^m$ and $\lambda \in \mathbb{R}$ be arbitrary. Using step 1, linearity of each $L^j$, and vector-space distributivity and associativity in $\mathbb{R}^n$ gives:
$$
\begin{align}
L(h_1 + h_2) &= \sum_{j=1}^n L^j(h_1 + h_2)\tilde{e}_j = \sum_{j=1}^n \bigl(L^j(h_1) + L^j(h_2)\bigr)\tilde{e}_j = \sum_{j=1}^n L^j(h_1)\tilde{e}_j + \sum_{j=1}^n L^j(h_2)\tilde{e}_j = L(h_1) + L(h_2), \nonumber \\[2mm]
L(\lambda h_1) &= \sum_{j=1}^n L^j(\lambda h_1)\tilde{e}_j = \sum_{j=1}^n \bigl(\lambda L^j(h_1)\bigr)\tilde{e}_j = \lambda \sum_{j=1}^n L^j(h_1)\tilde{e}_j = \lambda L(h_1). \tag{5}
\end{align}
$$
Step 5 establishes that $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$.

---
# Part 2: Matrix Representation and Uniqueness
Assume $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$. Expanding each basis image $L(e_i)$ ($i \in \{1, \dots, m\}$) via step 1 sets $a^j_i := L^j(e_i) \in \mathbb{R}$ for $j \in \{1, \dots, n\}$ and $i \in \{1, \dots, m\}$, so that
$$
\begin{gather}
L(e_i) = \sum_{j=1}^n a^j_i \tilde{e}_j = a^j_i \tilde{e}_j \qquad (i \in \{1, \dots, m\}). \tag{6}
\end{gather}
$$
By definition of the matrix of a linear map in [[Chapter 3 - Matrices]], the scalars $a^j_i$ form the $n$-by-$m$ matrix $A := \mathcal{M}\bigl(L, (e_1, \dots, e_m), (\tilde{e}_1, \dots, \tilde{e}_n)\bigr) \in \mathbb{R}^{n, m}$ with entries $A_{j, i} = a^j_i$ (row $j$, column $i$).

Let $h \in \mathbb{R}^m$ be arbitrary, and let $h = \sum_{i=1}^m h^i e_i = h^i e_i$ be its unique expansion in $\{e_1, \dots, e_m\}$ ([[Proof of the Unique Representation Criterion for a Basis]]). Applying Proposition 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] to $L$, substituting step 6, and regrouping finite sums in $\mathbb{R}^n$ yields:
$$
\begin{gather}
L(h) = L\!\left(\sum_{i=1}^m h^i e_i\right) = \sum_{i=1}^m h^i L(e_i) = \sum_{i=1}^m h^i \left(\sum_{j=1}^n a^j_i \tilde{e}_j\right) = \sum_{j=1}^n \left(\sum_{i=1}^m a^j_i h^i\right) \tilde{e}_j = (a^j_i h^i)\tilde{e}_j. \tag{7}
\end{gather}
$$
Comparing step 7 with step 1 via [[Proof of the Unique Representation Criterion for a Basis]] yields:
$$
\begin{gather}
L^j(h) = \sum_{i=1}^m a^j_i h^i = a^j_i h^i \qquad \text{for every } j \in \{1, \dots, n\}. \tag{8}
\end{gather}
$$
By [[Proof of Action of a Linear Map via Matrix Multiplication]] (in [[Chapter 4 - Invertibility and Isomorphisms]]), the coordinate column matrices $\mathcal{M}(h) := (h^1, \dots, h^m)^{\mathrm{t}} \in \mathbb{R}^{m, 1}$ and $\mathcal{M}(L(h)) := (L^1(h), \dots, L^n(h))^{\mathrm{t}} \in \mathbb{R}^{n, 1}$ satisfy $\mathcal{M}(L(h)) = A\mathcal{M}(h)$ in $\mathbb{R}^{n, 1}$ (matching step 8 entry by entry).

To prove uniqueness of $A$, suppose $B = (b^j_i) \in \mathbb{R}^{n, m}$ is any $n$-by-$m$ matrix satisfying $L(h^i e_i) = (b^j_i h^i)\tilde{e}_j$ for all $h = h^i e_i \in \mathbb{R}^m$. Fix an arbitrary index $k \in \{1, \dots, m\}$ and evaluate at $h = e_k$, whose coordinates in $\{e_1, \dots, e_m\}$ are $h^i = \delta^i_k$ ($1$ if $i = k$ and $0$ otherwise). Comparing with step 6 gives:
$$
\begin{gather}
\sum_{j=1}^n b^j_k \tilde{e}_j = \sum_{j=1}^n \left(\sum_{i=1}^m b^j_i \delta^i_k\right) \tilde{e}_j = L(e_k) = \sum_{j=1}^n a^j_k \tilde{e}_j. \tag{9}
\end{gather}
$$
Applying [[Proof of the Unique Representation Criterion for a Basis]] to step 9 forces $b^j_k = a^j_k$ for all $j \in \{1, \dots, n\}$ and $k \in \{1, \dots, m\}$, so $B = A$.

---
# Part 3: Converse Construction from an $n$-by-$m$ Matrix
Let $A = (a^j_i) \in \mathbb{R}^{n, m}$ be an arbitrary $n$-by-$m$ matrix with $(j, i)$-entry $A_{j, i} = a^j_i$. For each $i \in \{1, \dots, m\}$, define the target vector $w_i \in \mathbb{R}^n$ by:
$$
\begin{gather}
w_i := \sum_{j=1}^n a^j_i \tilde{e}_j. \tag{10}
\end{gather}
$$
Because $\{e_1, \dots, e_m\}$ is a basis of $\mathbb{R}^m$, [[Proof of the Linear Map Lemma]] guarantees the existence of a unique linear map $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ satisfying $L(e_i) = w_i$ for every $i \in \{1, \dots, m\}$, given explicitly for every $h = \sum_{i=1}^m h^i e_i = h^i e_i \in \mathbb{R}^m$ by:
$$
\begin{gather}
L(h^i e_i) = \sum_{i=1}^m h^i w_i = \sum_{i=1}^m h^i \left(\sum_{j=1}^n a^j_i \tilde{e}_j\right) = \sum_{j=1}^n \left(\sum_{i=1}^m a^j_i h^i\right) \tilde{e}_j = (a^j_i h^i)\tilde{e}_j. \tag{11}
\end{gather}
$$
By step 10, $L(e_i) = \sum_{j=1}^n a^j_i \tilde{e}_j$ for each $i \in \{1, \dots, m\}$, so [[Proof of the Unique Representation Criterion for a Basis]] and the definition of matrix representation in [[Chapter 3 - Matrices]] (as well as [[Proof of Matrix-Representation Isomorphism]]) yield $\mathcal{M}\bigl(L, (e_1, \dots, e_m), (\tilde{e}_1, \dots, \tilde{e}_n)\bigr) = A$. Finally, if any linear map $\tilde{L} \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ satisfies $\tilde{L}(h^i e_i) = (a^j_i h^i)\tilde{e}_j$ for all $h \in \mathbb{R}^m$, then evaluating at $h = e_k$ ($k \in \{1, \dots, m\}$) yields $\tilde{L}(e_k) = w_k = L(e_k)$, whence uniqueness in [[Proof of the Linear Map Lemma]] forces $\tilde{L} = L$.

$$\textbf{Q.E.D.}$$