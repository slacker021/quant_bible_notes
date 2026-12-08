---
dg-publish: true
---
Let $m, k \in \mathbb{N}$ with $k \ge 2$, and let $G \subseteq \mathbb{R}^m$ be an open set. By [[Chapter 4 - The Basic Facts of Multivariate Differentiation|Higher-Order Partial Derivatives and Smoothness Classes $C^k(G, \mathbb{R})$]], higher-order partial derivatives follow right-to-left composition order: for any ordered $r$-tuple $(j_1, \dots, j_r) \in \{1, \dots, m\}^r$ ($r \ge 2$), $\partial_{j_1 j_2 \dots j_r} f = \partial_{j_1}(\partial_{j_2 \dots j_r} f)$.

If $m = 1$, then $\{1, \dots, m\} = \{1\}$, so every $k$-tuple is $(1, \dots, 1)$ and $i_{\sigma(s)} = 1 = i_s$ for every $s \in \{1, \dots, k\}$ and every bijection $\sigma : \{1, \dots, k\} \to \{1, \dots, k\}$, making the desired identity hold automatically. Assume henceforth that $m \ge 2$.

Define $E \subseteq \mathbb{N}$ to be the set of all natural numbers $n \in \mathbb{N}$ such that for every function $g \in C^{n+1}(G, \mathbb{R})$, every point $x \in G$, every ordered $(n + 1)$-tuple $(i_1, \dots, i_{n+1}) \in \{1, \dots, m\}^{n+1}$, and every bijection $\sigma : \{1, \dots, n + 1\} \to \{1, \dots, n + 1\}$:
$$
\begin{gather}
\partial_{i_{\sigma(1)} \dots i_{\sigma(n+1)}} g(x) = \partial_{i_1 \dots i_{n+1}} g(x). \tag{1}
\end{gather}
$$
The argument proceeds by mathematical induction on $n \in \mathbb{N}$ (representing derivative order $k = n + 1 \ge 2$).

- **Base Case ($n = 1$, Order $k = 2$):**
  Let $g \in C^2(G, \mathbb{R})$, let $x \in G$, let $(i_1, i_2) \in \{1, \dots, m\}^2$, and let $\sigma : \{1, 2\} \to \{1, 2\}$ be a bijection. If $\sigma(1) = 1$, then $\sigma(2) = 2$, so $\partial_{i_{\sigma(1)} i_{\sigma(2)}} g(x) = \partial_{i_1 i_2} g(x)$ identically. If $\sigma(1) = 2$, then $\sigma(2) = 1$: when $i_1 = i_2$, $\partial_{i_2 i_1} g(x) = \partial_{i_1 i_1} g(x) = \partial_{i_1 i_2} g(x)$ identically; when $i_1 \neq i_2$, because $g \in C^2(G, \mathbb{R})$ ensures that $\partial_{i_1} g$, $\partial_{i_2} g$, $\partial_{i_1 i_2} g$, and $\partial_{i_2 i_1} g$ exist everywhere on the open set $G \subseteq \mathbb{R}^m$ ($m \ge 2$) and that both $\partial_{i_1 i_2} g$ and $\partial_{i_2 i_1} g$ are continuous at $x$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's Theorem on Mixed Partial Derivatives]] yields:
  $$
  \begin{gather}
  \partial_{i_2 i_1} g(x) = \partial_{i_1 i_2} g(x). \tag{2}
  \end{gather}
  $$
  Step 2 verifies step 1 for $n = 1$, placing $1 \in E$.

- **Inductive Step ($n \in E \implies n + 1 \in E$):**
  Assume $n \in E$, and set $r := n + 1 \ge 2$ so that step 1 holds for all functions in $C^r(G, \mathbb{R})$ and all permutations of $\{1, \dots, r\}$. Let $g \in C^{r+1}(G, \mathbb{R})$, let $x \in G$, let $(i_1, \dots, i_{r+1}) \in \{1, \dots, m\}^{r+1}$, and let $\sigma : \{1, \dots, r + 1\} \to \{1, \dots, r + 1\}$ be an arbitrary bijection. Because $g \in C^{r+1}(G, \mathbb{R})$, the definition of higher-order partial derivatives and smoothness classes $C^k(G, \mathbb{R})$ guarantees that $g \in C^r(G, \mathbb{R})$ and that every partial derivative of $g$ of order at most $r + 1$ exists and is continuous everywhere on $G$. Put $p := \sigma(1) \in \{1, \dots, r + 1\}$.

  - **Case A ($p = 1$):**
    Because $\sigma(1) = 1$, the shifted map $\tau : \{1, \dots, r\} \to \{1, \dots, r\}$ defined by $\tau(s) := \sigma(s + 1) - 1$ is a bijection satisfying $i_{\sigma(s+1)} = i_{1 + \tau(s)}$ for all $s \in \{1, \dots, r\}$. Applying the inductive hypothesis ($n \in E$) to $g \in C^r(G, \mathbb{R})$ on the $r$-tuple $(i_2, \dots, i_{r+1})$ and bijection $\tau$ yields, for every $y \in G$:
    $$
    \begin{gather}
    \partial_{i_{\sigma(2)} \dots i_{\sigma(r+1)}} g(y) = \partial_{i_2 \dots i_{r+1}} g(y). \tag{3}
    \end{gather}
    $$
    Differentiating both identical functions on the open set $G$ with respect to $x^{i_1}$ at $x$ gives:
    $$
    \begin{gather}
    \partial_{i_{\sigma(1)} i_{\sigma(2)} \dots i_{\sigma(r+1)}} g(x) = \partial_{i_1}\bigl(\partial_{i_{\sigma(2)} \dots i_{\sigma(r+1)}} g\bigr)(x) = \partial_{i_1}\bigl(\partial_{i_2 \dots i_{r+1}} g\bigr)(x) = \partial_{i_1 i_2 \dots i_{r+1}} g(x). \tag{4}
    \end{gather}
    $$

  - **Case B ($p \in \{2, \dots, r + 1\}$):**
    Rearrange the tail $(i_2, \dots, i_{r+1})$ of length $r$ by placing $i_p$ first and keeping the remaining $r - 1 \ge 1$ indices in their original order: define $(j_3, \dots, j_{r+1}) := (i_2, \dots, i_{p-1}, i_{p+1}, \dots, i_{r+1})$ (meaning $(i_3, \dots, i_{r+1})$ when $p = 2$, and $(i_2, \dots, i_r)$ when $p = r + 1$). Because $(i_p, j_3, \dots, j_{r+1})$ is obtained from $(i_2, \dots, i_{r+1})$ by a permutation of $\{1, \dots, r\}$, the inductive hypothesis ($n \in E$) applied to $g \in C^r(G, \mathbb{R})$ yields, for every $y \in G$:
    $$
    \begin{gather}
    \partial_{i_2 \dots i_{r+1}} g(y) = \partial_{i_p j_3 \dots j_{r+1}} g(y). \tag{5}
    \end{gather}
    $$
    Set $h := \partial_{j_3 \dots j_{r+1}} g : G \to \mathbb{R}$. Because $h$ is a partial derivative of $g \in C^{r+1}(G, \mathbb{R})$ of order $r - 1$, every first partial derivative $\partial_a h = \partial_{a j_3 \dots j_{r+1}} g$ (order $r$) and every second partial derivative $\partial_{ba} h = \partial_{ba j_3 \dots j_{r+1}} g$ (order $r + 1$) exists and is continuous everywhere on $G$, so $h \in C^2(G, \mathbb{R})$. Differentiating step 5 on $G$ with respect to $x^{i_1}$ yields, for every $y \in G$:
    $$
    \begin{gather}
    \partial_{i_1 i_2 \dots i_{r+1}} g(y) = \partial_{i_1}\bigl(\partial_{i_p} h\bigr)(y) = \partial_{i_1 i_p} h(y). \tag{6}
    \end{gather}
    $$
    If $i_1 = i_p$, then $\partial_{i_1 i_p} h(y) = \partial_{i_p i_1} h(y)$ identically; if $i_1 \neq i_p$, applying [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's Theorem on Mixed Partial Derivatives]] to $h \in C^2(G, \mathbb{R})$ on the open set $G \subseteq \mathbb{R}^m$ ($m \ge 2$) also gives $\partial_{i_1 i_p} h(y) = \partial_{i_p i_1} h(y)$ for all $y \in G$. Substituting this swap into step 6 yields, for all $y \in G$:
    $$
    \begin{gather}
    \partial_{i_1 i_2 \dots i_{r+1}} g(y) = \partial_{i_p i_1} h(y) = \partial_{i_p}\bigl(\partial_{i_1 j_3 \dots j_{r+1}} g\bigr)(y). \tag{7}
    \end{gather}
    $$
    Finally, compare the $r$-tuple $(i_1, j_3, \dots, j_{r+1})$—which equals $(i_1, \dots, i_{p-1}, i_{p+1}, \dots, i_{r+1})$—with $(i_{\sigma(2)}, \dots, i_{\sigma(r+1)})$. Let $\psi : \{1, \dots, r\} \to \{1, \dots, r + 1\} \setminus \{p\}$ be the unique order-preserving bijection sending $(1, \dots, r)$ onto $(1, \dots, p - 1, p + 1, \dots, r + 1)$. Because $\sigma$ maps $\{2, \dots, r + 1\}$ bijectively onto $\{1, \dots, r + 1\} \setminus \{p\}$, the map $\tilde{\tau} : \{1, \dots, r\} \to \{1, \dots, r\}$ given by $\tilde{\tau}(s) := \psi^{-1}(\sigma(s + 1))$ is a bijection of $\{1, \dots, r\}$ satisfying $i_{\psi(\tilde{\tau}(s))} = i_{\sigma(s+1)}$. Applying the inductive hypothesis ($n \in E$) to $g \in C^r(G, \mathbb{R})$ on $(i_1, j_3, \dots, j_{r+1})$ and $\tilde{\tau}$ produces, for every $y \in G$:
    $$
    \begin{gather}
    \partial_{i_1 j_3 \dots j_{r+1}} g(y) = \partial_{i_{\sigma(2)} \dots i_{\sigma(r+1)}} g(y). \tag{8}
    \end{gather}
    $$
    Differentiating both sides of step 8 on $G$ with respect to $x^{i_p} = x^{i_{\sigma(1)}}$ at $x$ and substituting into step 7 yields:
    $$
    \begin{gather}
    \partial_{i_1 i_2 \dots i_{r+1}} g(x) = \partial_{i_{\sigma(1)}}\bigl(\partial_{i_{\sigma(2)} \dots i_{\sigma(r+1)}} g\bigr)(x) = \partial_{i_{\sigma(1)} \dots i_{\sigma(r+1)}} g(x). \tag{9}
    \end{gather}
    $$

  Combining step 4 (Case A) and step 9 (Case B) proves that $n + 1 \in E$.

By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$. Specializing $n = k - 1 \in \mathbb{N}$ and $g = f \in C^k(G, \mathbb{R})$ establishes $\partial_{i_{\sigma(1)} \dots i_{\sigma(k)}} f(x) = \partial_{i_1 \dots i_k} f(x)$ for every $x \in G$, every $(i_1, \dots, i_k) \in \{1, \dots, m\}^k$, and every bijection $\sigma : \{1, \dots, k\} \to \{1, \dots, k\}$.
$$\textbf{Q.E.D.}$$
