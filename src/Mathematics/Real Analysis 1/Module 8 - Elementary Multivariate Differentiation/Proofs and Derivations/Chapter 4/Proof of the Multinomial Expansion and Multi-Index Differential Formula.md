---
dg-publish: true
---
Let $m, k \in \mathbb{N}$, and adopt the conventions of Multi-Index Notation and Multi-Index Differential Operators in [[Chapter 4 - The Basic Facts of Multivariate Differentiation|Chapter 4]] (including $|\alpha| = \alpha_1 + \cdots + \alpha_m$, $\alpha! = \alpha_1! \cdots \alpha_m!$, $a^\alpha = (a^1)^{\alpha_1} \cdots (a^m)^{\alpha_m}$ with $0^0 := 1$, and $D^\alpha f = \partial_1^{\alpha_1} \cdots \partial_m^{\alpha_m} f$).

---
# Part 1
For any $p \in \mathbb{N}$, any integer $\ell \in \mathbb{N}_0 = \{0, 1, 2, \dots\}$, and any multi-index $\beta = (\beta_1, \dots, \beta_p) \in \mathbb{N}_0^p$ with $|\beta| = \ell$, define the occupation class $T_p(\beta)$ to be the set of all ordered $\ell$-tuples $(i_1, \dots, i_\ell) \in \{1, \dots, p\}^\ell$ in which each coordinate $r \in \{1, \dots, p\}$ appears exactly $\beta_r$ times (taking $\{1, \dots, p\}^0$ to consist of the unique empty $0$-tuple when $\ell = 0$).

Let $E \subseteq \mathbb{N}$ be the set of all $p \in \mathbb{N}$ such that for every $\ell \in \mathbb{N}_0$ and every $\beta \in \mathbb{N}_0^p$ with $|\beta| = \ell$, the cardinality of $T_p(\beta)$ equals:
$$
\begin{gather}
\bigl|T_p(\beta)\bigr| = \frac{\ell!}{\beta!} = \frac{\ell!}{\beta_1! \cdots \beta_p!}. \tag{1}
\end{gather}
$$
Establish $E = \mathbb{N}$ by mathematical induction on $p \in \mathbb{N}$:

- **Base Case ($p = 1$):**
  For any $\ell \in \mathbb{N}_0$, the sole multi-index $\beta \in \mathbb{N}_0^1$ with $|\beta| = \ell$ is $\beta = (\ell)$, and $\{1\}^\ell$ contains a single tuple (the constant tuple $(1, \dots, 1)$ when $\ell \ge 1$, or the empty tuple when $\ell = 0$). Thus $|T_1((\ell))| = 1 = \frac{\ell!}{\ell!}$, placing $1 \in E$.

- **Inductive Step ($p \in E \implies p + 1 \in E$):**
  Assume $p \in E$. Let $\ell \in \mathbb{N}_0$ and $\gamma = (\gamma_1, \dots, \gamma_p, \gamma_{p+1}) \in \mathbb{N}_0^{p+1}$ satisfy $|\gamma| = \ell$, and set $\beta := (\gamma_1, \dots, \gamma_p) \in \mathbb{N}_0^p$, so $|\beta| = \ell - \gamma_{p+1} \in \mathbb{N}_0$. Every tuple $(i_1, \dots, i_\ell) \in T_{p+1}(\gamma)$ is uniquely specified by first selecting the $\gamma_{p+1}$-element subset $S := \{s \in \{1, \dots, \ell\} \mid i_s = p + 1\} \subseteq \{1, \dots, \ell\}$ occupied by $p + 1$, and then placing an element of $T_p(\beta)$ in the remaining $\ell - \gamma_{p+1}$ positions taken in increasing order. The number of $\gamma_{p+1}$-element subsets of $\{1, \dots, \ell\}$ is the binomial coefficient $\binom{\ell}{\gamma_{p+1}} = \frac{\ell!}{\gamma_{p+1}!\,(\ell - \gamma_{p+1})!}$ (since an ordered selection of $\gamma_{p+1}$ distinct positions from $\ell$ positions has $\ell(\ell - 1)\cdots(\ell - \gamma_{p+1} + 1) = \frac{\ell!}{(\ell - \gamma_{p+1})!}$ outcomes and each subset arises from $\gamma_{p+1}!$ orderings, with $\binom{\ell}{0} = \binom{\ell}{\ell} = 1$). Applying the inductive hypothesis ($p \in E$) to $T_p(\beta)$ yields:
  $$
  \begin{gather}
  \bigl|T_{p+1}(\gamma)\bigr| = \binom{\ell}{\gamma_{p+1}} \cdot \bigl|T_p(\beta)\bigr| = \frac{\ell!}{\gamma_{p+1}!\,(\ell - \gamma_{p+1})!} \cdot \frac{(\ell - \gamma_{p+1})!}{\gamma_1! \cdots \gamma_p!} = \frac{\ell!}{\gamma_1! \cdots \gamma_p!\,\gamma_{p+1}!} = \frac{\ell!}{\gamma!}, \tag{2}
  \end{gather}
  $$
  placing $p + 1 \in E$.

By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$, so step 1 holds for all $p \in \mathbb{N}$ (in particular, $p = m$ and $\ell = k$).

---
# Part 2
Let $a = (a^1, \dots, a^m) \in \mathbb{R}^m$ be arbitrary. Prove by induction on $p \in \mathbb{N}$ that for every $k \in \mathbb{N}_0$ and every $b = (b^1, \dots, b^p) \in \mathbb{R}^p$:
$$
\begin{gather}
(b^1 + \cdots + b^p)^k = \sum_{|\beta| = k} \frac{k!}{\beta!}\,b^\beta, \tag{3}
\end{gather}
$$
where the sum ranges over all $\beta \in \mathbb{N}_0^p$ with $|\beta| = k$ (and $0^0 := 1$ in $(b^1 + \cdots + b^p)^0 = 1$ as well as in $b^\beta$).

- **Base Case ($p = 1$):**
  The sole $\beta \in \mathbb{N}_0^1$ with $|\beta| = k$ is $\beta = (k)$, giving $\sum_{|\beta|=k} \frac{k!}{\beta!} b^\beta = \frac{k!}{k!}(b^1)^k = (b^1)^k$, matching step 3.

- **Inductive Step ($p \to p + 1$):**
  Assume step 3 holds for dimension $p \in \mathbb{N}$ and all $k \in \mathbb{N}_0$. Let $b = (b^1, \dots, b^p, b^{p+1}) \in \mathbb{R}^{p+1}$ and $k \in \mathbb{N}_0$. Applying [[Proof of the Binomial Theorem|the Binomial Theorem]] to the two real scalars $u := b^1 + \cdots + b^p$ and $v := b^{p+1}$ (noting that step 3 for $p$ applies to $u^{k - \gamma_{p+1}}$ for every $\gamma_{p+1} \in \{0, \dots, k\}$) yields:
  $$
  \begin{align}
  (b^1 + \cdots + b^p + b^{p+1})^k &= \sum_{\gamma_{p+1} = 0}^k \binom{k}{\gamma_{p+1}}\,(b^1 + \cdots + b^p)^{k - \gamma_{p+1}}\,(b^{p+1})^{\gamma_{p+1}} \nonumber \\[2mm]
  &= \sum_{\gamma_{p+1} = 0}^k \frac{k!}{\gamma_{p+1}!\,(k - \gamma_{p+1})!} \left(\sum_{\gamma_1 + \cdots + \gamma_p = k - \gamma_{p+1}} \frac{(k - \gamma_{p+1})!}{\gamma_1! \cdots \gamma_p!}\,(b^1)^{\gamma_1} \cdots (b^p)^{\gamma_p}\right) (b^{p+1})^{\gamma_{p+1}} \nonumber \\[2mm]
  &= \sum_{\gamma_1 + \cdots + \gamma_{p+1} = k} \frac{k!}{\gamma_1! \cdots \gamma_{p+1}!}\,(b^1)^{\gamma_1} \cdots (b^{p+1})^{\gamma_{p+1}} = \sum_{|\gamma| = k} \frac{k!}{\gamma!}\,b^\gamma. \tag{4}
  \end{align}
  $$

By [[Proof that Induction Works|mathematical induction]], step 3 holds for every $p \in \mathbb{N}$. Specializing step 3 and step 4 to $p = m$ and $b = a = (a^1, \dots, a^m)$ establishes Part 1:
$$
\begin{gather}
(a^1 + \cdots + a^m)^k = \sum_{|\alpha| = k} \frac{k!}{\alpha!}\,a^\alpha = \sum_{\alpha_1 + \cdots + \alpha_m = k} \frac{k!}{\alpha_1! \cdots \alpha_m!}\,(a^1)^{\alpha_1} \cdots (a^m)^{\alpha_m}. \tag{5}
\end{gather}
$$
(Equivalently, expanding $(a^1 + \cdots + a^m)^k = \sum_{i_1, \dots, i_k = 1}^m a^{i_1} \cdots a^{i_k}$ by distributivity and partitioning $\{1, \dots, m\}^k$ into the disjoint classes $T_m(\alpha)$ for $|\alpha| = k$ collects $|T_m(\alpha)| = \frac{k!}{\alpha!}$ identical products $a^\alpha$ by step 1.)

---
# Part 3
Let $G \subseteq \mathbb{R}^m$ be an open set, let $f \in C^k(G, \mathbb{R})$, let $x \in G$, and let $h = (h^1, \dots, h^m) \in \mathbb{R}^m$. First prove by induction on $r \in \{1, \dots, k\}$ that for every $y \in G$:
$$
\begin{gather}
(h^1 \partial_1 + \cdots + h^m \partial_m)^r f(y) = \sum_{i_1 = 1}^m \cdots \sum_{i_r = 1}^m \partial_{i_1 \dots i_r} f(y)\,h^{i_1} \cdots h^{i_r}. \tag{6}
\end{gather}
$$
More formally, let $E' \subseteq \mathbb{N}$ consist of all $r \in \mathbb{N}$ such that either $r > k$ or $1 \le r \le k$ and step 6 holds for all $y \in G$. For $r = 1$, $(h^1 \partial_1 + \cdots + h^m \partial_m)^1 f(y) = \sum_{i_1=1}^m h^{i_1} \partial_{i_1} f(y)$ by definition of the directional differential operator, so $1 \in E'$. Assuming $r \in E'$ with $r < k$ (so $2 \le r + 1 \le k$), each $r$-th partial derivative $\partial_{i_1 \dots i_r} f$ belongs to $C^{k-r}(G, \mathbb{R}) \subseteq C^1(G, \mathbb{R})$ and is therefore differentiable on $G$ since [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]]. Applying $h^1 \partial_1 + \cdots + h^m \partial_m$ to step 6 via [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|linearity of coordinate partial differentiation]] yields, for every $y \in G$:
$$
\begin{align}
(h^1 \partial_1 + \cdots + h^m \partial_m)^{r+1} f(y) &= \sum_{i_{r+1} = 1}^m h^{i_{r+1}}\,\partial_{i_{r+1}} \left(\sum_{i_1 = 1}^m \cdots \sum_{i_r = 1}^m \partial_{i_1 \dots i_r} f(y)\,h^{i_1} \cdots h^{i_r}\right) \nonumber \\[2mm]
&= \sum_{i_1 = 1}^m \cdots \sum_{i_r = 1}^m \sum_{i_{r+1} = 1}^m \partial_{i_{r+1} i_1 \dots i_r} f(y)\,h^{i_1} \cdots h^{i_r} h^{i_{r+1}}. \tag{7}
\end{align}
$$
Because $r + 1 \ge 2$ and $f \in C^k(G, \mathbb{R}) \subseteq C^{r+1}(G, \mathbb{R})$, [[Proof of Permutation Invariance of Higher-Order Partial Derivatives|permutation invariance of higher-order partial derivatives]] yields $\partial_{i_{r+1} i_1 \dots i_r} f(y) = \partial_{i_1 \dots i_r i_{r+1}} f(y)$ for all $y \in G$, transforming step 7 into step 6 for $r + 1$ and placing $r + 1 \in E'$. By [[Proof that Induction Works|mathematical induction]], $E' = \mathbb{N}$, so step 6 holds at $r = k$ and $y = x$.

Finally, partition the finite index set $\{1, \dots, m\}^k$ into the pairwise disjoint occupation classes $T_m(\alpha)$ indexed by all multi-indices $\alpha = (\alpha_1, \dots, \alpha_m) \in \mathbb{N}_0^m$ satisfying $|\alpha| = k$:
$$
\begin{gather}
\{1, \dots, m\}^k = \bigsqcup_{|\alpha| = k} T_m(\alpha). \tag{8}
\end{gather}
$$
Fix any $\alpha \in \mathbb{N}_0^m$ with $|\alpha| = k$ and any tuple $(i_1, \dots, i_k) \in T_m(\alpha)$. By commutativity of real multiplication, $h^{i_1} \cdots h^{i_k} = (h^1)^{\alpha_1} \cdots (h^m)^{\alpha_m} = h^\alpha$ (holding even when some $h^r = 0$ and $\alpha_r = 0$, since $r$ does not appear in $(i_1, \dots, i_k)$ and $0^0 = 1$). Furthermore:
- If $k = 1$, then $\alpha = e_r$ for a unique $r \in \{1, \dots, m\}$, $T_m(e_r) = \{(r)\}$, and $\partial_r f(x) = D^{e_r} f(x)$.
- If $k \ge 2$, then the canonical ordered $k$-tuple $(1, \dots, 1, 2, \dots, 2, \dots, m, \dots, m)$ containing $\alpha_r$ copies of each $r \in \{1, \dots, m\}$ is a permutation of $(i_1, \dots, i_k)$, so [[Proof of Permutation Invariance of Higher-Order Partial Derivatives|permutation invariance of higher-order partial derivatives]] (since $f \in C^k(G, \mathbb{R})$) together with right-to-left composition (Multi-Index Notation and Multi-Index Differential Operators) yields $\partial_{i_1 \dots i_k} f(x) = \partial_1^{\alpha_1} \cdots \partial_m^{\alpha_m} f(x) = D^\alpha f(x)$.

In both cases, every tuple $(i_1, \dots, i_k) \in T_m(\alpha)$ contributes the identical term $D^\alpha f(x)\,h^\alpha$. Grouping step 6 ($r = k$, $y = x$) according to step 8 and substituting $|T_m(\alpha)| = \frac{k!}{\alpha!}$ from Part 1 (step 1) produces:
$$
\begin{gather}
(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) = \sum_{i_1 = 1}^m \cdots \sum_{i_k = 1}^m \partial_{i_1 \dots i_k} f(x)\,h^{i_1} \cdots h^{i_k} = \sum_{|\alpha| = k} \sum_{(i_1, \dots, i_k) \in T_m(\alpha)} D^\alpha f(x)\,h^\alpha = \sum_{|\alpha| = k} \frac{k!}{\alpha!}\,D^\alpha f(x)\,h^\alpha. \tag{9}
\end{gather}
$$
$$\textbf{Q.E.D.}$$
