---
dg-publish: true
---
Let $X$ be a non-empty set, $\mathcal{B}$ a filter base in $X$ ([[Chapter 2 - Limits of Functions]]), $m, n \in \mathbb{N}$, $g : X \to \mathbb{R}^n$, and $f = (f^1, \dots, f^m) : X \to \mathbb{R}^m$ with scalar component functions $f^i : X \to \mathbb{R}$ ($i \in \{1, \dots, m\}$). Vector limits and Euclidean norms $\|\cdot\|_2$ on $\mathbb{R}^m$ and $\mathbb{R}^n$ follow [[Chapter 2 - Limits and Continuity of Functions of Several Variables]] and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]. By Part 2 of [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m]], every $x \in X$ satisfies:
$$
\begin{gather}
|f^i(x)| \le \|f(x)\|_2 \le \|f(x)\|_1 = \sum_{j=1}^m |f^j(x)| \qquad \text{for every } i \in \{1, \dots, m\}. \tag{1}
\end{gather}
$$

# Part 1: Coordinatewise Characterization of Little-$o$
Suppose first that $f(x) = o(g(x))$ over $\mathcal{B}$. Then there exist $B_0 \in \mathcal{B}$ and a real-valued function $\alpha : X \to \mathbb{R}$ satisfying $\lim_{\mathcal{B}} \alpha(x) = 0$ such that:
$$
\begin{gather}
\|f(x)\|_2 = \alpha(x)\,\|g(x)\|_2 \qquad \text{for all } x \in B_0. \tag{2}
\end{gather}
$$
Fix $i \in \{1, \dots, m\}$ and define $\alpha_i : X \to \mathbb{R}$ without zero-division ambiguity by
$$
\begin{gather}
\alpha_i(x) := \begin{cases} \dfrac{|f^i(x)|}{\|g(x)\|_2}, & \text{if } x \in B_0 \text{ and } g(x) \neq 0, \\[2.5mm] 0, & \text{otherwise.} \end{cases} \tag{3}
\end{gather}
$$
If $x \in B_0$ satisfies $g(x) = 0$, then $\|g(x)\|_2 = 0$, so step 2 gives $\|f(x)\|_2 = 0$, whence step 1 forces $|f^i(x)| = 0 = \alpha_i(x)\,\|g(x)\|_2$ and $0 = \alpha_i(x) \le |\alpha(x)|$. If $x \in B_0$ satisfies $g(x) \neq 0$, then $\|g(x)\|_2 > 0$, so step 3 yields $|f^i(x)| = \alpha_i(x)\,\|g(x)\|_2$, while step 1 and step 2 yield:
$$
\begin{gather}
0 \le \alpha_i(x) = \frac{|f^i(x)|}{\|g(x)\|_2} \le \frac{\|f(x)\|_2}{\|g(x)\|_2} = \alpha(x) \le |\alpha(x)|. \tag{4}
\end{gather}
$$
Thus $|f^i(x)| = \alpha_i(x)\,\|g(x)\|_2$ and $0 \le \alpha_i(x) \le |\alpha(x)|$ hold for all $x \in B_0$. Because $\lim_{\mathcal{B}} \alpha(x) = 0$ means by definition ([[Chapter 2 - Limits of Functions]]) that for every $\varepsilon > 0$ there exists $B \in \mathcal{B}$ on which $\big||\alpha(x)| - 0\big| = |\alpha(x) - 0| < \varepsilon$, one has $\lim_{\mathcal{B}} |\alpha(x)| = 0$. Since $\lim_{\mathcal{B}} 0 = 0$ (Theorem 1 of [[Proof of General Limit Properties]]) and $0 \le \alpha_i(x) \le |\alpha(x)|$ holds on $B_0 \in \mathcal{B}$ (and hence ultimately over $\mathcal{B}$), Theorem 3 (Squeeze Theorem) of [[Proof of Passage to Limit and Inequalities]] gives $\lim_{\mathcal{B}} \alpha_i(x) = 0$. Therefore $f^i(x) = o(g(x))$ over $\mathcal{B}$ for every $i \in \{1, \dots, m\}$.

Conversely, suppose that $f^i(x) = o(g(x))$ over $\mathcal{B}$ for every $i \in \{1, \dots, m\}$. Then for each $i \in \{1, \dots, m\}$ there exist $B_i \in \mathcal{B}$ and $\alpha_i : X \to \mathbb{R}$ with $\lim_{\mathcal{B}} \alpha_i(x) = 0$ such that:
$$
\begin{gather}
|f^i(x)| = \alpha_i(x)\,\|g(x)\|_2 \qquad \text{for all } x \in B_i. \tag{5}
\end{gather}
$$
By finite induction on the filter-directedness axiom of $\mathcal{B}$ ([[Chapter 2 - Limits of Functions]], [[Proof that Induction Works]]), setting $\tilde{B}_1 := B_1$ and inductively choosing $\tilde{B}_{i+1} \in \mathcal{B}$ with $\tilde{B}_{i+1} \subseteq \tilde{B}_i \cap B_{i+1}$ for $1 \le i \le m - 1$ produces $B_0 := \tilde{B}_m \in \mathcal{B}$ satisfying $B_0 \subseteq \bigcap_{i=1}^m B_i$. For every $x \in B_0$, step 1 and step 5 give:
$$
\begin{gather}
\|f(x)\|_2 \le \sum_{i=1}^m |f^i(x)| = \sum_{i=1}^m \alpha_i(x)\,\|g(x)\|_2 \le \left(\sum_{i=1}^m |\alpha_i(x)|\right) \|g(x)\|_2. \tag{6}
\end{gather}
$$
Define $\alpha : X \to \mathbb{R}$ by
$$
\begin{gather}
\alpha(x) := \begin{cases} \dfrac{\|f(x)\|_2}{\|g(x)\|_2}, & \text{if } x \in B_0 \text{ and } g(x) \neq 0, \\[2.5mm] 0, & \text{otherwise.} \end{cases} \tag{7}
\end{gather}
$$
At any $x \in B_0$ with $g(x) = 0$, step 6 forces $\|f(x)\|_2 = 0 = \alpha(x)\,\|g(x)\|_2$ and $0 = \alpha(x) \le \sum_{i=1}^m |\alpha_i(x)|$; at any $x \in B_0$ with $g(x) \neq 0$, step 7 and step 6 give $\|f(x)\|_2 = \alpha(x)\,\|g(x)\|_2$ and $0 \le \alpha(x) \le \sum_{i=1}^m |\alpha_i(x)|$. Because $\lim_{\mathcal{B}} |\alpha_i(x)| = 0$ for each $i \in \{1, \dots, m\}$, finite induction using Theorem 1 of [[Proof of Arithmetic Operations on Limits]] gives $\lim_{\mathcal{B}} \sum_{i=1}^m |\alpha_i(x)| = 0$. Applying Theorem 1 of [[Proof of General Limit Properties]] and Theorem 3 of [[Proof of Passage to Limit and Inequalities]] yields $\lim_{\mathcal{B}} \alpha(x) = 0$, proving that $f(x) = o(g(x))$ over $\mathcal{B}$.

---
# Part 2: Coordinatewise Characterization of Big-$O$
Suppose first that $f(x) = O(g(x))$ over $\mathcal{B}$. Then there exist $B_0 \in \mathcal{B}$ and a constant $C > 0$ such that $\|f(x)\|_2 \le C\,\|g(x)\|_2$ for all $x \in B_0$. Combining this bound with step 1 shows that for every $i \in \{1, \dots, m\}$ and all $x \in B_0$:
$$
\begin{gather}
|f^i(x)| \le \|f(x)\|_2 \le C\,\|g(x)\|_2. \tag{8}
\end{gather}
$$
Step 8 establishes that $f^i(x) = O(g(x))$ over $\mathcal{B}$ for every $i \in \{1, \dots, m\}$.

Conversely, suppose that $f^i(x) = O(g(x))$ over $\mathcal{B}$ for every $i \in \{1, \dots, m\}$. For each $i \in \{1, \dots, m\}$, there exist $B_i \in \mathcal{B}$ and a constant $C_i > 0$ such that $|f^i(x)| \le C_i\,\|g(x)\|_2$ for all $x \in B_i$. By finite induction on the filter-directedness axiom of $\mathcal{B}$, choose $B_0 \in \mathcal{B}$ with $B_0 \subseteq \bigcap_{i=1}^m B_i$, and define $C := \sum_{i=1}^m C_i > 0$. By step 1, for every $x \in B_0$:
$$
\begin{gather}
\|f(x)\|_2 \le \sum_{i=1}^m |f^i(x)| \le \sum_{i=1}^m C_i\,\|g(x)\|_2 = C\,\|g(x)\|_2. \tag{9}
\end{gather}
$$
Because $B_0 \in \mathcal{B}$ and $C > 0$, step 9 establishes that $f(x) = O(g(x))$ over $\mathcal{B}$.

$$\textbf{Q.E.D.}$$