---
dg-publish: true
---
Let $M \subseteq \mathbb{R}^m$, let $x_0 \in \operatorname{int}(M)$, and let $x_1 \in \operatorname{ext}(M)$ (an exterior point of $M$, meaning $x_1 \in \operatorname{int}(\mathbb{R}^m \setminus M)$). Let $\Gamma : [\alpha, \beta] \to \mathbb{R}^m$ ($\alpha < \beta$) be a continuous path with $\Gamma(\alpha) = x_0$ and $\Gamma(\beta) = x_1$.

Suppose for contradiction that $\Gamma([\alpha, \beta]) \cap \partial M = \emptyset$. By definition of the boundary, a point $x \in \mathbb{R}^m$ lies in $\mathbb{R}^m \setminus \partial M$ if and only if there exists $r > 0$ such that either $B(x; r) \subseteq M$ (so $x \in \operatorname{int}(M)$) or $B(x; r) \subseteq \mathbb{R}^m \setminus M$ (so $x \in \operatorname{ext}(M)$); moreover, $\operatorname{int}(M) \cap \operatorname{ext}(M) = \emptyset$. Therefore,
$$\mathbb{R}^m \setminus \partial M = \operatorname{int}(M) \sqcup \operatorname{ext}(M). \tag{1}$$
Define the subsets $A, B \subseteq [\alpha, \beta]$ by
$$A := \{t \in [\alpha, \beta] \mid \Gamma(t) \in \operatorname{int}(M)\}, \qquad B := \{t \in [\alpha, \beta] \mid \Gamma(t) \in \operatorname{ext}(M)\}. \tag{2}$$
Since $\Gamma([\alpha, \beta]) \subseteq \mathbb{R}^m \setminus \partial M$, steps 1 and 2 imply that $A \cap B = \emptyset$ and $A \cup B = [\alpha, \beta]$. Furthermore, $\Gamma(\alpha) = x_0 \in \operatorname{int}(M)$ gives $\alpha \in A$, and $\Gamma(\beta) = x_1 \in \operatorname{ext}(M)$ gives $\beta \in B$, so both $A$ and $B$ are non-empty.

Because $A$ is non-empty and bounded above by $\beta$, the supremum
$$s := \sup A \in [\alpha, \beta] \tag{3}$$
exists in $\mathbb{R}$. Since $A \cup B = [\alpha, \beta]$, either $s \in A$ or $s \in B$.

- **Case 1 ($s \in A$):** Then $\Gamma(s) \in \operatorname{int}(M)$. Because $\Gamma(\beta) = x_1 \in \operatorname{ext}(M)$ and $A \cap B = \emptyset$, $s \neq \beta$, so $s < \beta$. Because $\operatorname{int}(M)$ is open in $\mathbb{R}^m$, there exists $\varepsilon > 0$ such that $B(\Gamma(s); \varepsilon) \subseteq \operatorname{int}(M)$. By continuity of $\Gamma$ at $s$, there exists $\delta > 0$ such that for all $t \in [\alpha, \beta]$ with $|t - s| < \delta$, $\Gamma(t) \in B(\Gamma(s); \varepsilon) \subseteq \operatorname{int}(M)$, so $t \in A$. Choosing $t_1 := \min(\beta, s + \delta/2) > s$ gives $t_1 \in A$, contradicting $s = \sup A$ in step 3.
- **Case 2 ($s \in B$):** Then $\Gamma(s) \in \operatorname{ext}(M)$. Because $\Gamma(\alpha) = x_0 \in \operatorname{int}(M)$ and $A \cap B = \emptyset$, $s \neq \alpha$, so $s > \alpha$. Because $\operatorname{ext}(M)$ is open in $\mathbb{R}^m$, there exists $\varepsilon > 0$ such that $B(\Gamma(s); \varepsilon) \subseteq \operatorname{ext}(M)$. By continuity of $\Gamma$ at $s$, there exists $\delta > 0$ such that for all $t \in [\alpha, \beta]$ with $|t - s| < \delta$, $\Gamma(t) \in B(\Gamma(s); \varepsilon) \subseteq \operatorname{ext}(M)$, so $t \in B$ and hence $t \notin A$. Because $t \notin A$ for all $t \in (s - \delta, s] \cap [\alpha, \beta]$, every element of $A$ is bounded above by $\max(\alpha, s - \delta) < s$, contradicting $s = \sup A$ in step 3.

Both cases yield a contradiction. Hence $\Gamma([\alpha, \beta]) \cap \partial M \neq \emptyset$.

For the second assertion, let $r > 0$ and set $M := B(0; r) \subseteq \mathbb{R}^m$. By [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|the topological classification of Euclidean balls, exteriors, and spheres]], $B(0; r)$ is open, so $\operatorname{int}(M) = B(0; r)$, and $E(0; r) = \{x \in \mathbb{R}^m \mid d(0, x) > r\}$ is open and disjoint from $B(0; r)$, so $E(0; r) \subseteq \operatorname{ext}(M)$. Moreover, $\partial B(0; r) = S(0; r)$. Take $x_0 := 0 \in B(0; r) = \operatorname{int}(M)$ and $x_1 := (2r, 0, \dots, 0) \in E(0; r) \subseteq \operatorname{ext}(M)$. Both $x_0$ and $x_1$ belong to $\mathbb{R}^m \setminus S(0; r)$. By the boundary-crossing property just established, any continuous path $\Gamma : [0, 1] \to \mathbb{R}^m$ with $\Gamma(0) = x_0$ and $\Gamma(1) = x_1$ must intersect $S(0; r)$, so no continuous path in $\mathbb{R}^m \setminus S(0; r)$ can join $x_0$ to $x_1$. Therefore $\mathbb{R}^m \setminus S(0; r)$ is not path-connected (and hence not a domain).

$$\textbf{Q.E.D.}$$
