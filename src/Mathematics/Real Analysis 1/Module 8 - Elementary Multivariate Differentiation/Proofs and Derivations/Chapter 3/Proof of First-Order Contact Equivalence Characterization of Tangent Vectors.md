---
dg-publish: true
---
Let $m \in \mathbb{N}$ and fix a basepoint $x_0 \in \mathbb{R}^m$. Let $\mathcal{P}(x_0)$ denote the set of all mappings (paths) $\gamma : (-\delta_\gamma, \delta_\gamma) \to \mathbb{R}^m$ ($\delta_\gamma > 0$) satisfying $\gamma(0) = x_0$, and let $\mathcal{P}_1(x_0) \subseteq \mathcal{P}(x_0)$ denote the subset of paths that are differentiable at $t = 0$. Equip $\mathbb{R}^m$ with the [[Chapter 1 - The Linear Structure on R^m|Euclidean norm]] $\|\cdot\|_2$ and induced [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean metric]] $d(u, v) = \|u - v\|_2$.

For any two paths $\gamma_1 : (-\delta_1, \delta_1) \to \mathbb{R}^m$ and $\gamma_2 : (-\delta_2, \delta_2) \to \mathbb{R}^m$ in $\mathcal{P}(x_0)$, set $\delta_{12} := \min(\delta_1, \delta_2) > 0$. Over the [[Chapter 2 - Limits and Continuity of Functions of Several Variables|punctured neighborhood filter base]] $\mathcal{B}_{(-\delta_{12}, \delta_{12})}(0) := \{(-\delta, \delta) \setminus \{0\} \mid 0 < \delta \le \delta_{12}\}$ (written $t \to 0$), the relation $\gamma_1 \sim \gamma_2$ holds if and only if $d\bigl(\gamma_1(t), \gamma_2(t)\bigr) = o(t)$ as $t \to 0$; by the [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]], this is equivalent both to the $\varepsilon$-condition
$$
\begin{gather}
\forall \varepsilon > 0 \;\exists \delta \in (0, \delta_{12}] \;\forall t \in (-\delta, \delta) \setminus \{0\} \quad \Bigl( d\bigl(\gamma_1(t), \gamma_2(t)\bigr) \le \varepsilon\,|t| \Bigr) \tag{1}
\end{gather}
$$
and to $\lim_{t \to 0} \frac{d(\gamma_1(t), \gamma_2(t))}{|t|} = 0$.

---
# Proposition 1
To confirm that $\sim$ is an [[Chapter 3 - Cartesian Products and Relations|equivalence relation]] on $\mathcal{P}(x_0)$, verify the three defining axioms directly via the [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|metric axioms]] and step 1:

1. **Reflexivity:** For any $\gamma \in \mathcal{P}(x_0)$, the identity of indiscernibles gives $d\bigl(\gamma(t), \gamma(t)\bigr) = 0 \le \varepsilon\,|t|$ for every $\varepsilon > 0$ and every $t \in (-\delta_\gamma, \delta_\gamma) \setminus \{0\}$, so $\gamma \sim \gamma$.
2. **Symmetry:** If $\gamma_1, \gamma_2 \in \mathcal{P}(x_0)$ satisfy $\gamma_1 \sim \gamma_2$, metric symmetry gives $d\bigl(\gamma_2(t), \gamma_1(t)\bigr) = d\bigl(\gamma_1(t), \gamma_2(t)\bigr)$ on $(-\delta_{12}, \delta_{12})$, so step 1 for $(\gamma_1, \gamma_2)$ yields step 1 for $(\gamma_2, \gamma_1)$, giving $\gamma_2 \sim \gamma_1$.
3. **Transitivity:** Suppose $\gamma_1 \sim \gamma_2$ and $\gamma_2 \sim \gamma_3$ in $\mathcal{P}(x_0)$ with respective domain half-widths $\delta_1, \delta_2, \delta_3 > 0$. Let $\varepsilon > 0$ be arbitrary. Applying step 1 with tolerance $\varepsilon / 2 > 0$ provides $\eta_1 \in (0, \min(\delta_1, \delta_2)]$ and $\eta_2 \in (0, \min(\delta_2, \delta_3)]$ such that $d\bigl(\gamma_1(t), \gamma_2(t)\bigr) \le \frac{\varepsilon}{2}|t|$ on $(-\eta_1, \eta_1) \setminus \{0\}$ and $d\bigl(\gamma_2(t), \gamma_3(t)\bigr) \le \frac{\varepsilon}{2}|t|$ on $(-\eta_2, \eta_2) \setminus \{0\}$. Setting $\eta := \min(\eta_1, \eta_2) \in (0, \min(\delta_1, \delta_3)]$, the metric triangle inequality ensures that for every $t \in (-\eta, \eta) \setminus \{0\}$:
   $$
   \begin{gather}
   d\bigl(\gamma_1(t), \gamma_3(t)\bigr) \le d\bigl(\gamma_1(t), \gamma_2(t)\bigr) + d\bigl(\gamma_2(t), \gamma_3(t)\bigr) \le \frac{\varepsilon}{2}|t| + \frac{\varepsilon}{2}|t| = \varepsilon\,|t|. \tag{2}
   \end{gather}
   $$
   Step 2 verifies step 1 for $(\gamma_1, \gamma_3)$, proving $\gamma_1 \sim \gamma_3$.

Because $\mathcal{P}_1(x_0) \subseteq \mathcal{P}(x_0)$, restricting a reflexive, symmetric, and transitive relation to $\mathcal{P}_1(x_0)$ yields an equivalence relation on $\mathcal{P}_1(x_0)$. By the [[Proof of the Fundamental Theorem of Equivalence Relations|Fundamental Theorem of Equivalence Relations]], the quotient set $\mathcal{P}_1(x_0)/{\sim} := \{[\gamma] \mid \gamma \in \mathcal{P}_1(x_0)\}$ partitions $\mathcal{P}_1(x_0)$ into non-empty pairwise disjoint contact classes.

---
# Proposition 2
Let $\gamma = (\gamma^1, \dots, \gamma^m) \in \mathcal{P}_1(x_0)$ be arbitrary. Because $0 \in \operatorname{int}\bigl((-\delta_\gamma, \delta_\gamma)\bigr)$ and $\gamma$ is differentiable at $0$, the [[Proof of the Coordinatewise Characterization of Differentiability in R^n|coordinatewise characterization of differentiability]] and the [[Proof of the Equivalence of Differentiability and Derivative Existence|equivalence of differentiability and derivative existence]] guarantee that every component derivative $(\gamma^i)'(0) \in \mathbb{R}$ ($i \in \{1, \dots, m\}$) exists, that the velocity vector $\gamma'(0) := \bigl((\gamma^1)'(0), \dots, (\gamma^m)'(0)\bigr) \in T_{x_0}\mathbb{R}^m$ (under $T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m$) determines the unique differential $d\gamma(0)t = t\,\gamma'(0)$, and that:
$$
\begin{gather}
\gamma(t) = x_0 + \gamma'(0)t + \alpha_\gamma(t) \qquad \text{for all } t \in (-\delta_\gamma, \delta_\gamma), \tag{3}
\end{gather}
$$
with $\alpha_\gamma(t) = o(t)$ as $t \to 0$.

Now consider any two paths $\gamma_1, \gamma_2 \in \mathcal{P}_1(x_0)$ on their common domain $(-\delta_{12}, \delta_{12})$ ($\delta_{12} := \min(\delta_1, \delta_2) > 0$). Subtracting step 3 for $\gamma_2$ from step 3 for $\gamma_1$ gives:
$$
\begin{gather}
\gamma_1(t) - \gamma_2(t) = \bigl(\gamma_1'(0) - \gamma_2'(0)\bigr)t + \bigl(\alpha_1(t) - \alpha_2(t)\bigr) \qquad \text{for all } t \in (-\delta_{12}, \delta_{12}), \tag{4}
\end{gather}
$$
where $\alpha_1 := \alpha_{\gamma_1}$ and $\alpha_2 := \alpha_{\gamma_2}$ satisfy $\alpha_1(t) = o(t)$ and $\alpha_2(t) = o(t)$ as $t \to 0$.
- **Backward Direction:** If $\gamma_1'(0) = \gamma_2'(0)$, step 4 and the triangle inequality give $d\bigl(\gamma_1(t), \gamma_2(t)\bigr) = \|\alpha_1(t) - \alpha_2(t)\|_2 \le \|\alpha_1(t)\|_2 + \|\alpha_2(t)\|_2$. Given $\varepsilon > 0$, choosing $\delta \in (0, \delta_{12}]$ such that $\|\alpha_j(t)\|_2 \le \frac{\varepsilon}{2}|t|$ for both $j \in \{1, 2\}$ on $(-\delta, \delta) \setminus \{0\}$ yields $d\bigl(\gamma_1(t), \gamma_2(t)\bigr) \le \varepsilon\,|t|$, proving $\gamma_1 \sim \gamma_2$.
- **Forward Direction:** Conversely, suppose $\gamma_1 \sim \gamma_2$. Rearranging step 4 into $\bigl(\gamma_1'(0) - \gamma_2'(0)\bigr)t = \bigl(\gamma_1(t) - \gamma_2(t)\bigr) - \bigl(\alpha_1(t) - \alpha_2(t)\bigr)$ and applying the triangle inequality for $\|\cdot\|_2$ yields, for every $t \in (-\delta_{12}, \delta_{12}) \setminus \{0\}$:
  $$
  \begin{gather}
  0 \le \bigl\|\gamma_1'(0) - \gamma_2'(0)\bigr\|_2 = \frac{\bigl\|\bigl(\gamma_1'(0) - \gamma_2'(0)\bigr)t\bigr\|_2}{|t|} \le \frac{d\bigl(\gamma_1(t), \gamma_2(t)\bigr)}{|t|} + \frac{\|\alpha_1(t)\|_2}{|t|} + \frac{\|\alpha_2(t)\|_2}{|t|}. \tag{5}
  \end{gather}
  $$
  Because $\gamma_1 \sim \gamma_2$ and $\alpha_1, \alpha_2 = o(t)$, each quotient on the right-hand side of step 5 converges to $0$ as $t \to 0$. By the [[Proof of Passage to Limit and Inequalities|Squeeze Theorem]] and [[Proof of Arithmetic Operations on Limits|arithmetic operations on limits]], step 5 forces $\|\gamma_1'(0) - \gamma_2'(0)\|_2 = 0$, whence positive definiteness of $\|\cdot\|_2$ gives $\gamma_1'(0) = \gamma_2'(0)$.

Define $\Phi : \mathcal{P}_1(x_0)/{\sim} \to T_{x_0}\mathbb{R}^m$ by $\Phi([\gamma]) := \gamma'(0)$. By the equivalence $\gamma_1 \sim \gamma_2 \iff \gamma_1'(0) = \gamma_2'(0)$ established above and the [[Proof of the Fundamental Theorem of Equivalence Relations|Fundamental Theorem of Equivalence Relations]], $[\gamma_1] = [\gamma_2] \iff \gamma_1 \sim \gamma_2 \iff \Phi([\gamma_1]) = \Phi([\gamma_2])$, which simultaneously proves that $\Phi$ is well-defined (independent of class representative) and injective. For surjectivity, given any $v \in T_{x_0}\mathbb{R}^m$, the straight-line path $\gamma_v : (-1, 1) \to \mathbb{R}^m$ defined by $\gamma_v(t) := x_0 + t v$ satisfies $\gamma_v(0) = x_0$ and $\gamma_v(t) - \gamma_v(0) = t v + 0$, so $\gamma_v \in \mathcal{P}_1(x_0)$ with $\gamma_v'(0) = v$ and $\Phi([\gamma_v]) = v$. Hence $\Phi$ is a bijection.

---
# Proposition 3
For any $\gamma_1, \gamma_2 \in \mathcal{P}_1(x_0)$ defined on $(-\delta_1, \delta_1)$ and $(-\delta_2, \delta_2)$ and any $\lambda \in \mathbb{R}$, set $\delta_{12} := \min(\delta_1, \delta_2) > 0$ and define the path operations:
$$
\begin{gather}
(\gamma_1 \oplus \gamma_2)(t) := \gamma_1(t) + \gamma_2(t) - x_0 \quad (|t| < \delta_{12}), \qquad (S_\lambda \gamma_1)(t) := \gamma_1(\lambda t) \quad (|t| < \tilde{\delta}), \qquad (\tilde{S}_\lambda \gamma_1)(t) := x_0 + \lambda\bigl(\gamma_1(t) - x_0\bigr) \quad (|t| < \delta_1), \tag{6}
\end{gather}
$$
where $\tilde{\delta} := 1$ if $\lambda = 0$ and $\tilde{\delta} := \delta_1 / |\lambda| > 0$ if $\lambda \neq 0$. Each path in step 6 evaluates to $x_0$ at $t = 0$. Expanding via step 3 yields:
$$
\begin{gather}
(\gamma_1 \oplus \gamma_2)(t) - x_0 = \bigl(\gamma_1'(0) + \gamma_2'(0)\bigr)t + \bigl(\alpha_1(t) + \alpha_2(t)\bigr), \qquad (\tilde{S}_\lambda \gamma_1)(t) - x_0 = \bigl(\lambda \gamma_1'(0)\bigr)t + \lambda \alpha_1(t). \tag{7}
\end{gather}
$$
Because $\alpha_1(t) + \alpha_2(t) = o(t)$ and $\lambda \alpha_1(t) = o(t)$ as $t \to 0$, step 7 proves that $\gamma_1 \oplus \gamma_2, \tilde{S}_\lambda \gamma_1 \in \mathcal{P}_1(x_0)$ with $(\gamma_1 \oplus \gamma_2)'(0) = \gamma_1'(0) + \gamma_2'(0)$ and $(\tilde{S}_\lambda \gamma_1)'(0) = \lambda \gamma_1'(0)$. For $S_\lambda \gamma_1$, if $\lambda = 0$ then $(S_0 \gamma_1)(t) = x_0$ identically on $(-1, 1)$, so $S_0 \gamma_1 \in \mathcal{P}_1(x_0)$ with $(S_0 \gamma_1)'(0) = 0 = 0 \cdot \gamma_1'(0)$; if $\lambda \neq 0$, applying the [[Proof of The Chain Rule|chain rule]] componentwise (or the [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|chain rule for mappings between Euclidean spaces]]) to $t \mapsto \gamma_1(\lambda t)$ gives $S_\lambda \gamma_1 \in \mathcal{P}_1(x_0)$ with $(S_\lambda \gamma_1)'(0) = \lambda \gamma_1'(0)$. By Part 2, $S_\lambda \gamma_1 \sim \tilde{S}_\lambda \gamma_1$ for every $\lambda \in \mathbb{R}$.

To verify representative independence directly, let $\gamma_1 \sim \hat{\gamma}_1$ and $\gamma_2 \sim \hat{\gamma}_2$ in $\mathcal{P}_1(x_0)$. On a common open interval around $0$, the triangle inequality gives:
$$
\begin{gather}
d\bigl((\gamma_1 \oplus \gamma_2)(t),\, (\hat{\gamma}_1 \oplus \hat{\gamma}_2)(t)\bigr) \le d\bigl(\gamma_1(t), \hat{\gamma}_1(t)\bigr) + d\bigl(\gamma_2(t), \hat{\gamma}_2(t)\bigr) = o(t), \tag{8}
\end{gather}
$$
so $\gamma_1 \oplus \gamma_2 \sim \hat{\gamma}_1 \oplus \hat{\gamma}_2$. Likewise, $d\bigl((\tilde{S}_\lambda \gamma_1)(t), (\tilde{S}_\lambda \hat{\gamma}_1)(t)\bigr) = |\lambda|\,d\bigl(\gamma_1(t), \hat{\gamma}_1(t)\bigr) = o(t)$, and since $S_\lambda \gamma_1 \sim \tilde{S}_\lambda \gamma_1$ and $S_\lambda \hat{\gamma}_1 \sim \tilde{S}_\lambda \hat{\gamma}_1$, transitivity (Part 1) gives $S_\lambda \gamma_1 \sim S_\lambda \hat{\gamma}_1$. Hence the operations $[\gamma_1] + [\gamma_2] := [\gamma_1 \oplus \gamma_2]$ and $\lambda \cdot [\gamma_1] := [S_\lambda \gamma_1] = [\tilde{S}_\lambda \gamma_1]$ are well-defined on $\mathcal{P}_1(x_0)/{\sim}$.

By step 7 and the definition of $\Phi$, for all $[\gamma_1], [\gamma_2] \in \mathcal{P}_1(x_0)/{\sim}$ and $\lambda \in \mathbb{R}$:
$$
\begin{gather}
\Phi\bigl([\gamma_1] + [\gamma_2]\bigr) = (\gamma_1 \oplus \gamma_2)'(0) = \gamma_1'(0) + \gamma_2'(0) = \Phi([\gamma_1]) + \Phi([\gamma_2]), \qquad \Phi\bigl(\lambda \cdot [\gamma_1]\bigr) = (S_\lambda \gamma_1)'(0) = \lambda \gamma_1'(0) = \lambda\,\Phi([\gamma_1]). \tag{9}
\end{gather}
$$
Because $\Phi$ is a bijection onto the [[Chapter 2 - The Differential of a Function of Several Variables|real vector space]] $T_{x_0}\mathbb{R}^m$ obeying step 9, every vector-space axiom holds on $\mathcal{P}_1(x_0)/{\sim}$ by applying $\Phi$, invoking the axiom in $T_{x_0}\mathbb{R}^m$, and applying $\Phi^{-1}$ (with additive identity $[t \mapsto x_0]$ and additive inverse $[t \mapsto 2x_0 - \gamma(t)]$). Thus $\mathcal{P}_1(x_0)/{\sim}$ is a real vector space and $\Phi : \mathcal{P}_1(x_0)/{\sim} \to T_{x_0}\mathbb{R}^m$ is a [[Chapter 4 - Invertibility and Isomorphisms|real vector-space isomorphism]].

---
# Proposition 4
First, let $T : \mathbb{R}^m \to \mathbb{R}^m$ be any invertible affine change of coordinates $T(x) := A(x - x_0) + y_0$, where $A \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^m)$ is an invertible linear map and $y_0 := T(x_0) \in \mathbb{R}^m$. Under $T$, any $\gamma \in \mathcal{P}(x_0)$ maps to $T \circ \gamma \in \mathcal{P}(y_0)$. Defining $\|u\|_A := \|A u\|_2$ yields a norm on $\mathbb{R}^m$ (positive definiteness holds because $A$ is injective, while homogeneity and the triangle inequality follow from linearity of $A$). By the [[Proof of the Equivalence of All Norms on R^m|equivalence of all norms on $\mathbb{R}^m$]], the asymptotic order condition $o(t)$ is invariant across all norms on $\mathbb{R}^m$, so for all $\gamma_1, \gamma_2 \in \mathcal{P}(x_0)$:
$$
\begin{gather}
d\bigl((T \circ \gamma_1)(t), (T \circ \gamma_2)(t)\bigr) = \|\gamma_1(t) - \gamma_2(t)\|_A = o(t) \iff d\bigl(\gamma_1(t), \gamma_2(t)\bigr) = \|\gamma_1(t) - \gamma_2(t)\|_2 = o(t), \tag{10}
\end{gather}
$$
proving invariance of $\sim$ under $T$ (and under any change of norm induced by linear coordinate changes). Moreover, for $\gamma_1, \gamma_2 \in \mathcal{P}_1(x_0)$ and $\lambda \in \mathbb{R}$, linearity of $A$ preserves the path operations of step 6 identically:
$$
\begin{gather}
T\bigl(\gamma_1(t) + \gamma_2(t) - x_0\bigr) = (T \circ \gamma_1)(t) + (T \circ \gamma_2)(t) - y_0, \qquad T\bigl(x_0 + \lambda(\gamma_1(t) - x_0)\bigr) = y_0 + \lambda\bigl((T \circ \gamma_1)(t) - y_0\bigr), \tag{11}
\end{gather}
$$
along with $T\bigl(\gamma_1(\lambda t)\bigr) = (T \circ \gamma_1)(\lambda t)$. Hence $T$ preserves both $\sim$ and the induced vector-space structure on contact classes.

Now let $\varphi : U(x_0) \to V(y_0)$ be a bijection between open neighborhoods $U(x_0) \subseteq \mathbb{R}^m$ of $x_0$ and $V(y_0) \subseteq \mathbb{R}^m$ of $y_0 := \varphi(x_0)$ such that $\varphi$ is differentiable at $x_0$ with invertible differential $d\varphi(x_0) : T_{x_0}\mathbb{R}^m \to T_{y_0}\mathbb{R}^m$ and $\varphi^{-1} : V(y_0) \to U(x_0)$ is continuous at $y_0$. For any $\gamma \in \mathcal{P}_1(x_0)$, [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability of $\gamma$ at $0$ implies continuity of $\gamma$ at $0$]]. Because $U(x_0)$ is open around $x_0 = \gamma(0)$, there exists $\tilde{\delta}_\gamma \in (0, \delta_\gamma]$ such that $\gamma\bigl((-\tilde{\delta}_\gamma, \tilde{\delta}_\gamma)\bigr) \subseteq U(x_0)$. Note that restricting $\gamma$ to $(-\tilde{\delta}_\gamma, \tilde{\delta}_\gamma)$ leaves its behavior as $t \to 0$ unchanged and hence remains in $[\gamma]$. On $(-\tilde{\delta}_\gamma, \tilde{\delta}_\gamma)$, the composite path $\varphi \circ \gamma : (-\tilde{\delta}_\gamma, \tilde{\delta}_\gamma) \to V(y_0) \subseteq \mathbb{R}^m$ satisfies $(\varphi \circ \gamma)(0) = y_0$; because $0 \in \operatorname{int}\bigl((-\tilde{\delta}_\gamma, \tilde{\delta}_\gamma)\bigr)$ and $\gamma(0) = x_0 \in \operatorname{int}\bigl(U(x_0)\bigr)$, the [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|chain rule for mappings between Euclidean spaces]] establishes that $\varphi \circ \gamma$ is differentiable at $0$ with:
$$
\begin{gather}
(\varphi \circ \gamma)'(0) = d\varphi(x_0)\,\gamma'(0) \in T_{y_0}\mathbb{R}^m, \tag{12}
\end{gather}
$$
so $\varphi \circ \gamma \in \mathcal{P}_1(y_0)$.

If $\gamma_1 \sim \gamma_2$ in $\mathcal{P}_1(x_0)$, Part 2 gives $\gamma_1'(0) = \gamma_2'(0)$, so step 12 yields $(\varphi \circ \gamma_1)'(0) = d\varphi(x_0)\gamma_1'(0) = d\varphi(x_0)\gamma_2'(0) = (\varphi \circ \gamma_2)'(0)$, whence $\varphi \circ \gamma_1 \sim \varphi \circ \gamma_2$ in $\mathcal{P}_1(y_0)$ by Part 2. Thus the pushforward $\varphi_* : \mathcal{P}_1(x_0)/{\sim} \to \mathcal{P}_1(y_0)/{\sim}$, $\varphi_*([\gamma]) := [\varphi \circ \gamma]$, is well-defined (and independent of the chosen subinterval $(-\tilde{\delta}_\gamma, \tilde{\delta}_\gamma)$), and step 12 expresses the intertwining relation (writing $\Phi$ for the respective bijections of Part 2 at $x_0$ and $y_0$):
$$
\begin{gather}
\Phi\bigl(\varphi_*([\gamma])\bigr) = (\varphi \circ \gamma)'(0) = d\varphi(x_0)\,\Phi([\gamma]) \qquad \text{for all } [\gamma] \in \mathcal{P}_1(x_0)/{\sim}. \tag{13}
\end{gather}
$$
By the [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces|derivative of an inverse mapping]], $\varphi^{-1} : V(y_0) \to U(x_0)$ is differentiable at $y_0$ with invertible differential $d(\varphi^{-1})(y_0) = [d\varphi(x_0)]^{-1}$ (and continuous inverse $\varphi$ at $x_0$). Applying the identical construction to $\varphi^{-1}$ defines the pushforward $(\varphi^{-1})_* : \mathcal{P}_1(y_0)/{\sim} \to \mathcal{P}_1(x_0)/{\sim}$ obeying $\Phi\bigl((\varphi^{-1})_*([\eta])\bigr) = [d\varphi(x_0)]^{-1}\Phi([\eta])$. Together with step 13 and bijectivity of $\Phi$ (Part 2), this yields $(\varphi^{-1})_* \circ \varphi_* = I_{\mathcal{P}_1(x_0)/{\sim}}$ and $\varphi_* \circ (\varphi^{-1})_* = I_{\mathcal{P}_1(y_0)/{\sim}}$, so $\varphi_*$ is a bijection. Finally, for all $[\gamma_1], [\gamma_2] \in \mathcal{P}_1(x_0)/{\sim}$ and $\lambda_1, \lambda_2 \in \mathbb{R}$, step 9, step 13, and linearity of $d\varphi(x_0)$ give:
$$
\begin{align}
\Phi\bigl(\varphi_*(\lambda_1[\gamma_1] + \lambda_2[\gamma_2])\bigr) &= d\varphi(x_0)\bigl(\lambda_1\Phi([\gamma_1]) + \lambda_2\Phi([\gamma_2])\bigr) \nonumber \\[2mm]
&= \lambda_1 d\varphi(x_0)\Phi([\gamma_1]) + \lambda_2 d\varphi(x_0)\Phi([\gamma_2]) = \Phi\bigl(\lambda_1\varphi_*([\gamma_1]) + \lambda_2\varphi_*([\gamma_2])\bigr). \tag{14}
\end{align}
$$
Injectivity of $\Phi$ in step 14 proves $\varphi_*(\lambda_1[\gamma_1] + \lambda_2[\gamma_2]) = \lambda_1\varphi_*([\gamma_1]) + \lambda_2\varphi_*([\gamma_2])$, establishing that $\varphi_*$ is a [[Chapter 4 - Invertibility and Isomorphisms|linear isomorphism]].
$$\textbf{Q.E.D.}$$