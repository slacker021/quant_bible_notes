---
dg-publish: true
---
Let $m, n \in \mathbb{N}$ with $m, n \ge 1$, and denote by $d$ the Euclidean metric on both $\mathbb{R}^m$ and $\mathbb{R}^n$.

---
# Proposition 1
Let $E \subseteq \mathbb{R}^m$ be path-connected and let $f : E \to \mathbb{R}^n$ be continuous on $E$. Because $E$ is non-empty, $f(E)$ is non-empty. Let $y_0, y_1 \in f(E)$ be arbitrary. By definition of the image, there exist $x_0, x_1 \in E$ such that $f(x_0) = y_0$ and $f(x_1) = y_1$. Since $E$ is path-connected, there exists a continuous path $\Gamma : [0, 1] \to E$ satisfying $\Gamma(0) = x_0$ and $\Gamma(1) = x_1$. Define $\widetilde{\Gamma} : [0, 1] \to f(E)$ by
$$\widetilde{\Gamma}(t) := (f \circ \Gamma)(t) = f(\Gamma(t)), \qquad t \in [0, 1]. \tag{1}$$
By [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of compositions]], $\widetilde{\Gamma}$ is continuous on $[0, 1]$. Moreover, $\widetilde{\Gamma}([0, 1]) \subseteq f(E)$ and
$$\widetilde{\Gamma}(0) = f(\Gamma(0)) = f(x_0) = y_0, \qquad \widetilde{\Gamma}(1) = f(\Gamma(1)) = f(x_1) = y_1. \tag{2}$$
Steps 1 and 2 show that $f(E)$ is path-connected in $\mathbb{R}^n$.

---
# Proposition 2
Let $\{E_\alpha\}_{\alpha \in A}$ be a family of path-connected subsets of $\mathbb{R}^m$ with $\bigcap_{\alpha \in A} E_\alpha \neq \emptyset$. Fix a common point $p \in \bigcap_{\alpha \in A} E_\alpha$, and set $E := \bigcup_{\alpha \in A} E_\alpha$, which is non-empty because $p \in E$. Let $x_0, x_1 \in E$ be arbitrary. There exist indices $\alpha_0, \alpha_1 \in A$ such that $x_0 \in E_{\alpha_0}$ and $x_1 \in E_{\alpha_1}$. Because $E_{\alpha_0}$ and $E_{\alpha_1}$ are path-connected and $p \in E_{\alpha_0} \cap E_{\alpha_1}$, there exist continuous paths $\Gamma_0 : [0, 1] \to E_{\alpha_0}$ and $\Gamma_1 : [0, 1] \to E_{\alpha_1}$ such that
$$\Gamma_0(0) = x_0, \quad \Gamma_0(1) = p, \qquad \Gamma_1(0) = p, \quad \Gamma_1(1) = x_1. \tag{3}$$
Define the concatenated mapping $\Gamma : [0, 1] \to E$ by
$$\Gamma(t) := \begin{cases} \Gamma_0(2t), & t \in [0, 1/2], \\ \Gamma_1(2t - 1), & t \in [1/2, 1]. \end{cases} \tag{4}$$
By step 3, $\Gamma_0(2 \cdot \tfrac{1}{2}) = \Gamma_0(1) = p = \Gamma_1(0) = \Gamma_1(2 \cdot \tfrac{1}{2} - 1)$, so $\Gamma$ is well-defined at $t = 1/2$, with $\Gamma(0) = x_0$, $\Gamma(1) = x_1$, and $\Gamma([0, 1]) \subseteq E_{\alpha_0} \cup E_{\alpha_1} \subseteq E$.

It remains to verify that $\Gamma$ is continuous on $[0, 1]$. For any $t_0 \in [0, 1/2)$, $\Gamma$ agrees with $t \mapsto \Gamma_0(2t)$ on the open-in-$[0, 1]$ neighborhood $[0, 1/2)$, so $\Gamma$ is continuous at $t_0$ as a composition of continuous maps. Symmetrically, for any $t_0 \in (1/2, 1]$, $\Gamma$ agrees with $t \mapsto \Gamma_1(2t - 1)$ on $(1/2, 1]$ and is continuous at $t_0$. At $t_0 = 1/2$, let $\varepsilon > 0$ be arbitrary. Since $\Gamma_0$ is continuous at $1$ and $\Gamma_1$ is continuous at $0$ with $\Gamma_0(1) = \Gamma_1(0) = p$, there exist $\eta_0, \eta_1 > 0$ such that
$$s \in [0, 1], \; |s - 1| < \eta_0 \implies d(\Gamma_0(s), p) < \varepsilon, \qquad s \in [0, 1], \; |s - 0| < \eta_1 \implies d(\Gamma_1(s), p) < \varepsilon. \tag{5}$$
Set $\delta := \frac{1}{2} \min(\eta_0, \eta_1) > 0$. For any $t \in [0, 1]$ with $|t - 1/2| < \delta$:
- If $t \le 1/2$, then $2t \in [0, 1]$ and $|2t - 1| = 2|t - 1/2| < 2\delta \le \eta_0$, so $d(\Gamma(t), \Gamma(1/2)) = d(\Gamma_0(2t), p) < \varepsilon$ by steps 4 and 5.
- If $t > 1/2$, then $2t - 1 \in (0, 1]$ and $|(2t - 1) - 0| = 2|t - 1/2| < 2\delta \le \eta_1$, so $d(\Gamma(t), \Gamma(1/2)) = d(\Gamma_1(2t - 1), p) < \varepsilon$ by steps 4 and 5.

Thus $\Gamma$ is continuous at $t = 1/2$ as well, hence continuous on $[0, 1]$. Therefore $E = \bigcup_{\alpha \in A} E_\alpha$ is path-connected in $\mathbb{R}^m$.
$$\textbf{Q.E.D.}$$
