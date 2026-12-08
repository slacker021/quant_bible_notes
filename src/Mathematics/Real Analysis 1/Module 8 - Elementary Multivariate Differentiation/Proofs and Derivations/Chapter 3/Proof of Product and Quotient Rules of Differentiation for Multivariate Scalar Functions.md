---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a non-empty subset, and let $x \in E \cap E'$ be a limit point of $E$. Let $f, g : E \to \mathbb{R}$ be real-valued functions differentiable at $x$ with differentials $L_f(x), L_g(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard]] [[Chapter 1 - The Linear Structure on R^m|Euclidean norm]] $\|\cdot\|_2$. Because $x \in E'$ is a limit point of $E$, the punctured displacement family $\mathcal{B}_{E - x}(0) := \{(E - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ is a [[Chapter 2 - Limits and Continuity of Functions of Several Variables|filter base]] in $E - x := \{h \in \mathbb{R}^m \mid x + h \in E\}$.

Denote the pointwise increments for $h \in E - x$ by $\Delta f(x; h) := f(x + h) - f(x)$ and $\Delta g(x; h) := g(x + h) - g(x)$. By [[Chapter 2 - The Differential of a Function of Several Variables|differentiability of $f$ and $g$ at $x$]], there exist remainders $\alpha_f(x; \cdot), \alpha_g(x; \cdot) : E - x \to \mathbb{R}$ such that:
$$
\begin{gather}
\Delta f(x; h) = L_f(x)h + \alpha_f(x; h), \qquad \Delta g(x; h) = L_g(x)h + \alpha_g(x; h) \qquad (h \in E - x), \tag{1}
\end{gather}
$$
where $\alpha_f(x; h) = o(\|h\|_2)$ and $\alpha_g(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. By [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|boundedness of linear maps on $\mathbb{R}^m$]], the operator norms $\|L_f(x)\|_{\mathrm{op}}, \|L_g(x)\|_{\mathrm{op}} \ge 0$ exist and satisfy $|L_f(x)h| \le \|L_f(x)\|_{\mathrm{op}}\,\|h\|_2$ and $|L_g(x)h| \le \|L_g(x)\|_{\mathrm{op}}\,\|h\|_2$ for all $h \in \mathbb{R}^m$. Applying the [[Chapter 1 - The Linear Structure on R^m|$\varepsilon$-formulation of vector little-$o$]] with tolerance $1 > 0$ yields radii $\delta_1, \delta_2 > 0$ such that $|\alpha_f(x; h)| \le \|h\|_2$ on $(E - x) \cap \mathring{B}(0; \delta_1)$ and $|\alpha_g(x; h)| \le \|h\|_2$ on $(E - x) \cap \mathring{B}(0; \delta_2)$. Setting $\delta_* := \min(\delta_1, \delta_2) > 0$, $C_f := \|L_f(x)\|_{\mathrm{op}} + 1 \ge 1$, and $C_g := \|L_g(x)\|_{\mathrm{op}} + 1 \ge 1$, the triangle inequality on step 1 yields, for every $h \in (E - x) \cap \mathring{B}(0; \delta_*)$:
$$
\begin{gather}
|\Delta f(x; h)| \le C_f \|h\|_2, \qquad |\Delta g(x; h)| \le C_g \|h\|_2. \tag{2}
\end{gather}
$$

---
# Part 1
Because $\mathcal{L}(\mathbb{R}^m, \mathbb{R})$ is a [[Proof of Vector Space Structure of the Space of Linear Maps|real vector space]], the linear functional
$$
\begin{gather}
L_\cdot(x) := g(x)L_f(x) + f(x)L_g(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}) \tag{3}
\end{gather}
$$
is well-defined. For every $h \in E - x$, writing $f(x + h) = f(x) + \Delta f(x; h)$ and $g(x + h) = g(x) + \Delta g(x; h)$ and substituting step 1 produces:
$$
\begin{align}
(f \cdot g)(x + h) - (f \cdot g)(x) &= \bigl(f(x) + \Delta f(x; h)\bigr)\bigl(g(x) + \Delta g(x; h)\bigr) - f(x)g(x) \nonumber \\[2mm]
&= g(x)\,\Delta f(x; h) + f(x)\,\Delta g(x; h) + \Delta f(x; h)\,\Delta g(x; h) \nonumber \\[2mm]
&= \bigl(g(x)L_f(x) + f(x)L_g(x)\bigr)h + R_1(x; h), \tag{4}
\end{align}
$$
where $R_1(x; h) := g(x)\alpha_f(x; h) + f(x)\alpha_g(x; h) + \Delta f(x; h)\,\Delta g(x; h)$.

To prove $R_1(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$, let $\varepsilon > 0$ be arbitrary. Because $\alpha_f(x; h) = o(\|h\|_2)$ and $\alpha_g(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$, there exist radii $\delta_f, \delta_g > 0$ such that:
$$
\begin{gather}
|\alpha_f(x; h)| \le \frac{\varepsilon}{3(|g(x)| + 1)}\,\|h\|_2 \quad \text{on } (E - x) \cap \mathring{B}(0; \delta_f), \qquad |\alpha_g(x; h)| \le \frac{\varepsilon}{3(|f(x)| + 1)}\,\|h\|_2 \quad \text{on } (E - x) \cap \mathring{B}(0; \delta_g). \tag{5}
\end{gather}
$$
Define $\delta := \min\!\left(\delta_*, \delta_f, \delta_g, \frac{\varepsilon}{3 C_f C_g}\right) > 0$. For every $h \in (E - x) \cap \mathring{B}(0; \delta)$, step 2 gives $|\Delta f(x; h)\,\Delta g(x; h)| \le C_f C_g \|h\|_2^2 < \frac{\varepsilon}{3}\|h\|_2$ (since $0 < \|h\|_2 < \frac{\varepsilon}{3 C_f C_g}$). Combining this estimate with step 5 and the triangle inequality in $\mathbb{R}$ gives:
$$
\begin{align}
|R_1(x; h)| &\le |g(x)|\,|\alpha_f(x; h)| + |f(x)|\,|\alpha_g(x; h)| + |\Delta f(x; h)\,\Delta g(x; h)| \nonumber \\[2mm]
&< \frac{|g(x)|}{|g(x)| + 1}\,\frac{\varepsilon}{3}\,\|h\|_2 + \frac{|f(x)|}{|f(x)| + 1}\,\frac{\varepsilon}{3}\,\|h\|_2 + \frac{\varepsilon}{3}\,\|h\|_2 \le \varepsilon\,\|h\|_2. \tag{6}
\end{align}
$$
Hence $R_1(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$, which together with step 3 and step 4 proves that $f \cdot g : E \to \mathbb{R}$ is differentiable at $x$ with differential $g(x)L_f(x) + f(x)L_g(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$. Whenever $x \in \operatorname{int}(E)$, [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness of the multivariate differential]] and [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|its partial derivative representation]] guarantee uniqueness of the differentials $df(x)$, $dg(x)$, and $d(f \cdot g)(x)$, yielding:
$$
\begin{gather}
d(f \cdot g)(x) = g(x)\,df(x) + f(x)\,dg(x), \qquad (f \cdot g)'(x) = g(x)f'(x) + f(x)g'(x). \tag{7}
\end{gather}
$$

---
# Part 2
Assume additionally that $g(x) \neq 0$, and let $E_0 := \{y \in E \mid g(y) \neq 0\} = E \setminus g^{-1}(\{0\})$. Because $g$ is differentiable at $x$, [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability implies continuity]] ensures that $g$ is continuous at $x$. Applying [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation for continuous mappings]] to $g$ at $x$ provides a radius $\delta_0 > 0$ such that every $y \in E \cap B(x; \delta_0)$ satisfies $|g(y)| > \frac{1}{2}|g(x)| > 0$. Consequently, $E \cap B(x; \delta_0) \subseteq E_0$ and $x \in E_0$. For any $\delta > 0$, setting $\tilde{\delta} := \min(\delta, \delta_0) > 0$ and invoking $x \in E'$ gives $E \cap \mathring{B}(x; \tilde{\delta}) \neq \emptyset$, and since $E \cap \mathring{B}(x; \tilde{\delta}) \subseteq E_0 \cap \mathring{B}(x; \delta)$, it follows that $x \in E_0 \cap E_0'$. Thus $\mathcal{B}_{E_0 - x}(0) := \{(E_0 - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ is a filter base in $E_0 - x$. Moreover, whenever $x \in \operatorname{int}(E)$, choosing $r > 0$ with $B(x; r) \subseteq E$ yields $B(x; \min(r, \delta_0)) \subseteq E \cap B(x; \delta_0) \subseteq E_0$, so [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|$x \in \operatorname{int}(E_0)$]].

First establish the reciprocal rule for $\frac{1}{g} : E_0 \to \mathbb{R}$ at $x$. By the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of $\mathcal{L}(\mathbb{R}^m, \mathbb{R})$]], $-\frac{1}{g^2(x)} L_g(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$. For every $h \in E_0 - x$, both $g(x) \neq 0$ and $g(x + h) = g(x) + \Delta g(x; h) \neq 0$, so algebraic rearrangement together with step 1 yields:
$$
\begin{align}
\frac{1}{g(x + h)} - \frac{1}{g(x)} &= -\frac{\Delta g(x; h)}{g(x)\,g(x + h)} \nonumber \\[2mm]
&= -\frac{\Delta g(x; h)}{g^2(x)} + \frac{(\Delta g(x; h))^2}{g^2(x)\,g(x + h)} \nonumber \\[2mm]
&= -\frac{L_g(x)}{g^2(x)}h + R_2(x; h), \tag{8}
\end{align}
$$
where $R_2(x; h) := -\frac{\alpha_g(x; h)}{g^2(x)} + \frac{(\Delta g(x; h))^2}{g^2(x)\,g(x + h)}$. Given any $\varepsilon > 0$, use $\alpha_g(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$ to select $\delta_3 > 0$ such that $|\alpha_g(x; h)| \le \frac{\varepsilon\,g^2(x)}{2}\,\|h\|_2$ for all $h \in (E - x) \cap \mathring{B}(0; \delta_3)$, and set:
$$
\begin{gather}
\delta' := \min\!\left(\delta_0,\, \delta_*,\, \delta_3,\, \frac{\varepsilon\,|g(x)|^3}{4 C_g^2}\right) > 0. \tag{9}
\end{gather}
$$
For every $h \in (E_0 - x) \cap \mathring{B}(0; \delta')$, one has $x + h \in E \cap B(x; \delta_0)$ so $|g(x + h)| > \frac{1}{2}|g(x)| > 0$, while step 2 gives $|\Delta g(x; h)| \le C_g\|h\|_2$. Applying the triangle inequality together with step 9 produces:
$$
\begin{align}
|R_2(x; h)| &\le \frac{|\alpha_g(x; h)|}{g^2(x)} + \frac{|\Delta g(x; h)|^2}{g^2(x)\,|g(x + h)|} \nonumber \\[2mm]
&< \frac{\varepsilon}{2}\,\|h\|_2 + \frac{2 C_g^2}{|g(x)|^3}\,\|h\|_2^2 \nonumber \\[2mm]
&< \frac{\varepsilon}{2}\,\|h\|_2 + \frac{\varepsilon}{2}\,\|h\|_2 = \varepsilon\,\|h\|_2. \tag{10}
\end{align}
$$
Step 8 and step 10 confirm that $R_2(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E_0 - x}(0)$, so $\frac{1}{g} : E_0 \to \mathbb{R}$ is differentiable at $x$ with differential $-\frac{1}{g^2(x)} L_g(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$.

Because $E_0 - x \subseteq E - x$, the restriction $f|_{E_0} : E_0 \to \mathbb{R}$ satisfies step 1 on $E_0 - x$ with $\alpha_f(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E_0 - x}(0)$ (every tail set $(E - x) \cap \mathring{B}(0; \delta)$ restricts to $(E_0 - x) \cap \mathring{B}(0; \delta) \in \mathcal{B}_{E_0 - x}(0)$), so $f|_{E_0}$ is differentiable at $x$ with differential $L_f(x)$. Applying Part 1 on $E_0$ to the product $\frac{f}{g} = f|_{E_0} \cdot \left(\frac{1}{g}\right) : E_0 \to \mathbb{R}$ proves that $\frac{f}{g}$ is differentiable at $x$ with differential:
$$
\begin{gather}
L_{f/g}(x) = \frac{1}{g(x)}\,L_f(x) + f(x)\left(-\frac{1}{g^2(x)}\,L_g(x)\right) = \frac{1}{g^2(x)}\bigl(g(x)L_f(x) - f(x)L_g(x)\bigr) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}). \tag{11}
\end{gather}
$$
Whenever $x \in \operatorname{int}(E)$, it was verified above that $x \in \operatorname{int}(E_0)$, so [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness of differentials]] and [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation]] applied to step 11 yield:
$$
\begin{gather}
d\!\left(\frac{f}{g}\right)(x) = \frac{g(x)\,df(x) - f(x)\,dg(x)}{g^2(x)}, \qquad \left(\frac{f}{g}\right)'(x) = \frac{1}{g^2(x)}\bigl(g(x)f'(x) - f(x)g'(x)\bigr). \tag{12}
\end{gather}
$$
$$\textbf{Q.E.D.}$$