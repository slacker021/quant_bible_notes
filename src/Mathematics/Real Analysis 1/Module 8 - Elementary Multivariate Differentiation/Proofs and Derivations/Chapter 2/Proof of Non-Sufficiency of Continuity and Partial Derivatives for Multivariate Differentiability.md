---
dg-publish: true
---
Consider first the two-dimensional coordinate space $\mathbb{R}^2$ equipped with its [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean norm]] $\|x\|_2 = \sqrt{(x^1)^2 + (x^2)^2} = d(0, x)$ and [[Chapter 1 - The Linear Structure on R^m|standard basis]] $\{e_1, e_2\}$. Because $\mathbb{R}^2$ is open in $\mathbb{R}^2$, every point—in particular the origin $(0, 0)$—belongs to $\operatorname{int}(\mathbb{R}^2)$ and is a limit point of $\mathbb{R}^2$.

---
# Proposition 1
Define $f_1 : \mathbb{R}^2 \to \mathbb{R}$ by $f_1(x^1, x^2) := \sqrt{(x^1)^2 + (x^2)^2} = \|(x^1, x^2)\|_2$. For any points $x, y \in \mathbb{R}^2$, applying [[Proof of the Triangle Inequality and Reverse Triangle Inequality|the reverse triangle inequality]] in the Euclidean inner product space $\mathbb{R}^2$ gives:
$$
\begin{gather}
\bigl|f_1(x) - f_1(y)\bigr| = \bigl|\|x\|_2 - \|y\|_2\bigr| \le \|x - y\|_2 = d(x, y). \tag{1}
\end{gather}
$$
Fix an arbitrary point $a \in \mathbb{R}^2$ and tolerance $\varepsilon > 0$. Setting $\delta := \varepsilon > 0$, step 1 ensures that $d(x, a) < \delta$ implies $|f_1(x) - f_1(a)| < \varepsilon$, proving that $f_1$ is [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous]] everywhere on $\mathbb{R}^2$.

To examine the partial derivatives at $(0, 0)$, restrict $f_1$ to the first coordinate slice $\varphi_1(t) := f_1(t, 0) = \sqrt{t^2} = |t|$ ($t \in \mathbb{R}$, with $0 \in \operatorname{int}(\mathbb{R})$). For every $t \in \mathbb{R} \setminus \{0\}$:
$$
\begin{gather}
\frac{f_1(t, 0) - f_1(0, 0)}{t} = \frac{|t|}{t} = \begin{cases} +1, & \text{if } t > 0, \\ -1, & \text{if } t < 0. \end{cases} \tag{2}
\end{gather}
$$
By [[Proof of General Limit Properties|the general limit properties]], step 2 yields unequal right-hand and left-hand limits:
$$
\begin{gather}
\lim_{t \to 0^+} \frac{f_1(t, 0) - f_1(0, 0)}{t} = 1 \neq -1 = \lim_{t \to 0^-} \frac{f_1(t, 0) - f_1(0, 0)}{t}. \tag{3}
\end{gather}
$$
By [[Proof of the Two-Sided Derivative Equivalence|the two-sided derivative equivalence]] applied to $\varphi_1$ at $0 \in \operatorname{int}(\mathbb{R})$, the existence of $\partial_1 f_1(0, 0) = \varphi_1'(0)$ would force both one-sided limits in step 3 to coincide; hence $\partial_1 f_1(0, 0)$ does not exist. Symmetrically, the second coordinate slice $\varphi_2(t) := f_1(0, t) = |t|$ satisfies $(f_1(0, t) - f_1(0, 0))/t = |t|/t$, so $\partial_2 f_1(0, 0)$ does not exist. Because $(0, 0) \in \operatorname{int}(\mathbb{R}^2)$, the contrapositive of [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] shows that $f_1$ is not differentiable at $(0, 0)$.

---
# Proposition 2
Define $f_2 : \mathbb{R}^2 \to \mathbb{R}$ by:
$$
\begin{gather}
f_2(x^1, x^2) := \begin{cases} \dfrac{x^1 x^2}{(x^1)^2 + (x^2)^2}, & (x^1, x^2) \neq (0, 0), \\[3mm] 0, & (x^1, x^2) = (0, 0). \end{cases} \tag{4}
\end{gather}
$$
Along both coordinate axes, step 4 evaluates identically to $f_2(t, 0) = 0$ and $f_2(0, t) = 0$ for every $t \in \mathbb{R}$ (since $t^2 > 0$ when $t \neq 0$, and $f_2(0, 0) = 0$). Therefore, for every $t \neq 0$, the difference quotients $(f_2(t, 0) - f_2(0, 0))/t$ and $(f_2(0, t) - f_2(0, 0))/t$ equal $0$, whence [[Proof of General Limit Properties|the general limit properties]] give $\partial_1 f_2(0, 0) = \partial_2 f_2(0, 0) = 0$.

At any point $(x^1, x^2) \in \mathbb{R}^2 \setminus \{(0, 0)\}$, define the open interval $I_1 := \mathbb{R}$ if $x^2 \neq 0$ and $I_1 := \bigl(x^1 - \frac{1}{2}|x^1|,\, x^1 + \frac{1}{2}|x^1|\bigr)$ if $x^2 = 0$ (where $x^1 \neq 0$). In either case, $x^1 \in I_1$ and every $u \in I_1$ satisfies $u^2 + (x^2)^2 > 0$. On $I_1$, the slice $u \mapsto f_2(u, x^2) = \frac{u x^2}{u^2 + (x^2)^2}$ is the quotient of two polynomials differentiable on $I_1$ by [[Proof of the Master Catalog of Elementary Derivatives|the elementary derivative rules]] and [[Proof of The Linearity of Differentiation|the linearity of differentiation]] with non-vanishing denominator, so [[Proof of The Quotient Rule of Differentiation|the quotient rule]] establishes that $\partial_1 f_2(x^1, x^2)$ exists in $\mathbb{R}$. Symmetrically, taking $I_2 := \mathbb{R}$ if $x^1 \neq 0$ and $I_2 := \bigl(x^2 - \frac{1}{2}|x^2|,\, x^2 + \frac{1}{2}|x^2|\bigr)$ if $x^1 = 0$, the slice $v \mapsto f_2(x^1, v)$ is differentiable at $x^2 \in I_2$ by [[Proof of The Quotient Rule of Differentiation|the quotient rule]], proving that both $\partial_1 f_2$ and $\partial_2 f_2$ exist everywhere on $\mathbb{R}^2$.

To test continuity at $(0, 0)$, consider the sequence $z_k := \bigl(\frac{1}{k}, \frac{1}{k}\bigr) \in \mathbb{R}^2 \setminus \{(0, 0)\}$ ($k \in \mathbb{N}$). Then $d\bigl(z_k, (0, 0)\bigr) = \frac{\sqrt{2}}{k} \to 0$ as $k \to \infty$, while step 4 yields:
$$
\begin{gather}
f_2(z_k) = \frac{\frac{1}{k} \cdot \frac{1}{k}}{\frac{1}{k^2} + \frac{1}{k^2}} = \frac{1}{2} \xrightarrow{k \to \infty} \frac{1}{2} \neq 0 = f_2(0, 0). \tag{5}
\end{gather}
$$
By [[Proof of the Sequential Characterization of Limits in R^m|the sequential characterization of limits]], step 5 shows that $\lim_{(x^1, x^2) \to (0, 0)} f_2(x^1, x^2) = f_2(0, 0)$ fails, so $f_2$ is [[Chapter 2 - Limits and Continuity of Functions of Several Variables|discontinuous]] at $(0, 0)$. By the contrapositive of [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|the fact that differentiability implies continuity]], $f_2$ is not differentiable at $(0, 0)$.

---
# Proposition 3
Define $f_3 : \mathbb{R}^2 \to \mathbb{R}$ by:
$$
\begin{gather}
f_3(x^1, x^2) := \begin{cases} \dfrac{(x^1)^2 x^2}{(x^1)^2 + (x^2)^2}, & (x^1, x^2) \neq (0, 0), \\[3mm] 0, & (x^1, x^2) = (0, 0). \end{cases} \tag{6}
\end{gather}
$$
Because $\{(0, 0)\} = S(0; 0)$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|closed]] in $\mathbb{R}^2$, its complement $U := \mathbb{R}^2 \setminus \{(0, 0)\}$ is open in $\mathbb{R}^2$. On $U$, the coordinate projections $(x^1, x^2) \mapsto x^1$ and $(x^1, x^2) \mapsto x^2$ are [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous]], and $(x^1)^2 + (x^2)^2 > 0$ throughout $U$; hence [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings]] guarantee that $f_3|_U$ is continuous on $U$, and because $U$ is open, $f_3$ is continuous at every point of $U$. At $(0, 0)$, $(x^1)^2 \le (x^1)^2 + (x^2)^2$ and [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|the coordinate bound]] $|x^2| \le \|(x^1, x^2)\|_2$ yield for every $(x^1, x^2) \neq (0, 0)$:
$$
\begin{gather}
\bigl|f_3(x^1, x^2) - f_3(0, 0)\bigr| = \frac{(x^1)^2}{(x^1)^2 + (x^2)^2}\,|x^2| \le |x^2| \le d\bigl((x^1, x^2), (0, 0)\bigr), \tag{7}
\end{gather}
$$
which also holds with equality $0 \le 0$ at $(0, 0)$. For any $\varepsilon > 0$, choosing $\delta := \varepsilon > 0$ ensures via step 7 that $d\bigl((x^1, x^2), (0, 0)\bigr) < \delta$ implies $|f_3(x^1, x^2) - f_3(0, 0)| < \varepsilon$, proving that $f_3$ is continuous at $(0, 0)$ and hence everywhere on $\mathbb{R}^2$.

Next, along both coordinate axes, step 6 gives $f_3(t, 0) = f_3(0, t) = 0$ for all $t \in \mathbb{R}$, so $\partial_1 f_3(0, 0) = \partial_2 f_3(0, 0) = 0$. On the open intervals $I_1$ and $I_2$ constructed in Proposition 2 around any $(x^1, x^2) \in U$, the denominator $(x^1)^2 + (x^2)^2$ remains strictly positive, so [[Proof of the Master Catalog of Elementary Derivatives|the elementary derivative rules]], [[Proof of The Linearity of Differentiation|the linearity of differentiation]], and [[Proof of The Quotient Rule of Differentiation|the quotient rule]] guarantee that both $\partial_1 f_3(x^1, x^2)$ and $\partial_2 f_3(x^1, x^2)$ exist everywhere on $\mathbb{R}^2$. Moreover, for any nonzero vector $v = (v^1, v^2) \in \mathbb{R}^2 \setminus \{(0, 0)\}$ and any $t \in \mathbb{R} \setminus \{0\}$:
$$
\begin{gather}
\frac{f_3(t v^1, t v^2) - f_3(0, 0)}{t} = \frac{t^3 (v^1)^2 v^2}{t \cdot t^2\bigl((v^1)^2 + (v^2)^2\bigr)} = \frac{(v^1)^2 v^2}{(v^1)^2 + (v^2)^2}. \tag{8}
\end{gather}
$$
Because step 8 is constant in $t \neq 0$, [[Proof of General Limit Properties|the general limit properties]] give $\lim_{t \to 0} \frac{f_3(tv^1, tv^2)}{t} = \frac{(v^1)^2 v^2}{(v^1)^2 + (v^2)^2} \in \mathbb{R}$.

Assume for the purpose of contradiction that $f_3$ is differentiable at $(0, 0)$. Because $(0, 0) \in \operatorname{int}(\mathbb{R}^2)$, [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] implies that its unique differential $df_3(0, 0)$ is:
$$
\begin{gather}
df_3(0, 0)(h^1, h^2) = \partial_1 f_3(0, 0)\,h^1 + \partial_2 f_3(0, 0)\,h^2 = 0 \cdot h^1 + 0 \cdot h^2 = 0 \qquad \bigl((h^1, h^2) \in \mathbb{R}^2\bigr). \tag{9}
\end{gather}
$$
Consequently, the remainder $\alpha\bigl((0, 0); h\bigr) := f_3(h^1, h^2) - f_3(0, 0) - df_3(0, 0)h = f_3(h^1, h^2)$ must satisfy $\alpha\bigl((0, 0); h\bigr) = o(\|h\|_2)$ over $\mathcal{B}_{\mathbb{R}^2}(0)$, which by [[Chapter 1 - The Linear Structure on R^m|the definition of Landau asymptotic comparison ($o$ and $O$) for vector-valued mappings over a filter base]] requires:
$$
\begin{gather}
\lim_{h \to (0, 0)} \frac{\bigl|\alpha\bigl((0, 0); h\bigr)\bigr|}{\|h\|_2} = \lim_{h \to (0, 0)} \frac{|f_3(h^1, h^2)|}{\|h\|_2} = 0. \tag{10}
\end{gather}
$$
However, along the sequence $h_k := \bigl(\frac{1}{k}, \frac{1}{k}\bigr) \in \mathbb{R}^2 \setminus \{(0, 0)\}$ ($k \in \mathbb{N}$), one has $\|h_k\|_2 = \frac{\sqrt{2}}{k} \to 0$ as $k \to \infty$ and $f_3(h_k) = \frac{1/k^3}{2/k^2} = \frac{1}{2k}$, yielding:
$$
\begin{gather}
\frac{\bigl|\alpha\bigl((0, 0); h_k\bigr)\bigr|}{\|h_k\|_2} = \frac{1/(2k)}{\sqrt{2}/k} = \frac{1}{2\sqrt{2}} \xrightarrow{k \to \infty} \frac{1}{2\sqrt{2}} \neq 0. \tag{11}
\end{gather}
$$
By [[Proof of the Sequential Characterization of Limits in R^m|the sequential characterization of limits]], step 11 contradicts step 10. Therefore, $f_3$ is not differentiable at $(0, 0)$.

---
# Part 4
Let $m \in \mathbb{N}$ satisfy $m \ge 2$, and for each $r \in \{1, 2, 3\}$ define $\tilde{f}_r : \mathbb{R}^m \to \mathbb{R}$ by $\tilde{f}_r(x^1, \dots, x^m) := f_r(x^1, x^2)$ (agreeing with $f_r$ when $m = 2$). Because the coordinate projections $\pi^1, \pi^2$ are [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous]] on $\mathbb{R}^m$, [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]] implies that the projection $P(x^1, \dots, x^m) := (x^1, x^2)$ from $\mathbb{R}^m$ onto $\mathbb{R}^2$ is continuous everywhere. By [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings]], $\tilde{f}_1 = f_1 \circ P$ and $\tilde{f}_3 = f_3 \circ P$ are continuous everywhere on $\mathbb{R}^m$, whereas along $\tilde{z}_k := \bigl(\frac{1}{k}, \frac{1}{k}, 0, \dots, 0\bigr) \to 0$ in $\mathbb{R}^m \setminus \{0\}$, $\tilde{f}_2(\tilde{z}_k) = f_2(\frac{1}{k}, \frac{1}{k}) = \frac{1}{2} \neq 0 = \tilde{f}_2(0)$, so $\tilde{f}_2$ is discontinuous at $0 \in \mathbb{R}^m$ by [[Proof of the Sequential Characterization of Limits in R^m|the sequential characterization of limits]].

For every $x \in \mathbb{R}^m$ and $r \in \{1, 2, 3\}$, $\tilde{f}_r(x + t e_1) = f_r(x^1 + t, x^2)$ and $\tilde{f}_r(x + t e_2) = f_r(x^1, x^2 + t)$, while for every $i \in \{3, \dots, m\}$, $\tilde{f}_r(x + t e_i) = f_r(x^1, x^2)$ is constant in $t$, giving $\partial_i \tilde{f}_r(x) = 0$. Consequently, $\partial_1 \tilde{f}_1(0)$ and $\partial_2 \tilde{f}_1(0)$ do not exist, whereas all $m$ partial derivatives of $\tilde{f}_2$ and $\tilde{f}_3$ exist everywhere on $\mathbb{R}^m$ with $\partial_i \tilde{f}_2(0) = \partial_i \tilde{f}_3(0) = 0$ for all $i \in \{1, \dots, m\}$. Because $0 \in \operatorname{int}(\mathbb{R}^m)$, the contrapositives of [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] and [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|the fact that differentiability implies continuity]] prove that neither $\tilde{f}_1$ nor $\tilde{f}_2$ is differentiable at $0 \in \mathbb{R}^m$. Finally, if $\tilde{f}_3$ were differentiable at $0 \in \operatorname{int}(\mathbb{R}^m)$, [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] would force $d\tilde{f}_3(0)h = \sum_{i=1}^m 0 \cdot h^i = 0$, whereas along $\tilde{h}_k := \bigl(\frac{1}{k}, \frac{1}{k}, 0, \dots, 0\bigr) \in \mathbb{R}^m \setminus \{0\}$ converging to $0$, step 11 gives $|\tilde{f}_3(\tilde{h}_k) - d\tilde{f}_3(0)\tilde{h}_k| / \|\tilde{h}_k\|_2 = \frac{1}{2\sqrt{2}} \not\to 0$, contradicting [[Proof of the Sequential Characterization of Limits in R^m|the sequential characterization of limits]]. Thus $\tilde{f}_1$, $\tilde{f}_2$, and $\tilde{f}_3$ establish non-sufficiency on $\mathbb{R}^m$ for every $m \ge 2$.

$$\textbf{Q.E.D.}$$
