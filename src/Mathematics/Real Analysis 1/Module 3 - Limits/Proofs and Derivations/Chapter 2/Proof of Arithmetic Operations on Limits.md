---
dg-publish: true
---
Let $\mathcal{B}$ be a base in $X$, and let $f, g: X \to \mathbb{R}$ satisfy:
$$
\begin{gather}
\lim_{\mathcal{B}} f(x) = A \quad \text{and} \quad \lim_{\mathcal{B}} g(x) = B \tag{1}
\end{gather}
$$
By the infinitesimal deviation representation, express $f$ and $g$ as:
$$
\begin{gather}
f(x) = A + \alpha(x) \quad \text{and} \quad g(x) = B + \beta(x) \tag{2}
\end{gather}
$$
where $\lim_{\mathcal{B}} \alpha(x) = 0$ and $\lim_{\mathcal{B}} \beta(x) = 0$.

---
# Theorem 1
The algebraic sum expands as:
$$
\begin{gather}
(f + g)(x) = (A + \alpha(x)) + (B + \beta(x)) = (A + B) + (\alpha(x) + \beta(x)) \tag{3}
\end{gather}
$$
By Proposition 1 of the [[Proof of Operations on Infinitesimals]], the sum $(\alpha + \beta)(x) := \alpha(x) + \beta(x)$ is an infinitesimal over $\mathcal{B}$, so $\lim_{\mathcal{B}} (\alpha + \beta)(x) = 0$. From step 3:
$$
\begin{gather}
|(f + g)(x) - (A + B)| = |\alpha(x) + \beta(x)| \tag{4}
\end{gather}
$$
Because $\lim_{\mathcal{B}} (\alpha + \beta)(x) = 0$, for every $\varepsilon > 0$ there exists $U \in \mathcal{B}$ such that $|(f + g)(x) - (A + B)| = |\alpha(x) + \beta(x)| < \varepsilon$ for all $x \in U$. Therefore:
$$
\begin{gather}
\lim_{\mathcal{B}} (f + g)(x) = A + B \tag{5}
\end{gather}
$$

---
# Theorem 2
The functional product expands as:
$$
\begin{gather}
(f \cdot g)(x) = (A + \alpha(x))(B + \beta(x)) = A \cdot B + A\beta(x) + B\alpha(x) + \alpha(x)\beta(x) \tag{6}
\end{gather}
$$
Because $A$ and $B$ are constants, the functions $A\beta(x)$ and $B\alpha(x)$ are infinitesimals by Proposition 3 of the [[Proof of Operations on Infinitesimals]]. Furthermore, $\alpha(x)\beta(x)$ is an infinitesimal by Proposition 2.

Because the sum of infinitesimals is an infinitesimal, the composite error:
$$
\begin{gather}
\gamma(x) := A\beta(x) + B\alpha(x) + \alpha(x)\beta(x) \tag{7}
\end{gather}
$$
satisfies $\lim_{\mathcal{B}} \gamma(x) = 0$. From step 6, $|(f \cdot g)(x) - A \cdot B| = |\gamma(x)|$; therefore, because $\lim_{\mathcal{B}} \gamma(x) = 0$:
$$
\begin{gather}
\lim_{\mathcal{B}} (f \cdot g)(x) = A \cdot B \tag{8}
\end{gather}
$$

---
# Theorem 3
Assume $B \neq 0$. By the [[Proof of Local Sign Preservation]], there exists an element $B_1 \in \mathcal{B}$ such that:
$$
\begin{gather}
|g(x)| > \frac{|B|}{2} > 0 \quad \forall x \in B_1 \tag{9}
\end{gather}
$$
In particular, $g(x) \neq 0$ for all $x \in B_1$, so $\frac{1}{g}$ and $\frac{f}{g}$ are well-defined on $B_1$. Restricting to $B_1$, define the trace base:
$$
\begin{gather}
\mathcal{B}|_{B_1} := \{U \cap B_1 \mid U \in \mathcal{B}\} \tag{10}
\end{gather}
$$
Because $B_1 \in \mathcal{B}$, every $U \cap B_1$ contains some nonempty element of $\mathcal{B}$, and $\mathcal{B}|_{B_1}$ is a base in $B_1$. Moreover, any function with limit $L$ over $\mathcal{B}$ restricts to a function with limit $L$ over $\mathcal{B}|_{B_1}$; in particular, $\lim_{\mathcal{B}|_{B_1}} f(x) = A$ and $\lim_{\mathcal{B}|_{B_1}} \beta(x) = 0$. It suffices to prove that $\lim_{\mathcal{B}|_{B_1}} \frac{1}{g(x)} = \frac{1}{B}$, because the quotient rule over $\mathcal{B}|_{B_1}$ then follows directly from Theorem 2 via $\frac{f}{g} = f \cdot \frac{1}{g}$ on $B_1$.

From step 9, for all $x \in B_1$:
$$
\begin{gather}
\left|-\frac{1}{B} \cdot \frac{1}{g(x)}\right| = \frac{1}{|B| \cdot |g(x)|} < \frac{1}{|B|} \cdot \frac{2}{|B|} = \frac{2}{B^2} \tag{11}
\end{gather}
$$
Thus the function $-\frac{1}{B} \cdot \frac{1}{g(x)}$ is bounded by $\frac{2}{B^2}$ on $B_1$, and is therefore ultimately bounded over $\mathcal{B}|_{B_1}$. For all $x \in B_1$, the difference factors as a two-factor product:
$$
\begin{gather}
\frac{1}{g(x)} - \frac{1}{B} = \frac{B - g(x)}{B \cdot g(x)} = \left(-\frac{1}{B} \cdot \frac{1}{g(x)}\right) \cdot \beta(x) \tag{12}
\end{gather}
$$
In step 12, $-\frac{1}{B} \cdot \frac{1}{g(x)}$ is bounded by $\frac{2}{B^2}$ on $B_1$ (hence ultimately bounded over $\mathcal{B}|_{B_1}$) and $\beta(x)$ is an infinitesimal over $\mathcal{B}|_{B_1}$. By Proposition 3 of the [[Proof of Operations on Infinitesimals]] applied to this two-factor product, $\frac{1}{g(x)} - \frac{1}{B}$ is an infinitesimal over $\mathcal{B}|_{B_1}$:
$$
\begin{gather}
\lim_{\mathcal{B}|_{B_1}} \left(\frac{1}{g(x)} - \frac{1}{B}\right) = 0 \implies \lim_{\mathcal{B}|_{B_1}} \frac{1}{g(x)} = \frac{1}{B} \tag{13}
\end{gather}
$$
Applying Theorem 2 over $\mathcal{B}|_{B_1}$ to $f(x)$ and $\frac{1}{g(x)}$ concludes the proof:
$$
\begin{gather}
\lim_{\mathcal{B}|_{B_1}} \left(\frac{f}{g}\right)(x) = \lim_{\mathcal{B}|_{B_1}} \left(f(x) \cdot \frac{1}{g(x)}\right) = A \cdot \frac{1}{B} = \frac{A}{B} \tag{14}
\end{gather}
$$
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$