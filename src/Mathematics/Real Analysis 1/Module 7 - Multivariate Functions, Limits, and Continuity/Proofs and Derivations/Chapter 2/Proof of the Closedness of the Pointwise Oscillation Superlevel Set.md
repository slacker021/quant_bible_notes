---
dg-publish: true
---
Let $f : \mathbb{R}^m \to \mathbb{R}^n$ be a mapping, let $\varepsilon > 0$, and define the pointwise oscillation superlevel set:
$$
\begin{gather}
E_\varepsilon := \{x \in \mathbb{R}^m \mid \omega(f; x) \ge \varepsilon\}, \tag{1}
\end{gather}
$$
where $\omega(f; x) := \inf_{r > 0} \omega(f; B(x; r))$ and $\omega(f; A) := \sup_{y', y'' \in A} d(f(y'), f(y''))$ for $\emptyset \neq A \subseteq \mathbb{R}^m$.

To prove that $E_\varepsilon$ is closed in $\mathbb{R}^m$, it suffices to show that its complement
$$
\begin{gather}
\mathbb{R}^m \setminus E_\varepsilon = \{x \in \mathbb{R}^m \mid \omega(f; x) < \varepsilon\} \tag{2}
\end{gather}
$$
is open in $\mathbb{R}^m$. If $\mathbb{R}^m \setminus E_\varepsilon = \emptyset$ (that is, $E_\varepsilon = \mathbb{R}^m$), then $\mathbb{R}^m \setminus E_\varepsilon$ is open, so $E_\varepsilon$ is closed. (Similarly, if $E_\varepsilon = \emptyset$, then $\mathbb{R}^m \setminus E_\varepsilon = \mathbb{R}^m$ is open.)

Assume $\mathbb{R}^m \setminus E_\varepsilon \neq \emptyset$, and let $a \in \mathbb{R}^m \setminus E_\varepsilon$ be arbitrary. By step 2, $\omega(f; a) < \varepsilon$. By the definition of the infimum $\omega(f; a) = \inf_{r > 0} \omega(f; B(a; r))$, there exists $r > 0$ such that:
$$
\begin{gather}
\omega(f; B(a; r)) < \varepsilon. \tag{3}
\end{gather}
$$
Let $x \in B(a; r)$ be arbitrary, so that $d(a, x) < r$. Choose $\rho > 0$ such that $0 < \rho < r - d(a, x)$. For any $y \in B(x; \rho)$, the triangle inequality gives:
$$
\begin{gather}
d(a, y) \le d(a, x) + d(x, y) < d(a, x) + \rho < r, \tag{4}
\end{gather}
$$
so $B(x; \rho) \subseteq B(a; r)$. Because the oscillation of $f$ is monotone with respect to set inclusion, step 4 and step 3 yield:
$$
\begin{gather}
\omega(f; x) \le \omega(f; B(x; \rho)) \le \omega(f; B(a; r)) < \varepsilon. \tag{5}
\end{gather}
$$
Step 5 shows that $x \in \mathbb{R}^m \setminus E_\varepsilon$. Since $x \in B(a; r)$ was arbitrary, $B(a; r) \subseteq \mathbb{R}^m \setminus E_\varepsilon$. Thus every $a \in \mathbb{R}^m \setminus E_\varepsilon$ is an interior point of $\mathbb{R}^m \setminus E_\varepsilon$, so $\mathbb{R}^m \setminus E_\varepsilon$ is open in $\mathbb{R}^m$, and consequently $E_\varepsilon$ is closed in $\mathbb{R}^m$.
$$\textbf{Q.E.D.}$$
