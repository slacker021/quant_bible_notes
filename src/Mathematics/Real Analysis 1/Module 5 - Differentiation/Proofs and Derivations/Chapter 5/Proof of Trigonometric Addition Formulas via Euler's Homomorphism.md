---
dg-publish: true
---
Let $\alpha, \beta \in \mathbb{C}$ be arbitrary complex numbers. By the exponential definitions of the complex circular functions:
$$
\begin{gather}
\cos(z) := \frac{e^{iz} + e^{-iz}}{2}, \qquad \sin(z) := \frac{e^{iz} - e^{-iz}}{2i} \tag{1}
\end{gather}
$$
it follows immediately that $e^{iz} = \cos(z) + i\sin(z)$ and $e^{-iz} = \cos(z) - i\sin(z)$ for all $z \in \mathbb{C}$.

By the exponential homomorphism $e^{z_1 + z_2} = e^{z_1} e^{z_2}$:
$$
\begin{gather}
e^{i(\alpha + \beta)} = e^{i\alpha} e^{i\beta} = \big(\cos(\alpha) + i\sin(\alpha)\big)\big(\cos(\beta) + i\sin(\beta)\big) \tag{2}
\end{gather}
$$
and similarly:
$$
\begin{gather}
e^{-i(\alpha + \beta)} = e^{-i\alpha} e^{-i\beta} = \big(\cos(\alpha) - i\sin(\alpha)\big)\big(\cos(\beta) - i\sin(\beta)\big) \tag{3}
\end{gather}
$$

Expanding step 2 and step 3 yields:
$$
\begin{gather}
e^{i(\alpha + \beta)} = \big(\cos(\alpha)\cos(\beta) - \sin(\alpha)\sin(\beta)\big) + i\big(\sin(\alpha)\cos(\beta) + \cos(\alpha)\sin(\beta)\big) \tag{4} \\[2mm]
e^{-i(\alpha + \beta)} = \big(\cos(\alpha)\cos(\beta) - \sin(\alpha)\sin(\beta)\big) - i\big(\sin(\alpha)\cos(\beta) + \cos(\alpha)\sin(\beta)\big) \tag{5}
\end{gather}
$$

Adding step 4 and step 5 and dividing by $2$ yields the cosine addition formula for all $\alpha, \beta \in \mathbb{C}$:
$$
\begin{gather}
\cos(\alpha + \beta) = \frac{e^{i(\alpha + \beta)} + e^{-i(\alpha + \beta)}}{2} = \cos(\alpha)\cos(\beta) - \sin(\alpha)\sin(\beta) \tag{6}
\end{gather}
$$

Subtracting step 5 from step 4 and dividing by $2i$ yields the sine addition formula for all $\alpha, \beta \in \mathbb{C}$:
$$
\begin{gather}
\sin(\alpha + \beta) = \frac{e^{i(\alpha + \beta)} - e^{-i(\alpha + \beta)}}{2i} = \sin(\alpha)\cos(\beta) + \cos(\alpha)\sin(\beta) \tag{7}
\end{gather}
$$

Since $\cos(-z) = \cos(z)$ and $\sin(-z) = -\sin(z)$ follow directly from step 1, replacing $\beta$ with $-\beta$ gives the difference formulas on $\mathbb{C}$, and setting $\beta = -\alpha$ in step 6 gives $\cos^2(\alpha) + \sin^2(\alpha) = \cos(0) = 1$ for all $\alpha \in \mathbb{C}$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
