---
dg-publish: true
---
Because both $\cos(x)$ and $\left(\frac{\sin(x)}{x}\right)^3$ are even functions on $\left(-\frac{\pi}{2}, \frac{\pi}{2}\right) \setminus \{0\}$, it suffices to establish the strict inequality for $x \in \left(0, \frac{\pi}{2}\right)$.

On $\left(0, \frac{\pi}{2}\right)$, both $\sin(x) > 0$ and $\cos(x) > 0$, so taking natural logarithms shows that the desired inequality is equivalent to $\psi(x) > 0$, where:
$$
\begin{gather}
\psi(x) := 3 \ln\left(\frac{\sin(x)}{x}\right) - \ln(\cos(x)) = 3\ln(\sin(x)) - 3\ln(x) - \ln(\cos(x)) \tag{1}
\end{gather}
$$

Because $\lim_{x \to 0^+} \frac{\sin(x)}{x} = 1$ and $\lim_{x \to 0^+} \cos(x) = 1$, continuity of the logarithm gives:
$$
\begin{gather}
\lim_{x \to 0^+} \psi(x) = 3\ln(1) - \ln(1) = 0 \tag{2}
\end{gather}
$$

Differentiating $\psi$ on $\left(0, \frac{\pi}{2}\right)$ yields:
$$
\begin{gather}
\psi'(x) = 3\frac{\cos(x)}{\sin(x)} - \frac{3}{x} + \frac{\sin(x)}{\cos(x)} = \frac{3x\cos^2(x) + x\sin^2(x) - 3\sin(x)\cos(x)}{x\sin(x)\cos(x)} \tag{3}
\end{gather}
$$

Since $x\sin(x)\cos(x) > 0$ on $\left(0, \frac{\pi}{2}\right)$, the sign of $\psi'(x)$ coincides with the sign of the numerator:
$$
\begin{gather}
u(x) := x\big(3\cos^2(x) + \sin^2(x)\big) - 3\sin(x)\cos(x) = x\big(2 + \cos(2x)\big) - \frac{3}{2}\sin(2x) \tag{4}
\end{gather}
$$
using $\cos^2(x) = \frac{1 + \cos(2x)}{2}$, $\sin^2(x) = \frac{1 - \cos(2x)}{2}$, and $2\sin(x)\cos(x) = \sin(2x)$.

Clearly $u(0) = 0$. Differentiating $u$ on $\left(0, \frac{\pi}{2}\right)$ yields:
$$
\begin{gather}
u'(x) = 2 + \cos(2x) - 2x\sin(2x) - 3\cos(2x) = 2\big(1 - \cos(2x)\big) - 2x\sin(2x) \tag{5}
\end{gather}
$$
Applying $1 - \cos(2x) = 2\sin^2(x)$ and $\sin(2x) = 2\sin(x)\cos(x)$ factors step 5 as:
$$
\begin{gather}
u'(x) = 4\sin(x)\big(\sin(x) - x\cos(x)\big) \tag{6}
\end{gather}
$$

Let $v(x) := \sin(x) - x\cos(x)$ on $\left[0, \frac{\pi}{2}\right]$. Then $v(0) = 0$ and:
$$
\begin{gather}
v'(x) = \cos(x) - \big(\cos(x) - x\sin(x)\big) = x\sin(x) > 0, \quad \forall x \in \left(0, \frac{\pi}{2}\right) \tag{7}
\end{gather}
$$
Hence $v$ is strictly increasing on $\left[0, \frac{\pi}{2}\right]$, so $v(x) > v(0) = 0$ for all $x \in \left(0, \frac{\pi}{2}\right)$.

By step 6, $u'(x) = 4\sin(x)v(x) > 0$ on $\left(0, \frac{\pi}{2}\right)$, so $u$ is strictly increasing on $\left[0, \frac{\pi}{2}\right]$ and $u(x) > u(0) = 0$ on $\left(0, \frac{\pi}{2}\right)$.

By step 3, $\psi'(x) = \frac{u(x)}{x\sin(x)\cos(x)} > 0$ on $\left(0, \frac{\pi}{2}\right)$. Extending $\psi$ continuously to $\left[0, \frac{\pi}{2}\right)$ via $\psi(0) := 0$ (justified by step 2), $\psi$ is strictly increasing on $\left[0, \frac{\pi}{2}\right)$, whence $\psi(x) > \psi(0) = 0$ for all $x \in \left(0, \frac{\pi}{2}\right)$. Exponentiating yields $\cos(x) < \left(\frac{\sin(x)}{x}\right)^3$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
