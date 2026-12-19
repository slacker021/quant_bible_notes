---
dg-publish: true
---
Let $S^1 := \{(u, v) \in \mathbb{R}^2 \mid u^2 + v^2 = 1\}$ be the unit circle in the Euclidean plane. For any $x \in \mathbb{R}$, let $P(x) = (\cos x, \sin x)$ be the terminal point of an oriented arc of length $|x|$ along $S^1$ initiated from $A = (1, 0)$.

---
# Theorem 1
By definition of the circular trigonometric functions, the point $P(x)$ lies on the unit circle $S^1$ for every $x \in \mathbb{R}$.

Substituting the coordinates $u = \cos x$ and $v = \sin x$ into the defining algebraic equation of $S^1$ yields:
$$
\begin{gather}
u^2 + v^2 = 1 \implies \cos^2 x + \sin^2 x = 1 \quad \forall x \in \mathbb{R} \tag{1}
\end{gather}
$$
---
# Theorem 2
Let $x \in \mathbb{R} \setminus \left\{\frac{\pi}{2} + k\pi \ \middle|\ k \in \mathbb{Z}\right\}$, so that $\cos x \neq 0$.

Dividing both sides of the Pythagorean identity in step 1 by the non-zero quantity $\cos^2 x > 0$ yields:
$$
\begin{gather}
\frac{\cos^2 x}{\cos^2 x} + \frac{\sin^2 x}{\cos^2 x} = \frac{1}{\cos^2 x} \tag{2}
\end{gather}
$$
By definition of the tangent and secant functions on $\{x \in \mathbb{R} \mid \cos x \neq 0\}$, $\tan x := \frac{\sin x}{\cos x}$ and $\sec x := \frac{1}{\cos x}$. Substituting these into step 2 gives:
$$
\begin{gather}
1 + \tan^2 x = \sec^2 x \tag{3}
\end{gather}
$$
---
# Theorem 3
Let $x \in \mathbb{R}$, and set $(u, v) := P(x) = (\cos x, \sin x)$. If $x = 0$, then $-x = 0$ and $P(-0) = P(0) = (1, 0) = (1, -0) = (u, -v)$. For $x \neq 0$, the points $P(x)$ and $P(-x) = (\cos(-x), \sin(-x))$ are the terminal points of arcs of equal length $|x|$ initiated from $A = (1, 0)$ along $S^1$ with opposite orientations (one counterclockwise and the other clockwise). Because $S^1$ and the initial point $A = (1, 0)$ are symmetric across the horizontal Cartesian $u$-axis, $P(-x)$ is the geometric reflection of $P(x) = (u, v)$ across the $u$-axis.

Reflecting $(u, v)$ across the $u$-axis preserves its horizontal coordinate while negating its vertical coordinate, so in all cases:
$$
\begin{gather}
P(-x) = (u, -v) = (\cos x, -\sin x) \tag{4}
\end{gather}
$$
Equating the coordinates of $P(-x) = (\cos(-x), \sin(-x))$ with step 4 yields the parity identities:
$$
\begin{gather}
\cos(-x) = \cos x \quad \text{and} \quad \sin(-x) = -\sin x \tag{5}
\end{gather}
$$
For any $x \in \mathbb{R} \setminus \left\{\frac{\pi}{2} + k\pi \ \middle|\ k \in \mathbb{Z}\right\}$, step 5 implies $\cos(-x) = \cos x \neq 0$, so $\tan(-x)$ is well-defined. By the quotient definition of the tangent function:
$$
\begin{gather}
\tan(-x) = \frac{\sin(-x)}{\cos(-x)} = \frac{-\sin x}{\cos x} = -\tan x \tag{6}
\end{gather}
$$
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
