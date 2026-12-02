---
dg-publish: true
---
Let $E \subseteq \mathbb{R}^m$ be path-connected, let $f : E \to \mathbb{R}$ be continuous on $E$, and let $a, b \in E$ satisfy $f(a) = A$ and $f(b) = B$. Let $C \in \mathbb{R}$ lie between $A$ and $B$.

If $C = A$, setting $c := a \in E$ gives $f(c) = A = C$; if $C = B$, setting $c := b \in E$ gives $f(c) = B = C$. Assume henceforth that $C$ lies strictly between $A$ and $B$. Because $E$ is path-connected, there exists a continuous path $\Gamma : [0, 1] \to E$ such that $\Gamma(0) = a$ and $\Gamma(1) = b$. Define the composite function $g : [0, 1] \to \mathbb{R}$ by
$$g(t) := (f \circ \Gamma)(t) = f(\Gamma(t)), \qquad t \in [0, 1]. \tag{1}$$
By the continuity of compositions (Part 3 of [[Proof of the Local Properties of Continuous Mappings in R^m]]), $g$ is continuous on $[0, 1]$, with endpoint values
$$g(0) = f(\Gamma(0)) = f(a) = A, \qquad g(1) = f(\Gamma(1)) = f(b) = B. \tag{2}$$
Applying `The Darboux Intermediate-Value Theorem` ([[Chapter 2 - Properties of Continuous Functions|Module 4, Chapter 2]]) to the continuous real-valued function $g$ on $[0, 1]$ with step 2 guarantees the existence of $\gamma \in [0, 1]$ such that
$$g(\gamma) = C. \tag{3}$$
Define $c := \Gamma(\gamma) \in E$. By steps 1 and 3, $f(c) = f(\Gamma(\gamma)) = g(\gamma) = C$.

$$\textbf{Q.E.D.}$$
