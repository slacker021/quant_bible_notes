---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 1$, let $a = (a^1, \dots, a^m) \in \mathbb{R}^m$, and let $r > 0$. Denote by $d$ the Euclidean metric on $\mathbb{R}^m$, and by $\|y\|_2 := d(y, 0)$ the Euclidean norm on $\mathbb{R}^m$.

# Part 1

Let $B$ denote either $B(a; r)$ or $\overline{B}(a; r)$. Both sets are non-empty since $a \in B$. Let $x_0, x_1 \in B$ be arbitrary, and define the straight-line path $\Gamma : [0, 1] \to \mathbb{R}^m$ by
$$\Gamma(t) := (1 - t)x_0 + t x_1, \qquad t \in [0, 1]. \tag{1}$$
Each coordinate $\Gamma^i(t) = (1 - t)x_0^i + t x_1^i$ ($1 \le i \le m$) is an affine function of $t$, hence continuous on $[0, 1]$, so $\Gamma$ is continuous on $[0, 1]$ with $\Gamma(0) = x_0$ and $\Gamma(1) = x_1$. For any $t \in [0, 1]$, writing $\Gamma(t) - a = (1 - t)(x_0 - a) + t(x_1 - a)$ and applying Minkowski's inequality (the triangle inequality for $\|\cdot\|_2$) and positive homogeneity yields
$$d(\Gamma(t), a) = \|(1 - t)(x_0 - a) + t(x_1 - a)\|_2 \le (1 - t)\|x_0 - a\|_2 + t\|x_1 - a\|_2 = (1 - t)d(x_0, a) + t d(x_1, a). \tag{2}$$
If $B = B(a; r)$, then $d(x_0, a) < r$ and $d(x_1, a) < r$; since $1 - t \ge 0$, $t \ge 0$, and $(1 - t) + t = 1$, step 2 gives $d(\Gamma(t), a) < (1 - t)r + t r = r$, so $\Gamma(t) \in B(a; r)$. Similarly, if $B = \overline{B}(a; r)$, then $d(x_0, a) \le r$ and $d(x_1, a) \le r$ imply $d(\Gamma(t), a) \le r$, so $\Gamma(t) \in \overline{B}(a; r)$. Thus both $B(a; r)$ and $\overline{B}(a; r)$ are path-connected. Because $B(a; r)$ is also open (Part 1 of [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres]]), $B(a; r)$ is a domain in $\mathbb{R}^m$.

---

# Part 2

Assume $m \ge 2$, and consider the closed upper hemisphere $S_+(a; r) := \{x \in S(a; r) \mid x^m \ge a^m\}$. Define the north pole
$$p_+ := (a^1, \dots, a^{m-1}, a^m + r) \in \mathbb{R}^m. \tag{3}$$
Since $d(p_+, a) = r$ and $p_+^m = a^m + r > a^m$, $p_+ \in S_+(a; r)$, so $S_+(a; r)$ is non-empty. Let $x \in S_+(a; r)$ be arbitrary, and define $L_x : [0, 1] \to \mathbb{R}^m$ by $L_x(t) := (1 - t)x + t p_+$. By step 3, the $m$-th coordinate of $L_x(t) - a$ satisfies
$$L_x^m(t) - a^m = (1 - t)(x^m - a^m) + t(p_+^m - a^m) = (1 - t)(x^m - a^m) + t r. \tag{4}$$
Since $x^m \ge a^m$ and $r > 0$, step 4 gives $L_x^m(t) - a^m \ge t r > 0$ for every $t \in (0, 1]$, which implies $d(L_x(t), a) \ge L_x^m(t) - a^m > 0$ for $t \in (0, 1]$. For $t = 0$, $L_x(0) = x \in S(a; r)$, so $d(L_x(0), a) = r > 0$. Hence $d(L_x(t), a) > 0$ for all $t \in [0, 1]$. Define $\Gamma_x : [0, 1] \to \mathbb{R}^m$ by
$$\Gamma_x(t) := a + r \frac{(1 - t)(x - a) + t(p_+ - a)}{d((1 - t)x + t p_+, a)} = a + r \frac{L_x(t) - a}{d(L_x(t), a)}, \qquad t \in [0, 1]. \tag{5}$$
Because $L_x(t)$ and $d(L_x(t), a)$ are continuous on $[0, 1]$ with $d(L_x(t), a) > 0$, each coordinate of $\Gamma_x$ is continuous on $[0, 1]$ (Part 5 of [[Proof of the Local Properties of Continuous Mappings in R^m]]), so $\Gamma_x$ is continuous on $[0, 1]$. Moreover, for every $t \in [0, 1]$,
$$d(\Gamma_x(t), a) = r \frac{\|L_x(t) - a\|_2}{d(L_x(t), a)} = r, \qquad \Gamma_x^m(t) - a^m = r \frac{L_x^m(t) - a^m}{d(L_x(t), a)} \ge 0, \tag{6}$$
using step 4. Thus $\Gamma_x([0, 1]) \subseteq S_+(a; r)$ by steps 5 and 6, with $\Gamma_x(0) = a + r \frac{x - a}{r} = x$ and $\Gamma_x(1) = a + r \frac{p_+ - a}{r} = p_+$.

Now let $x_0, x_1 \in S_+(a; r)$ be arbitrary. Concatenating $\Gamma_{x_0}$ (from $x_0$ to $p_+$) with the reversed path $t \mapsto \Gamma_{x_1}(1 - t)$ (from $p_+$ to $x_1$) on $[0, 1]$—precisely as in Part 2 of [[Proof of the Preservation and Union of Path-Connected Sets]]—yields a continuous path in $S_+(a; r)$ joining $x_0$ to $x_1$. Therefore $S_+(a; r)$ is path-connected.

---

# Part 3

Assume $m \ge 2$. Define the closed lower hemisphere $S_-(a; r) := \{x \in S(a; r) \mid x^m \le a^m\}$. The reflection map $\rho : \mathbb{R}^m \to \mathbb{R}^m$ given by $\rho(x^1, \dots, x^{m-1}, x^m) := (x^1, \dots, x^{m-1}, 2a^m - x^m)$ is continuous and maps $S_+(a; r)$ onto $S_-(a; r)$, so $S_-(a; r) = \rho(S_+(a; r))$ is path-connected by Part 2 and Part 1 of [[Proof of the Preservation and Union of Path-Connected Sets]]. Every $x \in S(a; r)$ satisfies either $x^m \ge a^m$ or $x^m \le a^m$, whence
$$S(a; r) = S_+(a; r) \cup S_-(a; r). \tag{7}$$
Because $m \ge 2$, the equatorial point $q := (a^1 + r, a^2, \dots, a^m)$ satisfies $d(q, a) = r$ and $q^m = a^m$, so $q \in S_+(a; r) \cap S_-(a; r) \neq \emptyset$. By step 7 and Part 2 of [[Proof of the Preservation and Union of Path-Connected Sets]], $S(a; r)$ is path-connected. (Compactness of $S(a; r)$ follows from the Heine–Borel theorem, since $S(a; r)$ is closed by Part 3 of [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres]] and bounded by $S(a; r) \subseteq \overline{B}(a; r)$.)

$$\textbf{Q.E.D.}$$
