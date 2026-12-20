---
dg-publish: true
---
Let $p, q, r \in \mathbb{Q}$ be rational numbers with $q \neq 0$ and non-zero real constants $a, b \in \mathbb{R} \setminus \{0\}$. Consider the differential binomial primitive:
$$
\begin{gather}
I = \int x^p (a + b x^q)^r \, dx \tag{1}
\end{gather}
$$
on an interval where the integrand is real-valued and continuous. 

Apply the algebraic substitution $z = x^q$. The differential is $dz = q x^{q-1} \, dx$, which yields:
$$
\begin{gather}
dx = \frac{1}{q} z^{\frac{1}{q} - 1} \, dz \tag{2}
\end{gather}
$$
Substituting $x = z^{1/q}$ and step 2 into the integral of step 1 transforms $I$ into:
$$
\begin{gather}
I = \frac{1}{q} \int z^{\frac{p}{q}} (a + b z)^r z^{\frac{1}{q} - 1} \, dz = \frac{1}{q} \int z^{\frac{p + 1}{q} - 1} (a + b z)^r \, dz \tag{3}
\end{gather}
$$
Define the rational parameter:
$$
\begin{gather}
m := \frac{p + 1}{q} - 1 \in \mathbb{Q} \tag{4}
\end{gather}
$$
so that the integral reduces to:
$$
\begin{gather}
I = \frac{1}{q} \int z^m (a + b z)^r \, dz \tag{5}
\end{gather}
$$
Notice that:
$$
\begin{gather}
m + 1 = \frac{p + 1}{q} \tag{6}
\end{gather}
$$

---
# Proposition 1
Assume $r \in \mathbb{Z}$. 
Under this condition, $(a + b z)^r$ is a rational function of $z$ (if $r \ge 0$, it is a polynomial; if $r < 0$, it is a reciprocal power of a polynomial). 

Let $m = \frac{u}{v}$ with $u \in \mathbb{Z}$ and $v \in \mathbb{N}_{\ge 1}$ being coprime integers. Substitute:
$$
\begin{gather}
z = t^v, \quad dz = v t^{v - 1} \, dt \tag{7}
\end{gather}
$$
Substituting step 7 into the integral of step 5 gives:
$$
\begin{gather}
\int z^m (a + b z)^r \, dz = \int (t^v)^{\frac{u}{v}} (a + b t^v)^r \cdot v t^{v - 1} \, dt = v \int t^{u + v - 1} (a + b t^v)^r \, dt \tag{8}
\end{gather}
$$
Because $u, v, r \in \mathbb{Z}$, the integrand $t^{u + v - 1} (a + b t^v)^r$ is a pure rational function of $t$. By the Partial Fraction Decomposition Theorem, its primitive is expressible in terms of elementary functions. In terms of the original variable $x$, setting $x = t^N$ where $N$ is the common denominator of $p$ and $q$ rationalizes the original differential binomial directly.

---
# Proposition 2
Assume $\frac{p + 1}{q} \in \mathbb{Z}$, which is equivalent to $m \in \mathbb{Z}$.
Let $r = \frac{k}{s}$ where $k \in \mathbb{Z}, s \in \mathbb{N}_{\ge 1}$, and $\gcd(k, s) = 1$. Apply the substitution:
$$
\begin{gather}
a + b z = t^s \tag{9}
\end{gather}
$$
From step 9, isolate $z$:
$$
\begin{gather}
z = \frac{t^s - a}{b} \tag{10}
\end{gather}
$$
Differentiating step 10 with respect to $t$ yields the differential:
$$
\begin{gather}
dz = \frac{s t^{s - 1}}{b} \, dt \tag{11}
\end{gather}
$$
Substituting equations 9, 10, and 11 into the integral of step 5 produces:
$$
\begin{gather}
\int z^m (a + b z)^r \, dz = \int \left( \frac{t^s - a}{b} \right)^m (t^s)^{\frac{k}{s}} \cdot \frac{s t^{s - 1}}{b} \, dt = \frac{s}{b^{m+1}} \int (t^s - a)^m t^{k + s - 1} \, dt \tag{12}
\end{gather}
$$
Because $m \in \mathbb{Z}$ and $k, s \in \mathbb{Z}$, the expression $(t^s - a)^m t^{k + s - 1}$ is a rational function of $t$. Thus, the primitive can be integrated in elementary functions.

---
# Proposition 3
Assume $\frac{p + 1}{q} + r \in \mathbb{Z}$, which is equivalent to $m + r + 1 \in \mathbb{Z}$.
Rewrite the integrand of step 5 by factoring out $z^r$ from the binomial factor:
$$
\begin{gather}
z^m (a + b z)^r = z^m \left[ z \left( \frac{a}{z} + b \right) \right]^r = z^{m + r} \left( a z^{-1} + b \right)^r \tag{13}
\end{gather}
$$
Let $r = \frac{k}{s}$ with $k \in \mathbb{Z}, s \in \mathbb{N}_{\ge 1}$, and $\gcd(k, s) = 1$. Substitute:
$$
\begin{gather}
a z^{-1} + b = t^s \tag{14}
\end{gather}
$$
From step 14, isolate $z$:
$$
\begin{gather}
\frac{a}{z} = t^s - b \implies z = \frac{a}{t^s - b} \tag{15}
\end{gather}
$$
Differentiating step 15 yields the differential:
$$
\begin{gather}
dz = -\frac{a s t^{s - 1}}{(t^s - b)^2} \, dt \tag{16}
\end{gather}
$$
Substituting equations 13, 15, and 16 into the integral of step 5 demonstrates:
$$
\begin{gather}
\int z^m (a + b z)^r \, dz = \int \left( \frac{a}{t^s - b} \right)^{m + r} (t^s)^{\frac{k}{s}} \left( -\frac{a s t^{s - 1}}{(t^s - b)^2} \right) dt = -a^{m + r + 1} s \int \frac{t^{k + s - 1}}{(t^s - b)^{m + r + 2}} \, dt \tag{17}
\end{gather}
$$
Because $m + r + 1 \in \mathbb{Z}$, the exponent $m + r + 2$ is an integer. Consequently, the integrand in step 17 is a rational function of $t$, ensuring that the primitive is expressible in terms of elementary functions.

---
# Proposition 4 (Necessity — Cited Result)
Propositions 1–3 complete the proof of **sufficiency**: whenever at least one of $r$, $\frac{p+1}{q}$, or $\frac{p+1}{q} + r$ is an integer, the differential binomial primitive reduces to a rational integral and is therefore elementary.

The **converse (necessity)**—that if none of these three numbers is an integer, then $\int x^p (a + b x^q)^r \, dx$ cannot be expressed in terms of elementary functions—is a classical theorem of Pafnuty Chebyshev (1853), proved via Liouville's Theorem on integration in finite terms applied to the differential field extension generated by $z = x^q$, $z^m$, and $(a + b z)^r$ (equivalently, the algebraic curve $y^N = z^{Nm}(a + b z)^{Nr}$, where $N$ is a common denominator of $m$ and $r$). A full proof of necessity lies beyond the scope of real differential calculus and is cited here without proof.
$$
\begin{gather}
\textbf{Q.E.D. (Sufficiency)}
\end{gather}
$$
