---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $\tau : \mathcal{L}(V) \to \mathbb{F}$ be a linear functional ($\tau \in (\mathcal{L}(V))'$, [[Chapter 6 - Duality]]) satisfying the cyclicity property $\tau(AB) = \tau(BA)$ for all $A, B \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $\tau(T) := 3 \operatorname{tr} T$—which is linear, satisfies $\tau(AB) = 3\operatorname{tr}(AB) = 3\operatorname{tr}(BA) = \tau(BA)$, and obeys $\tau(T) = c \operatorname{tr} T$ with $c = \frac{1}{2}\tau(I_V) = 3$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Step 1 (Boundary Cases: $n = 0$ and $n = 1$)
- **Case $n = 0$:** Here $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$. By linearity of $\tau$, $\tau(0_{\mathcal{L}(V)}) = 0_{\mathbb{F}} = c \operatorname{tr}(0_{\mathcal{L}(V)})$ holds for every $c \in \mathbb{F}$ (in particular, $c = 0_{\mathbb{F}}$).
- **Case $n = 1$:** Let $(v_1)$ be a basis of $V$ ([[Chapter 2 - Bases]]). For every $T \in \mathcal{L}(V)$, $\mathcal{M}(T, (v_1)) = (\operatorname{tr} T)$ ([[Chapter 3 - Matrices]]), so $T = (\operatorname{tr} T) I_V$. By linearity of $\tau$, $\tau(T) = (\operatorname{tr} T) \tau(I_V) = c \operatorname{tr} T$ with $c := \tau(I_V)$.

Assume henceforth that $n \ge 1$ (including $n = 1$ under the unified argument below).

---
### Step 2 (Decomposition into a Traceless Operator and a Scalar Multiple of $I_V$)
Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero and $n \ge 1$, the scalar $n \cdot 1_{\mathbb{F}}$ is nonzero in $\mathbb{F}$. Define
$$
\begin{gather}
c := \frac{\tau(I_V)}{n \cdot 1_{\mathbb{F}}} \in \mathbb{F}. \tag{1}
\end{gather}
Fix an arbitrary operator $T \in \mathcal{L}(V)$ and define its traceless part
$$
\begin{gather}
S := T - \frac{\operatorname{tr} T}{n \cdot 1_{\mathbb{F}}} I_V \in \mathcal{L}(V). \tag{2}
\end{gather}
Because $\operatorname{tr}(I_V) = n \cdot 1_{\mathbb{F}}$, linearity of the trace gives
$$
\begin{gather}
\operatorname{tr} S = \operatorname{tr} T - \frac{\operatorname{tr} T}{n \cdot 1_{\mathbb{F}}} \operatorname{tr}(I_V) = \operatorname{tr} T - \operatorname{tr} T = 0_{\mathbb{F}}. \tag{3}
\end{gather}

---
### Step 3 (Vanishing on Commutators and Deduction of Scalar Proportionality)
By step 3 and [[Proof of Albert-Muckenhoupt-Shoda Commutator Characterization of Traceless Operators]], there exist operators $A, B \in \mathcal{L}(V)$ such that $S = [A, B] = AB - BA$. Using linearity of $\tau$ and the cyclicity hypothesis $\tau(AB) = \tau(BA)$ yields
$$
\begin{gather}
\tau(S) = \tau(AB - BA) = \tau(AB) - \tau(BA) = 0_{\mathbb{F}}. \tag{4}
\end{gather}
Substituting step 2 into step 4 and applying linearity of $\tau$ together with step 1 produces
$$
\begin{gather}
0_{\mathbb{F}} = \tau(S) = \tau(T) - \frac{\operatorname{tr} T}{n \cdot 1_{\mathbb{F}}} \tau(I_V) = \tau(T) - c \operatorname{tr} T, \tag{5}
\end{gather}
whence $\tau(T) = c \operatorname{tr} T$ for every $T \in \mathcal{L}(V)$.

---
### Step 4 (Uniqueness of the Scaling Constant and Normalization)
Suppose $c' \in \mathbb{F}$ also satisfies $\tau(T) = c' \operatorname{tr} T$ for all $T \in \mathcal{L}(V)$. Evaluating at $T = I_V$ gives
$$
\begin{gather}
c' (n \cdot 1_{\mathbb{F}}) = c' \operatorname{tr}(I_V) = \tau(I_V) = c \operatorname{tr}(I_V) = c (n \cdot 1_{\mathbb{F}}). \tag{6}
\end{gather}
Because $n \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ in $\mathbb{F}$, step 6 forces $c' = c$. In particular, if $\tau$ satisfies the normalization $\tau(I_V) = n \cdot 1_{\mathbb{F}}$, then step 1 yields $c = 1_{\mathbb{F}}$, so $\tau = \operatorname{tr}$.
$$\textbf{Q.E.D.}$$
