---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}$ and $W = \mathbb{F}^2$ as [[Proof of Algebraic Properties of Fn|coordinate vector spaces]] over $\mathbb{F}$ with the injective map $T(x) := (x, 0_{\mathbb{F}})$—which satisfies $T \in \mathcal{L}(\mathbb{F}, \mathbb{F}^2)$ and $\operatorname{null} T = \{0_{\mathbb{F}}\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($V = \{0_V\}$)
Suppose first that $V = \{0_V\}$. Because $V$ contains only the element $0_V$, every pair $u, v \in V$ satisfies $u = 0_V = v$, so $Tu = Tv$ immediately implies $u = v$; thus $T$ is [[Chapter 2 - Null Spaces and Ranges|injective]]. Simultaneously, because [[Proof that the Null Space Is a Subspace|the null space is a subspace]] by [[Proof of the Subspace Criterion|the subspace criterion]], it follows that $0_V \in \operatorname{null} T$, whence $\{0_V\} \subseteq \operatorname{null} T \subseteq V = \{0_V\}$, forcing $\operatorname{null} T = \{0_V\}$. Both conditions of the equivalence therefore hold when $V = \{0_V\}$.

---
### Forward Direction ($T$ Injective $\implies \operatorname{null} T = \{0_V\}$)
Assume that $T$ is [[Chapter 2 - Null Spaces and Ranges|injective]]. Because [[Proof that the Null Space Is a Subspace|the null space is a subspace]] by [[Proof of the Subspace Criterion|the subspace criterion]], $0_V \in \operatorname{null} T$, whence $\{0_V\} \subseteq \operatorname{null} T$.

To prove the reverse inclusion, let $v \in \operatorname{null} T$ be arbitrary. By definition of the [[Chapter 2 - Null Spaces and Ranges|null space]] and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]]:
$$
\begin{gather}
Tv = 0_W = T(0_V) \tag{1}
\end{gather}
$$
Because $T$ is injective, step 1 forces $v = 0_V$, so $v \in \{0_V\}$. Hence $\operatorname{null} T \subseteq \{0_V\}$, establishing $\operatorname{null} T = \{0_V\}$.

---
### Converse Direction ($\operatorname{null} T = \{0_V\} \implies T$ Injective)
Assume conversely that $\operatorname{null} T = \{0_V\}$. Let $u, v \in V$ be arbitrary vectors satisfying $Tu = Tv$. By [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]], $Tv$ possesses a unique additive inverse $-Tv \in W$ and $v$ possesses a unique additive inverse $-v \in V$. Adding $-Tv$ to both sides of $Tu = Tv$, applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of additive inverses]] ($-Tv = T(-v)$), and applying [[Chapter 1 - Vector Space of Linear Maps|additivity]] of $T$ produces:
$$
\begin{gather}
0_W = Tu + (-Tv) = Tu + T(-v) = T(u + (-v)) = T(u - v) \tag{2}
\end{gather}
$$
Step 2 places $u - v \in \operatorname{null} T$. Because $\operatorname{null} T = \{0_V\}$, this forces $u - v = 0_V$. Substituting $u - v = 0_V$ and applying commutativity and associativity of addition together with the additive identity and inverse axioms in $V$ yields:
$$
\begin{gather}
u = u + 0_V = u + ((-v) + v) = (u - v) + v = 0_V + v = v \tag{3}
\end{gather}
$$
Because $Tu = Tv$ forces $u = v$ in step 3 for all $u, v \in V$, $T$ is [[Chapter 2 - Null Spaces and Ranges|injective]].
$$\textbf{Q.E.D.}$$