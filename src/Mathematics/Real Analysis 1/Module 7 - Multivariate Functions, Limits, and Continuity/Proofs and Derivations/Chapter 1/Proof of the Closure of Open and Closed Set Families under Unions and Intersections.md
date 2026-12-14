---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 1$. A subset $G \subseteq \mathbb{R}^m$ is open if for every $x \in G$ there exists $\delta > 0$ such that $B(x; \delta) \subseteq G$; in particular, $\emptyset$ is vacuously open and $\mathbb{R}^m$ is open. A subset $F \subseteq \mathbb{R}^m$ is closed if $\mathbb{R}^m \setminus F$ is open.

---
# Proposition 1

Let $\{G_\alpha\}_{\alpha \in A}$ be an arbitrary family of open subsets of $\mathbb{R}^m$, and define
$$G := \bigcup_{\alpha \in A} G_\alpha. \tag{1}$$
- **Case $A = \emptyset$ or $G = \emptyset$:** If $A = \emptyset$, the union in step 1 is empty, so $G = \emptyset$. In either case, $G = \emptyset$ contains no elements, so the openness condition holds vacuously and $G$ is open.
- **Case $G \neq \emptyset$:** Let $x \in G$ be arbitrary. By definition of the union in step 1, there exists an index $\alpha_0 \in A$ such that $x \in G_{\alpha_0}$. Because $G_{\alpha_0}$ is open, there exists $\delta > 0$ such that
  $$B(x; \delta) \subseteq G_{\alpha_0}. \tag{2}$$
  Since $G_{\alpha_0} \subseteq \bigcup_{\alpha \in A} G_\alpha = G$, step 2 implies $B(x; \delta) \subseteq G$. Because $x \in G$ was arbitrary, $G$ is open.

---
# Proposition 2

Let $n \in \mathbb{N}$ with $n \ge 1$, let $G_1, \dots, G_n$ be open subsets of $\mathbb{R}^m$, and define
$$G := \bigcap_{i=1}^n G_i. \tag{3}$$
- **Case $G = \emptyset$:** The empty set $\emptyset$ is vacuously open.
- **Case $G \neq \emptyset$:** Let $x \in G$ be arbitrary. Then $x \in G_i$ for every $i \in \{1, \dots, n\}$. Because each $G_i$ is open, for each $i \in \{1, \dots, n\}$ there exists $\delta_i > 0$ such that
  $$B(x; \delta_i) \subseteq G_i. \tag{4}$$
  Define
  $$\delta := \min_{1 \le i \le n} \delta_i. \tag{5}$$
  Because $\{1, \dots, n\}$ is finite and non-empty ($n \ge 1$) and $\delta_i > 0$ for each $i$, it follows that $\delta > 0$. Furthermore, $\delta \le \delta_i$ for every $i \in \{1, \dots, n\}$, so any $y \in B(x; \delta)$ satisfies $d(x, y) < \delta \le \delta_i$, meaning $B(x; \delta) \subseteq B(x; \delta_i)$. Combining this inclusion with step 4 gives $B(x; \delta) \subseteq G_i$ for all $i \in \{1, \dots, n\}$, and hence
  $$B(x; \delta) \subseteq \bigcap_{i=1}^n G_i = G. \tag{6}$$
  Because $x \in G$ was arbitrary, $G$ is open.

---
# Proposition 3

Let $\{F_\alpha\}_{\alpha \in A}$ be an arbitrary family of closed subsets of $\mathbb{R}^m$, and define
$$F := \bigcap_{\alpha \in A} F_\alpha. \tag{7}$$
If $A = \emptyset$, the intersection within $\mathbb{R}^m$ is $F = \mathbb{R}^m$, whose complement $\mathbb{R}^m \setminus \mathbb{R}^m = \emptyset$ is open, so $F$ is closed.

Assume $A \neq \emptyset$. For each $\alpha \in A$, the complement $G_\alpha := \mathbb{R}^m \setminus F_\alpha$ is open because $F_\alpha$ is closed. By De Morgan's law applied to step 7,
$$\mathbb{R}^m \setminus F = \mathbb{R}^m \setminus \bigcap_{\alpha \in A} F_\alpha = \bigcup_{\alpha \in A} (\mathbb{R}^m \setminus F_\alpha) = \bigcup_{\alpha \in A} G_\alpha. \tag{8}$$
By Proposition 1, the arbitrary union $\bigcup_{\alpha \in A} G_\alpha$ is open. Step 8 therefore shows that $\mathbb{R}^m \setminus F$ is open, so $F$ is closed.

---
# Proposition 4

Let $n \in \mathbb{N}$ with $n \ge 1$, let $F_1, \dots, F_n$ be closed subsets of $\mathbb{R}^m$, and define
$$F := \bigcup_{i=1}^n F_i. \tag{9}$$
For each $i \in \{1, \dots, n\}$, the complement $G_i := \mathbb{R}^m \setminus F_i$ is open because $F_i$ is closed. By De Morgan's law applied to step 9,
$$\mathbb{R}^m \setminus F = \mathbb{R}^m \setminus \bigcup_{i=1}^n F_i = \bigcap_{i=1}^n (\mathbb{R}^m \setminus F_i) = \bigcap_{i=1}^n G_i. \tag{10}$$
By Proposition 2, the finite intersection $\bigcap_{i=1}^n G_i$ is open. Step 10 therefore shows that $\mathbb{R}^m \setminus F$ is open, so $F$ is closed.

$$\textbf{Q.E.D.}$$
