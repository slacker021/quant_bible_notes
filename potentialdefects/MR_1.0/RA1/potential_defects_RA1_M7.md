# Potential Defects & Deferral Log — Real Analysis 1, Module 7 (`MR_1.0`)

Consolidated findings from the `@swarm` Tier 3 adversarial proof audits, Tier 3 Lean 4 formalizations (30/30 certificates compiled with zero `sorry`), and Tier 4 editorial passes for **Module 7 — Multivariate Functions, Limits, and Continuity**.

---

## Chapter 1 — The Space $\mathbb{R}^m$ and the Most Important Classes of Its Subsets

### Confirmed Minor Defects (`DEFECT_CONFIRMED`, 2 of 12 proofs)
1. **`Proof of the Closedness of Closure and Boundary and Relative Openness.md` (`c1-p05-closure`):**
   - **Prop 2 (lines 27, 35):** Misstates $\partial E$ as "defined as" the open-ball intersection characterization rather than bridging from Chapter 1's interior/exterior definition.
   - **Prop 1 (lines 10, 20) & Prop 2 (line 29):** Unjustified neighborhood ↔ open-ball reduction; omits trivial $x \in A \implies x \in \overline{A}$ branch in Prop 2 converse.
   - **Shared upstream:** Invokes the unproved deleted-neighborhood $\iff$ infinite-intersection characterization of limit points.
2. **`Proof of the Heine-Borel Characterization of Compactness in R^m.md` (`c1-p10-heine`):**
   - **Line 17:** Asserts $K \subseteq B(0; R)$ from boundedness without justifying recentering from an arbitrary ball $K \subseteq B(a; r)$ (via $R := d(0, a) + r$).
   - **Lines 8, 34:** Inline LaTeX inside `[[...]]` backlink aliases (`$\mathbb{R}^m$`, `$m$`).

### Non-Critical Deferred Polish (Chapter 1)
- Recurring minor style items across Chapter 1 proofs: single-line `$$...$$` display wrappers instead of multi-line `$$` blocks; occasional missing `m \ge 1` explicit declaration; missing backlinks for metric axioms / openness of balls; occasional inline LaTeX inside `[[...]]` backlink aliases (`p11`, `p12`).
- `p09` (`Compactness of a Closed m-Dimensional Interval.md`): line 9 says `"partitions"` rather than `"decomposes into not necessarily disjoint or distinct sub-blocks"`.
- Chapter 1 Editorial (`c1-editor`): line 334 aside states a dead-end inequality before the working bound (optional tightening).

---

## Chapter 2 — Limits and Continuity of Functions of Several Variables

### Confirmed Defects (`DEFECT_CONFIRMED`, 6 of 18 proofs)
1. **`Proof of the Boundary-Crossing Theorem for Paths in R^m.md` (`c2-p01-bdy`):**
   - **Structural (missing statement):** Chapter 2 lacks the theorem statement box for the Boundary-Crossing Theorem (leaving the proof orphaned within M7; referenced by Module 8).
   - **Minor logical gaps:** Line 21 asserts $\partial B(0; r) = S(0; r)$ without proof; lines 17–18 use openness of $\operatorname{int}(M)$ and $\operatorname{ext}(M)$ without prior proposition; line 6 omits one-clause warrant for $\operatorname{int}(M) \cap \operatorname{ext}(M) = \emptyset$.
2. **`Proof of the Global Properties of Continuous Mappings on Compact Sets.md` (`c2-p09-global`):**
   - **Lines 10, 21:** Misattributed backlink warrants (cites `Heine-Borel` instead of the compactness definition, and `Local Properties` instead of pointwise continuity definition) and inline LaTeX inside `[[...]]` aliases.
3. **`Proof of the Local Properties of Continuous Mappings in R^m.md` (`c2-p11-local`):**
   - **Step 14 (lines 113–117):** False strict inequality `<` instead of `≤` in $|1/g(x) - 1/g(a)| < \frac{2}{|g(a)|^2}|g(x) - g(a)|$ — fails at $x = a$ where both sides are $0$.
4. **`Proof of the Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres.md` (`c2-p13-balls`):**
   - **Chapter 2 Warning (line 474):** Falsely states `"Thus $m \ge 2$ is strictly required in parts 2 and 3."` For $m = 1$, $S_+(0; 1) = \{1\}$ is a singleton and therefore path-connected; $m \ge 2$ is strictly required only in part 3.
5. **`Proof of the Preservation and Union of Path-Connected Sets.md` (`c2-p14-union`):**
   - **Part 2 (Ch2 line 452, Proof line 16):** Missing non-emptiness hypothesis $A \neq \emptyset$ on the index set (under the ambient convention, $\bigcap_{\alpha \in \emptyset} E_\alpha = \mathbb{R}^m \neq \emptyset$ while $\bigcup_{\alpha \in \emptyset} E_\alpha = \emptyset$, which is not path-connected). *Fixed explicitly in Lean 4 formalization `PathConnectedPreservationUnion.lean` with `[Nonempty ι]`.*
6. **`Proof of the Sublevel, Level, and Coercive Compactness Properties of Continuous Functions.md` (`c2-p16-sublvl`):**
   - **Line 48:** Broken wikilink (`Proof of the Heine-Borel Characterization of Compact Sets in R^m` → should be `Compactness`).
   - **Line 26:** Inline LaTeX inside `[[...]]` backlink alias.
   - **Line 36 & Ch2 line 302:** Signed divergence $\lim_{x \to \infty} f(x) = +\infty$ invoked without its explicit quantifier definition in Chapter 2.
   - **Lines 48, 50:** Internal label mismatch (`Proposition 1/2/3` vs `"Part 2"`).

### Non-Critical Deferred Polish (Chapter 2)
- Recurring minor style items: single-line `$$...$$` display wrappers; inline LaTeX in backlink aliases (`p02`, `p03`, `p13`, `p16`); occasional missing backlinks or explicit `m, n \ge 1` declarations; `d` overloaded across $\mathbb{R}^m, \mathbb{R}^n$.
- `p05` (`Oscillation Superlevel`): Ch2 states $f : \mathbb{R}^m \to \mathbb{R}$ while proof uses $f : \mathbb{R}^m \to \mathbb{R}^n$.
- `p06` (`Double and Iterated Limits`): minor domain bridge between $U \setminus \{(a^1, a^2)\}$ and $E_1 \times E_2$.
- `p07` (`Coordinatewise Continuity`): isolated-point continuity holds *trivially*, not *vacuously*, under the non-punctured $\varepsilon$–$\delta$ definition.
- `c2-editor`: split dense `Non-Existence for g_2 and Φ` paragraph into two bulleted sub-items (applied inline).
