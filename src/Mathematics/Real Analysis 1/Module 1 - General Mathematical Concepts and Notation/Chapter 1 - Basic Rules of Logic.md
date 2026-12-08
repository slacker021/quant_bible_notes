---
dg-publish: true
---
# Fundamental Mathematical Statements and Conventions

### Axioms 
*Axioms* are starting propositions that are taken as true without proof. These assumptions act as starting points for the formation of new branches of mathematics. Without axioms, a newly minted system of mathematics cannot be formed. The lack of axioms results in circular arguments that lead to nowhere: 
$$
\begin{gather}
\textbf{Axiom: Foundational Postulate} \\[5mm]
\text{An axiom is a self-evident or conventionally accepted starting proposition} \\[2mm]
\text{that is assumed to be true without proof within a formal deductive system.}
\end{gather}
$$

>[!danger]+ Intuition: Axioms
>In an architectural framework, axioms represent the foundational bedrock and the physical laws governing the building site. They are non-negotiable boundaries that must be accepted before any structural design can take place. Attempting to build an analytical mathematical system without axioms is analogous to constructing a skyscraper without securing the bedrock: every subsequent calculation lacks grounding and is vulnerable to collapse.
>
>Although axioms are accepted without proof or considered self-evident, there is still a lot of debate within the mathematical sciences as to how "low one may go" when it comes to determining what should be considered an axiom. If too many axioms are considered, there is the risk of contradictions emerging within the framework. On the contrary, attempting to prove everything nonstop will lead to nonsensical circular arguments.  
>
>It is perhaps unsurprising that an axiom in one framework is considered a provable fact in another. 

### Definitions
A *definition* assigns a precise and unambiguous meaning to a term, symbol, or object. Definitions are linguistic conventions that establish shared clarity rather than mathematical assertions possessing empirical truth values. When convenient, introducing the definition of a mathematical object is done with $:=$, which denotes "equality by definition." If $A$ is a new notation with an unassigned meaning while $B$ is an established expression with a known meaning, then $A := B$ denotes that $A$ is defined by $B$. Similarly, abbreviations for expressions already defined can be established using $=:$. If $A$ is an extended expression and $B$ is an abbreviation for that expression, then $A =: B$ denotes that $B$ serves as shorthand for $A$:
$$
\begin{gather}
\textbf{Equality by Definition: } \\[5mm]
\text{Let } B \text{ be an established mathematical entity or expression.} \\[2mm]
\text{The assignment } A := B \text{ establishes that the new symbol } A \text{ is defined by } B. \\[2mm]
\text{Conversely, } A =: B \text{ assigns the concise shorthand symbol } B \text{ to represent } A.
\end{gather}
$$

>[!info]+ Remark: Implication of a Definition
>The way something is defined has consequences for later definitions that are constructed with said thing. It is important that a formal enterprise of knowledge be consistent with the notations, definitions, and other conventions present in its initial formation.

### Lemmas
A *lemma* is a minor or auxiliary statement that has been formally proven to be true using established axioms, definitions, or preceding propositions. While a lemma is rarely celebrated on its own merits, it is an indispensable stepping stone used to establish a more interesting fact:
>[!danger]+ Intuition: Lemmas
>In constructing an archway, temporary scaffolding, specialized brackets, and targeted supports are needed. Lemmas serve as this intermediate scaffolding. They break an otherwise overwhelming and monolithic proof into modular and manageable components. Once the larger archway (the theorem) is locked into place, the supporting lemma has completed its purpose, having carried the intermediate logical weight.

### Propositions
A *proposition* is a statement that has been proven true under specific assumptions, holding genuine importance within a specific subfield. Propositions establish reliable and localized truths that detail the structural behavior of a mathematical system without necessarily shifting the entire paradigm of the system. 

### Theorems
A *theorem* is a major statement that has been proven true and is considered of paramount importance, carrying profound implications for the discipline it helps define. A theorem typically synthesizes multiple definitions, axioms, and supporting lemmas into a cohesive conclusion that provides deep insight into the structure of the system under study.

### Corollaries
A *corollary* is a mathematical statement that follows naturally, immediately, and with minimal additional argumentation from an established theorem or proposition.

---
# Logical Connectives
Mathematical statements require logical connectives to be linked into compound propositions. Symbols allow complex chains of reasoning to be expressed with conciseness and precision. In formal propositional logic, these connectives operate on *atomic propositions*, which are declarative statements expressing a complete and unambiguous idea. Every *atomic proposition*—which is an individual declarative that cannot be broken down into further propositions is—assumed to be either *true* or *false* by strictly adhering to the *principle of bivalence*.

If $A$, $B$, and $C$ are atomic propositions. Propositional logic utilizes five primary connectives: 
- *Negation ($\neg$) 
- *Conjunction* ($\wedge$)
- *Disjunction* ($\lor$) 
- *Implication* ($\implies$) 
- *Biconditional* ($\iff$). 
The operational behavior of each connective is completely characterized by its corresponding *truth table*, along with a brief description of what it entails: 

### Negation ($\neg$)
The negation connective signifies "not" and inverts the truth value of a proposition. If proposition $A$ is true, its negation $\neg A$ is false; conversely, if $A$ is false, $\neg A$ is true. 

| $A$ | $\neg A$ |
| :---: | :---: |
| True | False |
| False | True |

### Conjunction ($\wedge$)
The conjunction connective signifies "and" and requires every constituent proposition to be true for the resulting compound proposition to evaluate to true. If any component proposition is false, the entire conjunction is false.

| $A$ | $B$ | $A \wedge B$ |
| :---: | :---: | :---: |
| True | True | True |
| True | False | False |
| False | True | False |
| False | False | False |

### Disjunction ($\lor$)
The disjunction connective signifies "or" and operates as an *inclusive or*. A disjunctive compound proposition evaluates to true if at least one of its constituent propositions is true, including the case where both are true simultaneously. The disjunction evaluates to false if and only if both constituent propositions are false. 

| $A$ | $B$ | $A \lor B$ |
| :---: | :---: | :---: |
| True | True | True |
| True | False | True |
| False | True | True |
| False | False | False |

>[!warning]+ Warning: Inclusive Union
>In natural language, "or" often denotes mutual exclusivity (for example, "the contract provides cash or equity"). In mathematics, disjunction defaults to the inclusive union. The statement $A \lor B$ does not penalize the state wherein both conditions hold concurrently. In automated system verification, requiring a component to satisfy the criterion "operating temperature below 300 K or chamber pressure below 100 kPa" naturally includes a component that satisfies both thresholds simultaneously.

### Implication ($\implies$)
An implication is a compound proposition connecting an *antecedent/premise* $A$ to a *consequence/conclusion* $B$, typically structured as an "if-then" statement ($A \implies B$). An implication evaluates to false if and only if the premise $A$ is true while the conclusion $B$ is false. If the premise $A$ is false, the implication evaluates to true regardless of the truth value of $B$, a condition known as *vacuous truth*. 

| $A$ | $B$ | $A \implies B$ |
| :---: | :---: | :---: |
| True | True | True |
| True | False | False |
| False | True | True |
| False | False | True |

>[!danger]+ Intuition: The Enforceable Contractual Covenant
>The counterintuitive concept of vacuous truth (wherein a false premise renders the implication true) becomes intuitive when viewed as an enforceable legal covenant. Consider the contractual promise: "If quarterly corporate revenue exceeds ten million dollars ($A$), then an executive performance bonus will be disbursed ($B$)."
>- If revenue exceeds ten million dollars ($A$ is True) and the bonus is disbursed ($B$ is True), the contractual covenant is fulfilled (True).
>- If revenue exceeds ten million dollars ($A$ is True) but the bonus is withheld ($B$ is False), the contractual covenant is breached (False).
>- If revenue fails to reach ten million dollars ($A$ is False), the condition triggering the obligation was never met. The agreement has not been broken, regardless of whether a discretionary bonus is granted or withheld. Hence, the implication remains unbroken (True).

### Biconditional ($\iff$)
A biconditional is a two-directional implication that evaluates to true if and only if both component propositions share the identical truth value—that is, when both are true or when both are false. The expression $A \iff B$ asserts that $A \implies B$ and $B \implies A$ hold simultaneously. 

| $A$ | $B$ | $A \iff B$ |
| :---: | :---: | :---: |
| True | True | True |
| True | False | False |
| False | True | False |
| False | False | True |

The relation $A \iff B$ in natural language is usually expressed as:
- $A$ is necessary and sufficient for $B$.
- $A$ holds if and only if $B$ holds, or more simply, $A$ if and only $B$
- $A$ holds when $B$ holds, and only then.
- $A$ is logically equivalent to $B$.

>[!info]+ Remark: Commutativity and Associativity of the Conjunction and Disjunction
>Conjunction satisfies the *commutative and associative properties of logical equivalence*:
>$$\begin{gather} (A \wedge B) \iff (B \wedge A) \tag{1} \end{gather}$$
>$$\begin{gather} ((A \wedge B) \wedge C) \iff (A \wedge (B \wedge C)) \tag{2} \end{gather}$$
>
>Likewise, disjunction satisfies both commutativity and associativity:
$$\begin{gather} (A \lor B) \iff (B \lor A) \tag{3} \end{gather}$$
>$$\begin{gather} ((A \lor B) \lor C) \iff (A \lor (B \lor C)) \tag{4} \end{gather}$$

---
# Proofs
To demonstrate that a mathematical claim is true when its premises are satisfied, a formal *proof* must be constructed. Mathematical propositions frequently take the conditional form $A \implies B$, where $A$ denotes the set of assumptions and $B$ denotes the conclusion. A proof is a rigorous, deductive argument that establishes why a claim holds universally under the specified assumptions. 

In the mathematical sciences, an empirical collection of affirmative examples—no matter how extensive—can never establish the truth of a universal claim. A single counterexample immediately disproves a conjecture, whereas establishing a universal truth requires a deductive proof that links established premises to the final conclusion through unbroken *rules of logical inference*.

### Direct Proof
A *direct proof* establishes the conditional statement $A \implies B$ by constructing a finite deductive chain:
$$\begin{gather} A \implies C_{1} \implies C_{2} \implies \dots \implies C_{n} \implies B \tag{5} \end{gather}$$
where the premise $A$ is assumed to be true, and each intermediate deduction $C_k$ is derived using an axiom, a definition, or a previously verified proposition. 

The primary logical rule governing direct proof is the classical rule of inference known as *Modus Ponens*:
$$
\begin{gather}
\textbf{Rule of Inference: Modus Ponens} \\[5mm]
\text{If proposition } A \text{ is true, and the conditional statement } A \implies B \text{ is true,} \\[2mm]
\text{then proposition } B \text{ is necessarily true.}
\end{gather}
$$

>[!danger]+ Intuition: Marching Forward Along the Paved Highway
>A direct proof corresponds to marching forward along a paved highway. The journeyman departs from origin $A$ (the known assumptions) and advances systematically from milestone to milestone, where each step represents a verified lemma or axiom, until arriving at destination $B$ (the desired theorem).

### Proof by Contradiction
When establishing a direct deductive chain from $A$ to $B$ is analytically difficult, a proof by contradiction (*reductio ad absurdum*) may be used. To establish that $A \implies B$ is true, one assumes as a joint hypothesis that the premise $A$ is true and that the conclusion is false ($\neg B$). Deductive reasoning is then pursued from this joint premise $(A \wedge \neg B)$ until an impossible contradiction arises—such as deducing both a proposition $C$ and its negation $\neg C$ simultaneously ($C \wedge \neg C$), or contradicting an established foundational axiom. 

Because a valid chain of logical deductions cannot generate a falsehood from true premises, the initial hypothesis that $B$ could be false must be rejected, confirming that $B$ holds whenever $A$ holds.

>[!danger]+ Intuition: Collapsing the Alternate Universe
>A proof by contradiction is analogous to constructing a hypothetical alternate universe wherein the premise $A$ holds, yet one deliberately steers away from destination $B$ by asserting $\neg B$. The journeyman follows the mechanical consequences of this detour until the alternate universe fractures into an absurd logical impossibility (such as deducing that $0 = 1$). Because reality cannot be self-contradictory, the detour away from $B$ was untenable from the outset, proving that $B$ is inescapable.

### Proof by the Contrapositive
Another established alternative to a direct proof is proof by the contrapositive. Rather than proving $A \implies B$ directly, both the premise and the conclusion are first negated, before reversing their order in the conditional statement:
$$\begin{gather} \neg B \implies \neg A \tag{6} \end{gather}$$
This strategy is mathematically valid because any conditional statement is logically equivalent to its contrapositive:
$$\begin{gather} (A \implies B) \iff (\neg B \implies \neg A) \tag{7} \end{gather}$$
In execution, assume the conclusion $B$ is false ($\neg B$), which demonstrates through direct deductive inference that the premise $A$ must necessarily be false ($\neg A$).

>[!danger]+ Intuition: The Rearview Mirror Perspective
>A contrapositive proof observes the original highway through a rearview mirror. If an observer finds themselves anywhere other than destination $B$ (that is, $\neg B$), it is structurally impossible for them to have departed from starting point $A$ (that is, $\neg A$). Proving that absent destinations imply absent origins proves the forward journey with equal mathematical certainty.

### Useful Relations
Five fundamental equivalences frequently deployed in deduction are listed below:
1. $\neg(A \wedge B) \iff (\neg A \lor \neg B)$ (*Augustus De Morgan*'s First Law)
2. $\neg(A \lor B) \iff (\neg A \wedge \neg B)$ (De Morgan's Second Law)
3. $(A \implies B) \iff (\neg B \implies \neg A)$ (Law of Contraposition)
4. $(A \implies B) \iff (\neg A \lor B)$ (Material Implication Equivalence)
5. $\neg(A \implies B) \iff (A \wedge \neg B)$ (Negation of Implication)

>[!danger]+ Intuition: De Morgan's Duality in Risk Assessment
>De Morgan's laws govern how joint and selective conditions fail under negation:
>- **Failing a Conjunctive Contract:** To breach an agreement requiring both sufficient capital and regulatory approval ($A \wedge B$), an institution only needs to lack at least one of those requirements ($\neg A \lor \neg B$).
>- **Failing a Disjunctive Umbrella:** To fall outside a safety net that covers either domestic equities or sovereign bonds ($A \lor B$), an asset must be neither a domestic equity nor a sovereign bond ($\neg A \wedge \neg B$).

The following truth table confirms the logical equivalence of these fundamental relations by demonstrating that corresponding columns exhibit identical truth values across all truth assignments of $A$ and $B$:

| $A$ | $B$ | $\neg(A \wedge B)$ | $\neg A \lor \neg B$ | $\neg(A \lor B)$ | $\neg A \wedge \neg B$ | $A \implies B$ | $\neg B \implies \neg A$ | $\neg A \lor B$ | $\neg(A \implies B)$ | $A \wedge \neg B$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| True | True | False | False | False | False | True | True | True | False | False |
| True | False | True | True | False | False | False | False | False | True | True |
| False | True | True | True | False | False | True | True | True | False | False |
| False | False | True | True | True | True | True | True | True | False | False |

>[!question]+ Application: Digital Computers
>Many view digital computers as black boxes given the myriads of components packed into such a tiny space. Such a view is not unfounded, and even the most brilliant of computer engineers cannot fully explain literally every single operation taking place within digital computers today. However, a closer inspection (and somewhat reductionist view) of digital computer architecture reveals them to be glorified switches that are based on boolean algebra. Computer circuits are constructed from *logic gates*, which output a $1$ (true or positive) or $0$ (false or negative) based on the inputs entered. 
>
>The most common types of logic gates used in digital computer architecture are *AND, OR, NOT, NAND, NOR, XOR,* and *XNOR*. The first five gates mentioned follow the same logic as the aforementioned truth tables, as they are composite gates constructed directly from the three elementary operations above. However, the XOR and XNOR gates are unique because these are exclusive. Unlike standard OR and NOR logic, which are inclusive, the outputs for these are (for two electrical charges $A$ and $B$):
>- **XOR:** 
>	1. If $A$ is $1$ but $B$ is $0$, then the output is $1$. 
>	2. If $A$ is $0$ but $B$ is $1$, then the output is $1$. 
>	3. If both $A$ and $B$ are $0$, then the output is $0$. 
>	4. If both $A$ and $B$ are $1$, then the output is $0$. This is the defining difference between this and a regular OR gate. 
>- **XNOR:**
>	1. If $A$ is $1$ but $B$ is $0$, then the output is $0$. 
>	2. If $A$ is $0$ but $B$ is $1$, then the output is $0$. 
>	3. If both $A$ and $B$ are both $0$, then the output is $1$. 
>	4. If both $A$ and $B$ are both $1$, then the output is $1$. 

