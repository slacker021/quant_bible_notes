# Motivation
Quantitative finance is a diverse field with incredible depth, so it is incredibly difficult to have to remember and derive everything without a way to statically take note of it. To deal with the increasingly complicated nature of quantitative finance as an eclectic interdisciplinary social science, a unique project has been formed by the user: *The Quant's Bible*. This project is unique because it is an exhaustive reference meant for quantitative research. This repository of knowledge is expected to keep growing as the years go on. Thus, it sees no end to its growth and maintenance. 

---
# The Four Domains
These notes contain four major domains of study: *Mathematics, Statistics, Computer Science, and Financial Economics*. Rather than treating these as four totally separate topics. The notes are structured in such a way that they are interconnected with one another. 

### Mathematics
The language of both formal logic and the wider universe. It is the architect of order and consistency. Its beauty lies in its pure abstraction, holding invariant regardless of human opinion. In this repository, pure mathematics serves as the language of the three other domains of study. 

Core research topics and interests include, but are not limited, to: 
- Real Analysis
- Discrete Analysis
- Stochastic Analysis
- Linear Analysis
- Ordinary and Partial Differential Equations
- Dynamical Systems

On the other hand, applied mathematics serves as the creative output of mathematical thought. It is worth noting that in mathematics, and the three other core domains, examples that are not related to finance—such as physics, chemistry, biology, engineering, and other sciences—are included. The interdisciplinary nature of quantitative finance requires a wide scope. Additionally, the inclusion of non-finance examples prevents the information from becoming boring and repetitive. 
### Statistics
If probability theory governs the future, then statistics interrogates the past. Built with tools from mathematics—calculus, measure theory, linear algebra, and probability. It is more than just discovering insights from data, but understanding why those insights emerge in the first place. 

In this repository, *mathematical statistics*, is the primary paradigm of learning about statistical inference. Unlike conventional statistics, the former provides the math and probability theory behind statistical methods. It provides why estimators are unbiased, how sampling distributions behave, and when tests are valid. There is a strong emphasis on inspecting the behavior of convergence and distributions. 

Nevertheless, said form of deductive statistical inference eventually finds application. It is just that before the applications can be executed, the underlying engine of statistical inference is studied well. 

### Computer Science
More than just coding, but mathematics and statistics expressed through automata and algorithmic order—grounded in computability theory and made concrete through high-performance software. Although there are many types of concrete computers—digital, analogue, quantum, biological—the underlying theory can be expressed in the same formal manner. 

Core domains include, but are not limited, to: 
- Data Structures and Algorithms
- Machine Learning and Intelligence
- Scientific Computing
- Database and information Theory
- Computational Complexity Theory
- Theory of Computation

In this repository, the *Julia* programming language is the primary language for making these theoretical algorithms come to life. Thus, the study of Julia and its packages is also given attention to in their own dedicated segments. 

### Financial Economics
The synthesis of neoclassical equilibrium used to govern capital allocation in an ideal market, as well as the behavioral reality of making decisions under uncertainty. Rather than being a form of dogma used to describe actual financial markets, it is treated as a normative theory used to assess the efficiency of an economy. Quantitative finance here is treated as a reflexive social which weighs idealized institutional and human fictions. 

Core domains include, but are not limited, to: 
- Numeraire Theory
- Arbitrage Pricing Theory
- Portfolio Management
- Derivatives Hedging and Valuation
- Econometrics
- Equities Analysis
- Fixed-Income and Credit

In this repository, financial economics is the fusion of mathematics, statistics, and computer science applied to various financial systems. 

---
# Forever Free and Open-Access
This knowledge base was curated with explicit commitment to universal accessibility. It operates under an "open science" philosophy, meaning its contents are designed for communal learning and critical inquiry—from personal self-study modules to advanced university coursework. The synthesized material here is intended as a foundational resource for discussion. While the author encourages all forms of academic utilization, it is not intended as proprietary intellectual property for commercial or for-profit exploitation. The author believes that the advancement of knowledge in quantitative finance must remain freely accessible to the global research community.

To maintain this mission of open access, the author does not solicit funds nor accept donations. The existence of this collection of monographs is predicated purely on the principle of free dissemination. Any external claim to commercialize or sell material from these notes would be contrary to the principles of this resource, and must be approached with extreme caution by anyone interested.

### On the Philosophy of the Quant's Bible
This repository of notes follows a very different learning trajectory from most curricula presented by boot camps and university programs. Most curricula follow the *Early Transcendental* paradigm of mathematics pedagogy and education. This method of learning is primarily top-down, with an emphasis on building intuition and applying facts learned early on. Meanwhile, the rigor is usually an afterthought and even when it's taught—it comes much later in the learner's journey. Such a method of learning is problematic because it requires the learner to pick up on the knowledge quickly and perform lots of memorization. While this works for child prodigies and other individuals who pick up on patterns quickly, many other learners experience trouble and are discouraged to continue learning. 

Another paradigm of learning, which is a form of *Late Transcendental* education, takes the opposite approach: A bottom-up approach that stresses strong formalism and absolute rigor. This is characterized by a slow pace of learning in exchange for analytical breadth and depth. Such a paradigm ensured that the learner knows exactly what they are reading and can explain the underlying concepts. 

This repository aims to provide a modern approach to Late Transcendental mathematics:
- **All Proofs Shown:** All proofs are shown to ensure zero abstraction. This makes having to prove already-proven statements redundant, and instead enables the learner to focus on using these proven facts to prove more interesting facts, apply them to problems, or even make entirely new discoveries. 
- **Visual Aids:** The modules are accompanied by various graphs and visualizations to help learners picture what the phenomenon in question may look like. 

It's crucial to note that these notes do not attempt to reinvent the wheel or discover anything new. Instead, these notes simply aggregate already-verified facts in a coherent manner. The goal of these notes is to provide these first principles with zero abstraction so the learner can spend more time applying these concepts. These concepts are meant to be timeless that can be utilized even far into the future. 

### Alternative Verification via Lean
In addition to the proofs and derivation written in plain English, these are accompanied by [Lean 4](https://lean-lang.org/) versions. Lean 4 is an open-source functional programming language that enables correct, maintainable, and formally verified interactive versions of proofs. This is used by [[AI agents|Artificial Intelligence]] who work on this repository to better ensure that their proofs are accurate. 

---
# Technical Information
- Monographic content is stored in a [dedicated repository](https://github.com/slacker021/quant_bible), which is updated periodically. 
	- In addition to the markdown notes that contain the readable information, it also holds the Lean 4 code. 
- The website displaying the information the reader is looking at is hosted through [Vercel](https://vercel.com/crapdosis/quant_notes) and also has its own [dedicated repository](https://github.com/slacker021/quant_notes). This split is necessary as attempting to add the markdown files and Lean code into the web repository breaks the website. 
- Publishing control is handled with the use of the [Digital Garden](https://docs.forestry.md/) plugin for [Obsidian](https://obsidian.md/).
- Figures are rendered using the [Easy-Tikz](https://community.obsidian.md/plugins/easy-tikz) Obsidian plugin, which allows for easy generation and projection of figures without the need to write traditional LaTeX-based Tikz code. 
