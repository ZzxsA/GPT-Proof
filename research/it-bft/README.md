# Zero-error Byzantine consensus from correlated observations

**[Manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)**  
Mo Li, Shenghao Yang, and Ximing Fu · Research draft, 23 December 2026

The manuscript gives a general capacity formula, a bound of $f+3$ rounds, and sharp tests involving two, four or six source records. The acknowledgment describes ChatGPT’s contributions to the mathematics and writing. The Lean proofs below cover selected special cases. The theorem numbers below refer to the earlier formalization notes.

## Lean proofs

**ZzxsA and ChatGPT (OpenAI)** · 22 December 2026 · Lean 4 formalization

[中文说明](README.zh-CN.md) · [Run the proofs](check.sh) · [Checked declarations and axioms](checked.txt)

A leader and two witnesses each observe part of the same record. The witnesses need to agree with everyone else even if the leader sends conflicting reports. **How much does it help to know that at most one of those three nodes can be faulty?** The proofs identify exactly which functions of the record can be recovered, with and without that guarantee.

## Model

A supported record $x$ assigns a symbol $x_i$ to each node $i$. A target $F$ assigns a decision to each record. A group $S$ **determines** $F$ if $x_S=y_S$ implies $F(x)=F(y)$ for every pair of supported records. This is a property of the source, independent of the communication protocol.

Communication is synchronous and point to point. A receiver knows the immediate sender. There are no transferable signatures. An honest node sends a deterministic function of its state to each recipient and then updates its state. A fixed set of Byzantine nodes may send arbitrary packets, different for each recipient in every round. Honest nodes must agree by a fixed finite deadline. Validity specifies when the decision must equal $F(x)$.

## What Lean proves

For the first three results, $n=2f+k$ with $1\le k\le f$. There are at most $f$ faults in total. The numbering follows the manuscript *Zero-Error Byzantine Consensus from Correlated Observations*.

| Result | Feasible targets | Main declaration |
|---|---|---|
| **1. Layered** | The answer is a function of the leader's observation and must be correct whenever the leader is honest. At most one of the leader and two witnesses can fail. Each witness together with **any** $k-1$ outside nodes must determine the answer. This condition suffices in two rounds. | [layeredFeasibility](Protocol.lean) |
| **2. Uniform placement** | Any $f$ nodes may fail. For arbitrary targets, correctness in every execution and correctness only with an honest leader give the same feasible functions. Every $k$-set must determine the answer. Equivalently, differently labeled records differ in at least $2f+1$ positions. One round suffices. | [uniformPlacement](Uniform.lean) |
| **3. Common functions** | A leader function feasible without placement protection is precisely a target feasible in both the layered and leaderless models. Its finest label is the greatest deterministic common function of the two finest answers. | [intersection and operationalCommon](Operational.lean) · [common_of_optimal](Bridge.lean) |
| **5. General fault families** | Assume no two allowed fault sets cover all nodes and validity is unconditional. For every two allowed fault sets, the nodes outside their union must determine the answer. The condition suffices in one round. This result is independent of the numerical regime above. | [allExecutionCover and allExecutionOneRound](ThreeGroups.lean) |

The round counts above are sufficient deadlines. The converse in each feasibility theorem quantifies over all finite deadlines.

### Why a second round helps

In round one the leader sends its label, and the other nodes send their observations. In round two each witness echoes the label it heard. If the echoes match, the nonleaders take that value. If they differ, a fault occurred among the first three nodes. There can now be at most $f-1$ faulty outsiders. With an honest leader, the echo matching the direct report identifies an honest witness. With a faulty leader, both witnesses are honest.

Fixing an honest witness leaves $2f+k-3$ outside positions. Two candidate records that fit the reports up to $f-1$ errors each agree on at least $k-1$ of those positions. The witness condition forces them to have the same label. [Echo.lean](Echo.lean) proves this decoding argument. [Protocol.lean](Protocol.lean) constructs the sending and decision rules and derives the delivery conditions from two rounds of legal executions.

For necessity, [Layered.lean](Layered.lean) partitions the remaining nodes into two groups of size $f$. [ThreeGroups.lean](ThreeGroups.lean) constructs three executions by induction on the deadline. Two executions require their prescribed answers. In the third, the leader is faulty, but agreement still forces the two answers to coincide.

### What survives removal of the protection?

A finest label determines every other feasible answer. Write $K_{\rm lay}$ for the finest layered label, $K_{\rm free}$ for the finest joint label with unrestricted placement and unconditional validity, and $K_{\rm des}$ for the finest leader label with unrestricted placement. Write $F\preceq K$ when a deterministic decoder recovers $F$ from $K$. The common-function statement is

$$
F\preceq K_{\rm des}
\quad\Longleftrightarrow\quad
(F\preceq K_{\rm lay})\ \land\ (F\preceq K_{\rm free}).
$$

The same equivalence holds with the raw leader observation in place of $K_{\rm lay}$. [Bridge.lean](Bridge.lean) builds canonical labels by quotienting the support. [Operational.lean](Operational.lean) proves the intersection directly for protocols and any protected subfamily of the uniform fault family. It constructs the uniform labels. Its common-function theorem takes finest protected and free labels as explicit hypotheses. Existence of a finest label for every arbitrary protected family is a separate paper argument.

## Reproduce

With Lean 4.10.0 available directly or via elan, run from the repository root.

~~~sh
bash research/it-bft/check.sh
~~~

The script uses a temporary directory and the bundled Init and Std libraries. No Mathlib checkout is needed. Warnings are errors. The [recorded run](checked.txt) reports the dependencies of 22 declarations. Only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound` appear.

## Scope and credit

These are function-level, zero-error results. Entropy maximization, the forwarding separation, larger committees, sharp lower bounds on rounds, placement relaxation and block additivity are outside these files. The code uses typed packets. We have not mechanized all translations between the different representations of finite sets. The proofs do not cover a deployed network implementation.

ZzxsA brought the IT-BFT models, earlier results and the question about removing the first layer. ChatGPT (OpenAI) developed proofs, wrote the Lean code and ran the checks. This credit refers to the formalization. The two conference papers introduce the [layered](https://doi.org/10.1109/ISIT63088.2025.11195350) and [leaderless](https://doi.org/10.1109/ISIT62367.2026.11653995) settings.
