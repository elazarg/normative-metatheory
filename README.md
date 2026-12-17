# Normative systems and their representations

What is in force, what does it require, and who can change it? How much of the answer can one recover from decisions and performance?

Our starting point is a **normative system** on a frame of situations, actors, acts and possible events. Four maps record the standards in force, a comparison of acts, the permissible choices and the occurrences the system recognizes. A **kind** specifies how those maps arise. Law, morality, custom and convention can share a rule of conduct while differing over what establishes a standard and which acts change it.

A **ruling** is an official act announcing an answer. The evidence available to the official can warrant the answer. A separate rule determines whether issuing it settles the matter or changes an obligation. An unwarranted ruling can have both effects.

## What connects the four observations?

Suppose a code requires filing by Friday and encourages filing by Thursday. Filing on Thursday is better than filing on Friday. Both are permissible. A Saturday filing breaches the deadline, yet the office may have power to register it.

| Level | What it specifies | In the filing example |
|---|---|---|
| [System](Normative/System.lean) | Records force, value, guidance and recognition. An unrecognized occurrence preserves force. | Records the standards and grants in force, the ranking, the permitted days and whether each filing counts. |
| [Kind](theory/systems.md#theories-and-kinds) | Fixes admissible stocks and common rules for conduct and recognition at specified inputs. | A code could require compliance with binding standards or insist on the best available day. |
| [Scheme](Normative/Scheme.lean) | One particular kind. Compare by inclusion of violations, require compliance with mandatory standards and recognize an occurrence when a live grant authorizes it. | The deadline binds, the earlier target affects value, and a grant determines registration. |

**Every preorder** admits a description by violations. Pair the ranking with permissions and the scheme makes a testable prediction. If Friday is permitted and Thursday ranks at least as high, Thursday must be permitted whenever offered in that situation. [Chapter 1](theory/systems.md#what-do-the-rules-predict-together) gives the exact test when we can choose the standards. [Chapter 4](theory/realization.md#does-a-partial-description-admit-a-system) asks what we can recover when their meanings are fixed in advance.

## Current account

Read these four chapters in order. They contain the definitions, assumptions and proofs needed for the main argument.

1. **[Systems and their origins](theory/systems.md)** compares normative theories on the same frame. It distinguishes judging an act, recognizing its exercise and guaranteeing its result.
2. **[From a record to discharge](theory/cases.md)** follows identified claims through support, interpretation, adjudication and performance. It shows which questions the four maps alone leave unanswered.
3. **[What conduct reveals about claims](theory/recovery.md)** asks what someone can infer by varying the evidence, exercising powers of release and observing how much performance suffices.
4. **[What a representation preserves](theory/realization.md)** asks when another description can stand in for a system. Preserving balances, recognition of releases and the ability to act on a report give different tests.

Consider two files, each supporting one delivery. In one system the same claim survives in both files. In another a different claim survives in each. The amounts agree. Can we establish that the very same obligation survives? The [sharp bounds](theory/recovery.md#how-many-claims-can-change) show when counts on other files settle the question and bound the ambiguity otherwise.

## Lean formalization

This directory is a standalone Lake package. It depends on Mathlib and has no dependency on the law language. From the repository root run

```sh
cd experiments/metatheory
lake build
```

Use `import Normative` for the [whole library](Normative.lean) or import a single module such as `Normative.System`. All names below are in the `Normative` namespace. [Three small examples](Normative/Examples.lean) show a founding grant changing what is permissible, an unwarranted award imposing a duty, and a summary hiding a rejected filing.

| Question | Where to start |
|---|---|
| When does force determine a system? | [System](Normative/System.lean) gives the bijection with admissible force maps in `Kind.force_bijective`. The converse test `Kind.generated_iff` asks whether a whole family admits common rules at given inputs. |
| What does the scheme predict if we choose its standards freely? | [Scheme](Normative/Scheme.lean) proves the exact restriction on conduct in `Scheme.free_iff`. The construction `Scheme.realize_constant` realizes every compatible profile and every pattern of recognition with constant force. |
| Do partial observations describe a normative system? | [Explanation](Normative/Explanation.lean) proves the [representation and identification tests](theory/realization.md#does-a-partial-description-admit-a-system) in `Scheme.exists_iff` and `Scheme.unique_iff`. The tests include unobserved recognition. |
| What can a code express? | [Guidance](Normative/Guidance.lean) characterizes pairwise choice and represents every preorder by violations. [Origins](Normative/Origins.lean) treats social inputs, hidden acceptance and moral impact. [Authority](Normative/Authority.lean) proves the union law when each founding stock separately authorizes every step. |
| How does evidence become an obligation? | [Evidence](Normative/Evidence.lean) recovers the raw signs from warrant and one conflict bit. [Hearing](Normative/Hearing.lean) separates permission, settlement and the live duties. `Hearing.positive_iff` connects awards on a finite family of records to the monotone explanations used in chapter 3. |
| What can payments and releases reveal? | [Release](Normative/Release.lean) derives the budget test from exclusive allocation and identifies demand by release profile. [Withdrawals](Normative/Withdrawals.lean) recovers the pairing with grounds when each supporting item suffices alone. |
| Is it the same claim? | [Recovery](Normative/Recovery.lean) proves `Recovery.sharp_bounds`, including attainment of every intermediate loss. [Identity](Normative/Identity.lean) proves `Recovery.unique_iff` using a single numbering of the claims across all records. |
| What survives a change of representation? | [Observation](Normative/Observation.lean) treats readings and dependence. [Dynamics](Normative/Dynamics.lean) and `System.projects_iff` test exact quotients. [Power](Normative/Power.lean) handles marked paths and guarantees. [Policy](Normative/Policy.lean) compares views and overlapping reports. |

The formal results have local hypotheses. Grant generation and moral impact use the full tree of finite event histories, with the newest event at the head of a list. A hearing has one judge and one ruling. The allocation test assumes interchangeable units and exclusive credit. The proofs leave merging histories, review procedures, more general matching rules and most of the alternative accounts in the research notes open.

## Research notes

The [research index](research/README.md) collects alternative models, stronger or weaker assumptions, counterexamples, connections to the literature and outstanding questions. Each note specifies its own setting. A result there enters the current account only under the assumptions stated in the chapters.

## Boundary

The subject is the mathematical comparison of normative systems, institutions and representations used to judge or act. We take candidate meanings, facts, standards of assessment and allowed interventions as given, or say exactly how one is derived from others. The models are conditional. They cannot choose the morally right code, interpret a real instrument for its parties or establish the facts of a dispute.

We leave language design, algorithms and general theories of cognition, social dynamics and economics outside this work. Those fields supply inputs when they matter to a normative question. We introduce a distinction when it separates two otherwise identical answers to a specified use, and look for a proof when we propose to forget it.
