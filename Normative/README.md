# Checking the mathematics with Lean

Lean checks whether a proof follows from its stated assumptions. The choice of assumptions is open to criticism. For example, check the rule used to recognize a ruling before applying the conclusion about its effects.

## First build

[Install Lean with Elan](https://lean-lang.org/install/). From a terminal run

```sh
git clone https://github.com/elazarg/normative-metatheory.git
cd normative-metatheory
lake exe cache get
lake build
```

The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin Lean and the libraries. The cache step fetches prebuilt Mathlib files. The project depends on Mathlib and can be built on its own.

## A first proof to read

Start with [`unwarranted_award`](Examples.lean). Read the text above the theorem, then the statement through `:= by`. A judge issues an answer outside the permitted choices. The answer still becomes the recorded finding and puts a duty in force. The lines after `by` prove those three claims. [Hearing.lean](Hearing.lean) gives the particular hearing rules that make the example work.

After building, ask Lean for a statement and its dependencies. The first command below prints the exact test for freely chosen standards. The second lists the axioms used in the proof.

```sh
lake env lean --stdin <<'LEAN'
import Normative
#check Normative.Scheme.free_iff
#print axioms Normative.Scheme.free_iff
LEAN
```

## Which proofs correspond to the chapters?

Use `import Normative` for the [whole library](../Normative.lean) or import a single module such as `Normative.System`. All names below are in the `Normative` namespace. [Three small examples](Examples.lean) show a founding grant changing what is permissible, an unwarranted award imposing a duty, and a summary hiding a rejected filing.

| Question | Where to start |
|---|---|
| When does force determine a system? | [System](System.lean) gives the bijection with admissible force maps in `Kind.force_bijective`. The converse test `Kind.generated_iff` asks whether a whole family admits common rules at given inputs. |
| What does the scheme predict if we choose its standards freely? | [Scheme](Scheme.lean) proves the exact restriction on conduct in `Scheme.free_iff`. The construction `Scheme.realize_constant` realizes every compatible profile and every pattern of recognition with constant force. |
| Do partial observations describe a normative system? | [Explanation](Explanation.lean) proves the [representation and identification tests](../theory/realization.md#does-a-partial-description-admit-a-system) in `Scheme.exists_iff` and `Scheme.unique_iff`. The tests include unobserved recognition. |
| What can a code express? | [Guidance](Guidance.lean) characterizes pairwise choice and represents every preorder by violations. [Origins](Origins.lean) treats social inputs, hidden acceptance and moral impact. [Authority](Authority.lean) proves the union law when each founding stock separately authorizes every step. |
| How does evidence become an obligation? | [Evidence](Evidence.lean) recovers the raw signs from warrant and one conflict bit. [Hearing](Hearing.lean) separates permission, settlement and the live duties. `Hearing.positive_iff` connects awards on a finite family of records to the monotone explanations used in chapter 3. |
| What can payments and releases reveal? | [Release](Release.lean) derives the budget test from exclusive allocation and identifies demand by release profile. [Withdrawals](Withdrawals.lean) recovers the pairing with grounds when each supporting item suffices alone. |
| Is it the same claim? | [Recovery](Recovery.lean) proves `Recovery.sharp_bounds`, including attainment of every intermediate loss. [Identity](Identity.lean) proves `Recovery.unique_iff` using a single numbering of the claims across all records. |
| What survives a change of representation? | [Observation](Observation.lean) treats readings and dependence. [Dynamics](Dynamics.lean) and `System.projects_iff` test exact quotients. [Power](Power.lean) handles marked paths and guarantees. [Policy](Policy.lean) compares views and overlapping reports. |

The formal results have local hypotheses. Grant generation and moral impact use the full tree of finite event histories, with the newest event at the head of a list. A hearing has one judge and one ruling. The allocation test assumes interchangeable units and exclusive credit. The proofs leave merging histories, review procedures, more general matching rules and most of the alternative accounts in the research notes open.

[Return to the introduction](../README.md) · [Read the chapters](../theory/README.md) · [Ask about a proof](https://github.com/elazarg/normative-metatheory/discussions)
