# Checking the mathematics with Lean

The [mathematical chapters](../theory/README.md) give arguments in ordinary mathematical prose. This library states selected results in Lean and supplies proofs that Lean can check. A formal proof establishes the conclusion under the hypotheses in the declaration. The choice of hypotheses remains part of the interpretation of the model.

## First build

[Install Lean with Elan](https://lean-lang.org/install/). From a terminal run

```sh
git clone https://github.com/formal-law/normative-metatheory.git
cd normative-metatheory
lake exe cache get
lake build
```

The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin Lean and the libraries. The cache step fetches prebuilt Mathlib files. The project depends on Mathlib and can be built on its own.

For the same lint checks as CI, run `lake --wfail lint`. The build uses Mathlib’s standard linters except for its project-specific copyright header. It also checks documentation for public definitions, fields and constructors. The lint command runs the Batteries environment checks on `Normative`.

## Reading the system definition

In [`System`](System.lean#L19-L28), `k.force s` is the set of standards **in force** in situation `s`. The chapters write this set as $V(s)$. The field `k.inertia` is a proof that every rejected transition from $s$ to $t$ satisfies $V(t)=V(s)$. A recognized transition may add standards, remove them or leave the set unchanged.

## An example of a binding but unwarranted ruling

The example [`unwarranted_award`](Examples.lean) illustrates how to read a theorem statement. Before `:= by` the statement describes a judge's answer and makes three claims about it. The answer is outside the permitted choices, it becomes the recorded finding, and it puts a duty in force. The lines after `by` prove these claims. [Hearing.lean](Hearing.lean) supplies the particular rules of the hearing that make this combination possible.

After building, ask Lean for a statement and its dependencies. The first command below prints the exact test for freely chosen standards. The second lists the axioms used in the proof.

```sh
lake env lean --stdin <<'LEAN'
import Normative
#check Normative.Scheme.free_iff
#print axioms Normative.Scheme.free_iff
LEAN
```

## Guide to the formal results

Use `import Normative` for the [whole library](../Normative.lean) or import a single module such as `Normative.System`. All names below are in the `Normative` namespace. [Three small examples](Examples.lean) show a founding grant changing what is permissible, an unwarranted award imposing a duty, and a summary hiding a rejected filing.

| Subject | Modules and results |
|---|---|
| Generation from standards | [System](System.lean) uses `Kind.force_bijective` to put models in bijection with the admissible assignments of standards to situations. The converse test `Kind.generated_iff` asks whether a whole family admits common rules at given inputs. |
| Freely chosen standards | [Scheme](Scheme.lean) proves the exact restriction on conduct in `Scheme.free_iff`. The construction `Scheme.realize_constant` realizes every compatible profile and every pattern of recognition with the same standards in force everywhere. |
| Partial observations | [Explanation](Explanation.lean) proves the [representation and identification tests](../theory/realization.md#existence-and-uniqueness-from-partial-observations) in `Scheme.exists_iff` and `Scheme.unique_iff`. The tests include unobserved recognition. |
| Choice and the origins of standards | [Guidance](Guidance.lean) characterizes pairwise choice and represents every preorder by violations. [Origins](Origins.lean) treats social inputs, hidden acceptance and moral impact. [Authority](Authority.lean) proves the union law when each founding stock separately authorizes every step. |
| Choice and permission | [Guidance](Guidance.lean) tests greatest and maximal representation. `Guidance.screen_eq_restrict_iff_closed` characterizes [when screening commutes with choice](../research/models.md#screening-and-restricting-a-menu). `Guidance.agrees_iff_smallest` tests agreement wherever compliance is possible. |
| Compliance and alignment | [Alignment](Alignment.lean) defines `System.Complies`, `System.Adheres` and `System.GuidanceAligned`. `Guidance.refines_available_iff` handles fixed permissions. `Ranking.maximal_refines_iff` and `Ranking.greatest_refines_iff` give the [two comparison tests](../theory/alignment.md#a-ranking-used-as-an-objective). |
| Objectives under limited information | [Objectives](Objectives.lean) connects nested permissions to choice on finite menus and full information in `Channel.alignedObjective_iff`, `Channel.objective_iff_finite_menus` and `Channel.objective_iff_full_information`. `Hyperproperty.objective_safety` gives the [two-record bound](../research/alignment.md#two-records-against-a-common-objective). |
| Evidence for alignment | [AlignmentEvidence](AlignmentEvidence.lean) proves `Ranking.forced_refinement_iff` and `Ranking.choices_only_iff` for an unknown ranking. `Scheme.all_aligned_iff` and `Scheme.some_aligned_iff` compare [two partly observed codes](../research/alignment.md#two-partly-observed-codes). |
| Evidence and rulings | [Evidence](Evidence.lean) recovers the raw signs from warrant and one conflict bit. [Hearing](Hearing.lean) separates permission, settlement and the live duties. `Hearing.positive_iff` connects awards on a finite family of records to the monotone explanations used in chapter 3. |
| Performance and release | [Release](Release.lean) derives the budget test from exclusive allocation and identifies demand by release profile. [Withdrawals](Withdrawals.lean) recovers the pairing with grounds when each supporting item suffices alone. |
| Identity of claims | [Recovery](Recovery.lean) proves `Recovery.sharp_bounds`, including attainment of every intermediate loss. [Identity](Identity.lean) proves `Recovery.unique_iff` using a single numbering of the claims across all records. |
| Preservation under a change of representation | [Observation](Observation.lean) treats readings and dependence. [Dynamics](Dynamics.lean) and `System.projects_iff` test exact quotients. [Power](Power.lean) handles marked paths and guarantees. [Policy](Policy.lean) compares views and overlapping reports. |
| Transmission and memory | [Channel](Channel.lean) compares channels in `Channel.refines_iff`, tests recovery by a later self in `Channel.retrieval_iff` and gives the exact consequences of observing one response. |
| Causal comparisons | [Causality](Causality.lean) pairs outcomes in the same background. `Causal.possible_iff` and `Causal.forced_iff` distinguish what some and all matchings imply from separate outcome ranges. |
| Responsibility for an earlier decision | [Responsibility](Responsibility.lean) compares procedures for every final menu in `Procedure.substitutes_iff`. `Responsibility.MissedInquiry` specifies one tracing rule. [Dispatch](Dispatch.lean) checks the [case study](../theory/responsibility.md), including a change of gates. `Dispatch.trace_not_identified` shows that even the complete noon decision problem can leave responsibility for the earlier choice undetermined. |
| Obligations over time | [Temporal](Temporal.lean) proves the safety and liveness decomposition in `Records.decompose`. `Records.safety_iff_preserved` characterizes preservation by records. `Temporal.hide_date` projects a dated order to eventual payment. `Temporal.robust_payment_iff` gives the [common deadline test](../theory/time.md#the-deadline-implicit-in-a-guarantee). |
| Families of histories | [Hyperproperty](Hyperproperty.lean) proves the [singleton test](../research/hyperproperties.md#the-unit-of-assessment), shows that a uniform bound on payment delays is hyperliveness and bounds evidence against a common policy in `Hyperproperty.uniform_safety`. |

## Connections between results

[What a register must remember](../theory/connections.md) gives the joint interpretation of the following proofs. [Further consequences](../research/proofs.md) traces the reusable steps and suggests the next statements to check.

| Question | Lean results |
|---|---|
| Can moral impact depend only on specified facts? | [Origins](Origins.lean) proves the local test `History.impact_iff_supports` and characterizes the possible tables of moral duties in `History.exists_impact_force_iff`. [MoralView](MoralView.lean) derives the closure criterion `History.impact_view_iff`. [PracticeImpact](PracticeImpact.lean) adds `practice_impact_iff`, `least_compatible` and `refine_practice` for a hidden endorsement shared across histories. |
| What can establish that an act counted? | [Recognition](Recognition.lean) proves `Charter.enabled_of_future_change`, `Charter.permanent_suffix` and `Charter.forced_bound`. [Reconstruction](Reconstruction.lean) proves the [two recognition tests](../research/recognition.md) in `AttemptTable.realizable_iff` and `AttemptTable.universal_iff`. [RecognitionTest](RecognitionTest.lean) proves the bounded deletion test in `AttemptTable.deletion_iff`. |
| How many extra standards are necessary? | [Silent](Silent.lean) proves the [inspection bound](../research/recognition.md#counting-extra-silent-standards) in `AttemptTable.Explains.inspection_bound`. [Inspection](Inspection.lean) proves `Inspection.cost_iff` and `Inspection.filing_rejected` for a family with exact cost. |
| Which imperfect reports preserve decisions? | [ReportChoice](ReportChoice.lean) proves the directional test `Channel.substitutes_iff` and the equivalence with priority choice against full information in `Channel.aligned_iff_substitutes_id`. For [arbitrary files](../research/reservations.md#arbitrary-files-and-actual-choice) see `substitutes_all_iff`, `substitutes_id_iff_least` and `substitutes_id_iff_attained`. |
| Can several loss estimates hold together? | [LossEnvelope](LossEnvelope.lean) proves `Recovery.loss_intervals_iff` and `realize_lossEnvelope` for [partial losses into one target](../research/identification.md#partial-losses-into-one-target). |
| How does claim identity affect choice? | [ClaimChoice](ClaimChoice.lean) gives `Recovery.guaranteed_budget_iff`, `Recovery.essential_iff`, `Recovery.some_objective`, `Recovery.all_objectives_iff`, `Recovery.no_report_iff_unique` and `Recovery.shared_objective_iff`. |
| How many acts reveal a lost decision? | In [ReportChoice](ReportChoice.lean), `Channel.Solves.separating_subsets` shrinks a separating file and menu together. `Channel.substitutes_bounded_iff` and `Channel.separation_size_iff` give the [bounded test and equal minima](../research/reservations.md#how-many-acts-does-a-separation-need). |
| How many claims must be reserved for a report? | [Reservations](Reservations.lean) proves `Recovery.budget_at_least_iff` and `replacement_iff`. [BudgetInterval](BudgetInterval.lean) proves `budget_intermediate` and `budget_iff`. [Profiles](Profiles.lean) handles separate release profiles in `Profiles.budget_iff`, `some_iff`, `every_iff` and `replacement_iff`. |
| When can the same witness work across explanations? | [CommonWitness](CommonWitness.lean) proves `Hyperproperty.uniformization_iff` and the audit tests `common_possible_iff`, `common_forced_iff`, `common_uniform_iff` and `common_safety_iff`. The [pooling tests](../research/hyperproperties.md#pooling-the-records-of-several-explanations) are `bounded_uniformization_iff` and `common_preserved_iff`. |

[Trade](Trade.lean) and [TestDesign](TestDesign.lean) prove the [minimum test design](../research/observations.md). See `Release.trade`, `Release.Design.unique_minimum`, `small_iff` and `extra_iff`. [Rounding](Rounding.lean) proves the [finite obstruction theorem](../research/ordered.md) in `Rounding.finite_test`, with `rational_iff` handling the choice of field. Run `python3 research/test_observations.py` and `python3 research/test_recognition.py` to reproduce the small computational checks.

The formal results have local hypotheses. Grant generation and moral impact use the full tree of finite event histories, with the newest event at the head of a list. A hearing has one judge and one ruling. The allocation test assumes interchangeable units and exclusive credit. The proofs leave merging histories, review procedures, more general matching rules and most of the alternative accounts in the research notes open.

[Return to the introduction](../README.md) · [Read the chapters](../theory/README.md) · [Ask about a proof](https://github.com/formal-law/normative-metatheory/discussions)
