module

public import Normative.Authority
public import Normative.Hearing

/-! Small systems separating recognition, warrant and force. -/

@[expose] public section

namespace Normative.Examples
open Set

/-- Both targets are possible, but only the step to `true` counts. -/
def split : Dynamics Bool Unit :=
  Dynamics.mark (fun _ _ ↦ univ) (fun _ _ t ↦ t = true)

/-- The one-point dynamics in which every step counts. -/
def collapsed : Dynamics Unit Unit :=
  Dynamics.mark (fun _ _ ↦ univ) (fun _ _ _ ↦ True)

/-- Identify the two situations and forget the target of the step. -/
def erase : Bool → Unit := fun _ ↦ ()

/-- Preserving possible and recognized results separately can lose a rejection. -/
theorem lost_rejection :
    (∀ x e, erase '' split.possible x e = collapsed.possible () e ∧
            erase '' split.recognized x e = collapsed.recognized () e) ∧
    ¬ ∃ B, Dynamics.Preserves erase split B := by
  constructor
  · intro x e
    rw [split, collapsed, Dynamics.possible_mark, Dynamics.possible_mark]
    constructor <;> ext u <;> cases u <;> simp [Dynamics.mark, erase]
  · rintro ⟨B,h⟩
    have sep := Set.disjoint_left.mp (h.compatible.2.2 true ())
    exact @sep ()
      ⟨true, ⟨trivial, rfl⟩, rfl⟩ ⟨false, ⟨trivial, Bool.false_ne_true⟩, rfl⟩

/-- The founding grant (false) survives and enacts a duty (true). -/
def legis : Charter Unit Bool := ⟨fun _ ↦ {false}, fun _ _ ↦ univ⟩

/-- The institution in which the founding grant authorizes enactment. -/
noncomputable def assembly : System (List Unit) Unit Bool (fun _ : Unit ↦ Bool) :=
  legis.institution (fun _ n ↦ if n then {true} else univ) {false}

/-- Applying impact only to duties allows enactment, changing actual permissions. -/
theorem founding_power :
    (∃ m, History.Impact {true} univ assembly m) ∧
    true ∈ assembly.force [()] ∧
    (assembly.guidance [] ()).choose univ = univ ∧
    (assembly.guidance [()] ()).choose univ = {true} := by
  have auth : legis.enabled () {false} := ⟨false, rfl, rfl⟩
  have after : legis.stock {false} [()] = univ := by
    rw [Charter.stock, Charter.stock, Charter.update, ite_eq_left auth]
    exact Set.eq_univ_of_forall fun _ ↦ ⟨false, rfl, trivial⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (History.hidden_impact_iff (Dynamics.possible_mark _ _) _ _).mpr
    refine ⟨?_, fun _ _ _ _ _ _ ↦ trivial⟩
    change ({false} : Set Bool) ∩ {true} = ∅
    simp
  · change true ∈ legis.stock {false} [()]
    rw [after]
    trivial
  · ext x
    simp [assembly, Charter.institution, System.guidance, Charter.assess, Charter.stock,
      Ranking.maximal, Guidance.pairwise, Ranking.violations, violated]
  · ext x
    cases x <;>
      simp [assembly, Charter.institution, System.guidance, Charter.assess, after,
        Ranking.maximal, Guidance.pairwise, Ranking.violations, violated, Bool.forall_bool,
        Set.subset_def]

open Hearing

/-- Even a prohibited answer can settle the issue and impose a duty. -/
theorem unwarranted_award :
    let x : Verdict Unit := fun _ ↦ some true
    let k := trial ∅ (fun _ : Unit ↦ none) (fun _ ↦ True) affirmed
    x ∉ (k.guidance none ()).choose univ ∧
    Token.finding () (some true) ∈ k.force (some x) ∧
    Token.duty () ∈ k.force (some x) := by
  intro x k
  refine ⟨?_, (settles _ _ _ _ trivial _ _).mpr rfl, ?_⟩
  · simp [k, permissible_iff, x, funext_iff]
  · simp [k, trial, docket, affirmed, x]

end Normative.Examples
