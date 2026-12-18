module

public import Normative.Observation

/-! Institutional change and its representation. Storing the two disjoint
parts of each event makes loss of recognition under projection explicit. -/

@[expose] public section

namespace Normative
open Set Function

/-- The possible target situations for each source and event. -/
abbrev Frame (S E : Type*) := S → E → Set S

/-- A frame whose occurrences are classified as recognized or rejected. -/
@[ext] structure Dynamics (S E : Type*) where
  /-- Targets reached by occurrences that count. -/
  recognized : Frame S E
  /-- Targets reached by occurrences that fail to count. -/
  rejected : Frame S E
  /-- No occurrence receives both classifications. -/
  disjoint (s : S) (e : E) : Disjoint (recognized s e) (rejected s e)

namespace Dynamics
variable {H S K E F G : Type*}

/-- The underlying frame obtained by forgetting recognition. -/
def possible (D : Dynamics S E) : Frame S E :=
  fun s e ↦ D.recognized s e ∪ D.rejected s e

theorem rejected_eq (D : Dynamics S E) (s : S) (e : E) :
    D.rejected s e = D.possible s e \ D.recognized s e := by
  ext t
  exact ⟨fun h ↦ ⟨Or.inr h, fun h' ↦ Set.disjoint_left.mp (D.disjoint s e) h' h⟩,
    fun h ↦ h.1.resolve_left h.2⟩

/-- A gate is consulted only on possible occurrences. -/
def mark (U : Frame S E) (gate : S → E → S → Prop) : Dynamics S E where
  recognized s e := {t | t ∈ U s e ∧ gate s e t}
  rejected s e := {t | t ∈ U s e ∧ ¬gate s e t}
  disjoint _ _ := Set.disjoint_left.mpr fun _ h k ↦ k.2 h.2

@[simp] theorem possible_mark (U : Frame S E) (gate : S → E → S → Prop) :
    (mark U gate).possible = U := by
  funext s e
  ext t
  exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
    (Classical.em (gate s e t)).imp (And.intro h) (And.intro h)⟩

/-- Rejected occurrences preserve the value of the given map. -/
def Inertial (D : Dynamics S E) (V : S → F) : Prop :=
  ∀ ⦃s e t⦄, t ∈ D.rejected s e → V t = V s

/-- Both kinds of step must project and lift from every representative. -/
structure Preserves (p : H → S) (D : Dynamics H E) (B : Dynamics S E) : Prop where
  /-- Every target situation has a representative. -/
  onto : Surjective p
  /-- Recognized successors project onto exactly the recognized successors. -/
  yes (h : H) (e : E) : p '' D.recognized h e = B.recognized (p h) e
  /-- Rejected successors project onto exactly the rejected successors. -/
  no (h : H) (e : E) : p '' D.rejected h e = B.rejected (p h) e

variable {p : H → S} {D : Dynamics H E} {B : Dynamics S E}

theorem Preserves.possible_image (h : Preserves p D B) (x : H) (e : E) :
    p '' D.possible x e = B.possible (p x) e := by
  rw [possible, image_union, h.yes, h.no]
  rfl

theorem Preserves.comp {q : S → K} {C : Dynamics K E}
    (h : Preserves p D B) (k : Preserves q B C) : Preserves (q ∘ p) D C where
  onto := k.onto.comp h.onto
  yes x e := by rw [Function.comp_def, ← Set.image_image q p, h.yes, k.yes]
  no x e := by rw [Function.comp_def, ← Set.image_image q p, h.no, k.no]

theorem Preserves.inertia (h : Preserves p D B) {V : H → F} {W : S → G}
    {d : F → G} (read : ∀ x, d (V x) = W (p x)) (law : D.Inertial V) : B.Inertial W := by
  intro s e t rejected
  obtain ⟨x, rfl⟩ := h.onto s
  rw [← h.no] at rejected
  obtain ⟨y, hy, rfl⟩ := rejected
  rw [← read, ← read, law hy]

/-- Both projected sets must be independent of the representative,
and no result may occur with both statuses. -/
def Compatible (D : Dynamics H E) (p : H → S) : Prop :=
  (∀ e, FactorsThrough (fun h ↦ p '' D.recognized h e) p) ∧
  (∀ e, FactorsThrough (fun h ↦ p '' D.rejected h e) p) ∧
  ∀ h e, Disjoint (p '' D.recognized h e) (p '' D.rejected h e)

theorem Preserves.compatible (h : Preserves p D B) : D.Compatible p := by
  refine ⟨?_, ?_, ?_⟩
  · intro e x y he
    simp only [h.yes, he]
  · intro e x y he
    simp only [h.no, he]
  · intro x e
    rw [h.yes, h.no]
    exact B.disjoint _ _

/-- A surjective summary admits exactly one dynamics precisely under this test. -/
theorem existsUnique_iff (D : Dynamics H E) (p : H → S) (hp : Surjective p) :
    (∃! B, Preserves p D B) ↔ D.Compatible p := by
  constructor
  · exact fun ⟨_,h,_⟩ ↦ h.compatible
  · rintro ⟨yes, no, sep⟩
    obtain ⟨r, hr⟩ := hp.hasRightInverse
    let B : Dynamics S E :=
      ⟨fun s e ↦ p '' D.recognized (r s) e,
       fun s e ↦ p '' D.rejected (r s) e, fun s e ↦ sep (r s) e⟩
    refine ⟨B, ⟨hp, fun x e ↦ yes e (hr (p x)).symm, fun x e ↦ no e (hr (p x)).symm⟩, ?_⟩
    intro C h
    apply Dynamics.ext <;> funext s e
    · exact (congrArg (fun a ↦ C.recognized a e) (hr s).symm).trans (h.yes (r s) e).symm
    · exact (congrArg (fun a ↦ C.rejected a e) (hr s).symm).trans (h.no (r s) e).symm

end Dynamics
end Normative
