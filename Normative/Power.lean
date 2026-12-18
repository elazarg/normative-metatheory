module

public import Normative.Dynamics
public import Mathlib.Data.Set.Lattice.Bounded

/-! Chapters 1 and 4. A guarantee needs a possible outcome. Success
conditional on recognition and guaranteed recognition are different tests. -/

@[expose] public section

namespace Normative

open Set

variable {S H E O : Type*}

/-- Even an impossible goal would pass a bare subset test on an empty set. -/
def Secures (results goal : Set O) : Prop := results.Nonempty ∧ results ⊆ goal

theorem secures_image (p : H → S) (R : Set H) (Y : Set S) :
    Secures (p '' R) Y ↔ Secures R (p ⁻¹' Y) := by
  rw [Secures, Secures, image_nonempty, image_subset_iff]

namespace Dynamics

/-- Require the attempt to count and attain its goal in every outcome. -/
def Guarantees (D : Dynamics S E) (s : S) (e : E) (Y : Set S) : Prop :=
  Secures (D.recognized s e) Y ∧ D.rejected s e = ∅

theorem guarantees_iff (D : Dynamics S E) (s : S) (e : E) (Y : Set S) :
    D.Guarantees s e Y ↔ Secures (D.possible s e) Y ∧ D.possible s e = D.recognized s e := by
  constructor
  · rintro ⟨h, r⟩
    simp [possible, r, h]
  · rintro ⟨h, eq⟩
    rw [eq] at h
    exact ⟨h, by rw [rejected_eq, eq, sdiff_self]⟩

variable {p : H → S} {D : Dynamics H E} {B : Dynamics S E}

theorem Preserves.guarantees (h : Preserves p D B) (x : H) (e : E) (Y : Set S) :
    B.Guarantees (p x) e Y ↔ D.Guarantees x e (p ⁻¹' Y) := by
  rw [Guarantees, Guarantees, ← h.yes, ← h.no, secures_image, image_eq_empty]

/-- A finite sequence of observed labels and recognition bits, in time order. -/
def endpoints (D : Dynamics S E) : List (E × Bool) → S → Set S
  | [], s => {s}
  | (e, b) :: w, s =>
    {t | ∃ u ∈ (if b then D.recognized s e else D.rejected s e), t ∈ endpoints D w u}

theorem Preserves.paths (h : Preserves p D B) (w : List (E × Bool)) (x : H) :
    p '' D.endpoints w x = B.endpoints w (p x) := by
  induction w generalizing x with
  | nil => simp [endpoints]
  | cons step w ih =>
    obtain ⟨e,b⟩ := step
    have step : p '' (if b then D.recognized x e else D.rejected x e) =
        (if b then B.recognized (p x) e else B.rejected (p x) e) := by
      cases b
      · exact h.no x e
      · exact h.yes x e
    rw [endpoints, endpoints, ← step]
    ext t
    constructor
    · rintro ⟨z, ⟨u, hu, hz⟩, rfl⟩
      exact ⟨p u, mem_image_of_mem _ hu, ih u ▸ mem_image_of_mem _ hz⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, ht⟩
      rw [← ih] at ht
      obtain ⟨z,hz,rfl⟩ := ht
      exact ⟨z, ⟨u,hu,hz⟩, rfl⟩

end Dynamics

open scoped Classical in
/-- At one report an act must be available at every compatible point. -/
noncomputable def replies (I : Set H) (R : H → Set O) : Option (Set O) :=
  if ∀ h ∈ I, (R h).Nonempty then some (⋃ h ∈ I, R h) else none

theorem replies_iff (I : Set H) (R : H → Set O) (Y : Set O) :
    (∀ h ∈ I, Secures (R h) Y) ↔ ∃ Z, replies I R = some Z ∧ Z ⊆ Y := by
  simp [Secures, replies, iUnion_subset_iff, forall_and]

/-- All goals together identify exactly availability and the union when available. -/
theorem same_guarantees_iff (I : Set H) (R : H → Set O) (J : Set S) (T : S → Set O) :
    (∀ Y, (∀ h ∈ I, Secures (R h) Y) ↔ (∀ s ∈ J, Secures (T s) Y)) ↔
      replies I R = replies J T := by
  simp_rw [replies_iff]
  cases replies I R <;> cases replies J T <;> simp only [Option.some.injEq, exists_eq_left',
    reduceCtorEq, false_and, exists_const, false_iff, iff_false, not_forall, not_not, implies_true]
  · exact ⟨_, Set.Subset.rfl⟩
  · exact ⟨_, Set.Subset.rfl⟩
  · exact ⟨eq_of_forall_ge_iff, by rintro rfl Y; rfl⟩

end Normative
