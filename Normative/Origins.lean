module

public import Normative.System

/-! Chapter 1. Source restrictions and the projection of moral impact.
In a history list the newest event comes first. -/

@[expose] public section

namespace Normative
open Function Set

variable {S N I E A : Type*}

/-- The intersection of the moral bounds at situations with equal sources. -/
def permittedBySources (u : S → I) (M : S → Set N) (s : S) : Set N :=
  {n | ∀ t, u t = u s → n ∈ M t}

theorem greatest_source_bound (u : S → I) (M : S → Set N) :
    IsGreatest {L : S → Set N | FactorsThrough L u ∧ L ≤ M} (permittedBySources u M) := by
  refine ⟨⟨?_, fun s _ h ↦ h s rfl⟩, ?_⟩
  · intro s t he
    simp only [permittedBySources, he]
  · rintro L ⟨h, le⟩ s n hn t e
    exact le t (h e ▸ hn)

/-- A practice can be subject to a hidden test of acceptance on a given
view exactly when force respects practice and endorsement carries across
equal views wherever the standard is practiced. -/
theorem hidden_attitude_iff (u : S → I) (P V : S → Set N) :
    (∃ J : I → Set N, ∀ s, V s = P s ∩ J (u s)) ↔
      V ≤ P ∧ ∀ s t, u s = u t → V s ∩ P t ⊆ V t := by
  constructor
  · rintro ⟨J,h⟩
    constructor
    · intro s
      rw [h]
      exact inter_subset_left
    · intro s t e
      rw [h, h, e]
      exact fun _ a ↦ ⟨a.2, a.1.2⟩
  · rintro ⟨bound, share⟩
    refine ⟨fun i ↦ {n | ∃ s, u s = i ∧ n ∈ V s}, fun t ↦ ?_⟩
    ext n
    exact ⟨fun hn ↦ ⟨bound t hn, t, rfl, hn⟩,
      fun ⟨hp, s, e, hn⟩ ↦ share s t e ⟨hn, hp⟩⟩

namespace History

variable {X : A → Type*}

/-- The full tree. Restricting the alphabet to actual occurrences is a
substantive choice of frame. -/
def tree : Frame (List E) E := fun w e ↦ {e :: w}

/-- A designated, recognized act seeds a new moral duty. An old seed lasts
only while that same duty remains morally live. -/
def produced (k : System (List E) E N X) (J : Set E) (M : List E → Set N) :
    List E → Set N
  | [] => ∅
  | e :: w => {n | n ∈ M (e :: w) ∧
      (n ∈ produced k J M w ∨ (e ∈ J ∧ e :: w ∈ k.recognized w e ∧ n ∉ M w))}

/-- Compare only the indicated duties. A founding power can lie outside D. -/
def Impact (D : Set N) (J : Set E) (k m : System (List E) E N X) : Prop :=
  m.possible = tree ∧ ∀ w, k.force w ∩ D = produced k J m.force w ∩ D

def Pedigree (D : Set N) (J : Set E) (k : System (List E) E N X) : Prop :=
  k.force [] ∩ D = ∅ ∧ ∀ w e n, n ∈ D → n ∈ k.force (e :: w) → n ∉ k.force w → e ∈ J

variable {D : Set N} {J : Set E} {k m : System (List E) E N X}

theorem Impact.bound (h : Impact D J k m) (w : List E) : k.force w ∩ D ⊆ m.force w := by
  rw [h.2 w]
  cases w with
  | nil => exact fun _ hn ↦ False.elim hn.1
  | cons => exact fun _ hn ↦ hn.1.1

theorem Impact.pedigree (h : Impact D J k m) : Pedigree D J k := by
  refine ⟨by rw [h.2]; simp [produced], ?_⟩
  intro w e n hd hn fresh
  have hit : n ∈ produced k J m.force (e :: w) ∩ D := h.2 _ ▸
    (show n ∈ k.force (e :: w) ∩ D from ⟨hn, hd⟩)
  rcases hit.1.2 with old | seed
  · have prior : n ∈ k.force w ∩ D := (h.2 w).symm ▸
      (show n ∈ produced k J m.force w ∩ D from ⟨old, hd⟩)
    exact (fresh prior.1).elim
  · exact seed.1

/-- Forgetting an unrestricted moral system leaves precisely a test on origins. -/
theorem hidden_impact_iff (frame : k.possible = tree) (D : Set N) (J : Set E) :
    (∃ m, Impact D J k m) ↔ Pedigree D J k := by
  refine ⟨fun ⟨_,h⟩ ↦ h.pedigree, ?_⟩
  rintro ⟨start, adds⟩
  let m : System (List E) E N X :=
    { toDynamics := Dynamics.mark tree (fun _ _ _ ↦ True)
      force := fun w ↦ k.force w ∩ D
      conduct := k.conduct
      inertia := fun _ _ _ h ↦ (h.2 trivial).elim }
  refine ⟨m, Dynamics.possible_mark _ _, ?_⟩
  intro w
  induction w with
  | nil => simp [start, produced]
  | cons e w ih =>
    ext n
    constructor
    · rintro ⟨hn,hd⟩
      refine ⟨⟨⟨hn,hd⟩, ?_⟩, hd⟩
      by_cases old : n ∈ k.force w
      · have prior : n ∈ produced k J m.force w ∩ D := ih ▸
          (show n ∈ k.force w ∩ D from ⟨old,hd⟩)
        exact Or.inl prior.1
      · have change : k.force (e :: w) ≠ k.force w := fun eq ↦ old (eq ▸ hn)
        have step : e :: w ∈ k.possible w e := by rw [frame]; exact rfl
        exact Or.inr ⟨adds w e n hd hn old, k.recognized_of_change step change, fun h ↦ old h.1⟩
    · exact fun h ↦ h.1.1

/-- If recognition always requires a live grant, applying impact even to
founding grants makes every recognized act impossible. -/
theorem Impact.no_bootstrap (h : Impact univ J k m)
    (needs : ∀ w e t, t ∈ k.recognized w e → (k.force w).Nonempty) :
    ∀ w e, k.recognized w e = ∅ := by
  have empty : ∀ w, k.force w = ∅ := by
    intro w
    induction w with
    | nil => simpa using h.pedigree.1
    | cons e w ih =>
      apply Set.eq_empty_of_forall_notMem
      intro n hn
      have hit : n ∈ produced k J m.force (e :: w) ∩ univ := by
        rw [← h.2]
        exact ⟨hn, trivial⟩
      have old : produced k J m.force w = ∅ := by simpa [ih] using (h.2 w).symm
      rcases hit.1.2 with prior | seed
      · exact Set.notMem_empty _ (old ▸ prior)
      · exact (needs w e _ seed.2.1).ne_empty ih
  exact fun w e ↦ Set.eq_empty_of_forall_notMem fun t ht ↦ (needs w e t ht).ne_empty (empty w)

end History
end Normative
