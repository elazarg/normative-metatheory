module

public import Mathlib.Order.Comparable
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Card

/-!
# Acting on a report

Chapter 2 asks whether one policy works throughout a file. Chapter 4 compares
views for a fixed task, then report families for bounded numbers of acts.
-/

@[expose] public section

namespace Normative.Policy

variable {S X I J : Type*}

/-- The policy only chooses at observed values. An empty file therefore
admits a policy even when there are no acts. -/
def Feasible (v : S → I) (L : S → Set X) (F : Set S) (M : Set X) : Prop :=
  ∃ π : (v '' F) → X, ∀ z, π z ∈ M ∧ ∀ s ∈ F, v s = z.val → π z ∈ L s

/-- One common act is needed in each observed class. -/
theorem feasible_iff (v : S → I) (L : S → Set X) (F : Set S) (M : Set X) :
    Feasible v L F M ↔ ∀ i ∈ v '' F, ∃ x ∈ M, ∀ s ∈ F, v s = i → x ∈ L s := by
  constructor
  · rintro ⟨π, hπ⟩ i hi
    exact ⟨π ⟨i, hi⟩, hπ ⟨i, hi⟩⟩
  · intro h
    exact ⟨fun z => (h z.val z.property).choose, fun z => (h z.val z.property).choose_spec⟩

/-- The chapter 2 test for a policy on all situations. -/
theorem exists_policy_iff (v : S → I) (L : S → Set X) :
    Feasible v L Set.univ Set.univ ↔
      ∀ i ∈ Set.range v, (⋂ s, ⋂ (_ : v s = i), L s).Nonempty := by
  simp [feasible_iff, Set.Nonempty]

section Views

variable {v : S → I} {u : S → J} {L : S → Set X} {F : Set S} {M : Set X}

/-- If a view only merges comparable requirements, it preserves feasibility.
Within each new cell use the old policy at a minimal requirement set. -/
theorem Feasible.transfer (hp : Feasible u L F M) (hF : F.Finite)
    (h : ∀ s t, IncompRel (· ⊆ ·) (L s) (L t) → v s = v t → u s = u t) :
    Feasible v L F M := by
  rw [feasible_iff] at hp ⊢
  rintro i ⟨s₀, hs₀, he⟩
  let cell := {s ∈ F | v s = i}
  have hcell : cell.Finite := hF.sep _
  obtain ⟨s, hs, hmin⟩ := hcell.exists_minimalFor L cell ⟨s₀, hs₀, he⟩
  obtain ⟨x, hx, hgood⟩ := hp (u s) ⟨s, hs.1, rfl⟩
  refine ⟨x, hx, ?_⟩
  intro t ht hti
  by_cases hst : L s ⊆ L t
  · exact hst (hgood s hs.1 rfl)
  · have hts : ¬ L t ⊆ L s := fun hle => hst (hmin ⟨ht, hti⟩ hle)
    exact hgood t ht (h t s ⟨hts, hst⟩ (hti.trans hs.2.symm))

/-- A two-act menu detects whether two incomparable situations are separated. -/
theorem feasible_pair_iff (v : S → I) {s t : S} {x y : X}
    (hx : x ∈ L s) (hxt : x ∉ L t) (hy : y ∈ L t) (hys : y ∉ L s) :
    Feasible v L {s, t} {x, y} ↔ v s ≠ v t := by
  simp [feasible_iff, hx, hxt, hy, hys, eq_comm (a := v t)]

/-- Only equalities on incomparable pairs matter for a fixed task.
The ambient sets of situations and acts may be infinite. -/
theorem same_tasks_iff (v : S → I) (u : S → J) (L : S → Set X) :
    (∀ F : Set S, F.Finite → ∀ M, Feasible v L F M ↔ Feasible u L F M) ↔
    ∀ s t, IncompRel (· ⊆ ·) (L s) (L t) → (v s = v t ↔ u s = u t) := by
  constructor
  · intro h s t hst
    obtain ⟨x, hx, hxt⟩ := Set.not_subset.mp hst.1
    obtain ⟨y, hy, hys⟩ := Set.not_subset.mp hst.2
    have hab := h {s, t} (Set.finite_singleton t |>.insert s) {x, y}
    rw [feasible_pair_iff v hx hxt hy hys, feasible_pair_iff u hx hxt hy hys] at hab
    exact not_iff_not.mp hab
  · intro h F hF M
    exact ⟨fun hp => hp.transfer hF (fun s t hs => (h s t hs).mpr),
      fun hp => hp.transfer hF (fun s t hs => (h s t hs).mp)⟩

end Views

section Reports

/-- A report family may overlap. Each member is the set of situations
compatible with one realized report. -/
def reports {H : Type*} (p : H → S) (r : H → I) : Set (Set S) :=
  (fun i => p '' {h | r h = i}) '' Set.range r

/-- Each report admits a common act. -/
def OnReports (E : Set (Set S)) (L : S → Set X) : Prop :=
  ∀ A ∈ E, ∃ x, ∀ s ∈ A, x ∈ L s

theorem feasible_iff_onReports {H : Type*} (p : H → S) (r : H → I) (L : S → Set X) :
    Feasible r (fun h => L (p h)) Set.univ Set.univ ↔ OnReports (reports p r) L := by
  simp [feasible_iff, OnReports, reports]

/-- Some report admits all situations in the test set. -/
def Together (E : Set (Set S)) (K : Set S) : Prop := ∃ A ∈ E, K ⊆ A

/-- To refute a common act, it suffices to exhibit one failure per act. -/
theorem not_onReports_iff (E : Set (Set S)) (L : S → Set X) :
    ¬ OnReports E L ↔ ∃ w : X → S, Together E (Set.range w) ∧ ∀ x, x ∉ L (w x) := by
  constructor
  · intro hn
    unfold OnReports at hn
    push Not at hn
    obtain ⟨A, hA, h⟩ := hn
    refine ⟨fun x => (h x).choose, ⟨A, hA, ?_⟩, fun x => (h x).choose_spec.2⟩
    rintro _ ⟨x, rfl⟩
    exact (h x).choose_spec.1
  · rintro ⟨w, ⟨A, hA, hw⟩, h⟩ hp
    obtain ⟨x, hx⟩ := hp A hA
    exact h x (hx (w x) (hw (Set.mem_range_self x)))

/-- Give each act a single situation where it fails. -/
theorem onReports_avoid_iff (E : Set (Set S)) (w : X → S) :
    OnReports E (fun s => {x | w x ≠ s}) ↔ ¬ Together E (Set.range w) := by
  constructor
  · rintro hp ⟨A, hA, hw⟩
    obtain ⟨x, hx⟩ := hp A hA
    exact hx (w x) (hw (Set.mem_range_self x)) rfl
  · intro hn A hA
    have h : ¬ Set.range w ⊆ A := fun hw => hn ⟨A, hA, hw⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp h
    exact ⟨x, fun s hs he => hx (he.symm ▸ hs)⟩

/-- The unrestricted version at a fixed act type. -/
theorem same_reports_for_iff (X : Type*) (E E' : Set (Set S)) :
    (∀ L : S → Set X, OnReports E L ↔ OnReports E' L) ↔
    ∀ w : X → S, Together E (Set.range w) ↔ Together E' (Set.range w) := by
  constructor
  · intro h w
    exact not_iff_not.mp ((onReports_avoid_iff E w).symm.trans
      ((h _).trans (onReports_avoid_iff E' w)))
  · intro h L
    apply not_iff_not.mp
    simp only [not_onReports_iff, h]

universe u

/-- The chapter 4 comparison for all tasks with at most m acts. -/
theorem same_reports_iff {S : Type u} (E E' : Set (Set S)) (m : ℕ) :
    (∀ (X : Type u) [Finite X], Nat.card X ≤ m →
      ∀ L : S → Set X, OnReports E L ↔ OnReports E' L) ↔
    ∀ K : Set S, K.Finite → K.ncard ≤ m → (Together E K ↔ Together E' K) := by
  constructor
  · intro h K hK hKm
    let : Finite K := hK.to_subtype
    have ht := (same_reports_for_iff K E E').mp (h K hKm) Subtype.val
    rwa [Subtype.range_val] at ht
  · intro h X hX hXm
    apply (same_reports_for_iff X E E').mpr
    intro w
    rw [← Set.image_univ]
    apply h _ (Set.finite_univ.image w)
    exact (Set.ncard_image_le Set.finite_univ).trans ((Set.ncard_univ X).le.trans hXm)

end Reports

end Normative.Policy
