module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Lattice.Bounded

/-! A single in-scope issue in Chapter 2. A sign is a Bool, positive when true.
The warranted finding is an Option Bool, with none for an open question.
Neither the facts nor the effect of issuing a finding is part of this policy. -/

@[expose] public section

namespace Normative.Evidence

open Set

/-- Ground identities need not coincide with their contents. Higher priority wins. -/
structure Issue (I G P : Type*) where
  /-- The grounds considered for this issue. -/
  grounds : Set G
  /-- Only finitely many grounds compete for priority. -/
  finite : grounds.Finite
  /-- The items jointly needed to activate each ground. -/
  required : G → Set I
  /-- The conclusion supported by a ground, with `true` for affirmation. -/
  sign : G → Bool
  /-- The priority assigned to each ground. -/
  priority : G → P

variable {I G P : Type*}

section Support
variable (q : Issue I G P) (B : Set I)

/-- Grounds for which the record contains every required item. -/
def active : Set G := {g ∈ q.grounds | q.required g ⊆ B}

/-- Conclusions supported before comparing priorities. -/
def raw : Set Bool := q.sign '' active q B

theorem raw_mono : Monotone (raw q) := by
  intro A B h
  exact image_mono fun _ hg => ⟨hg.1, hg.2.trans h⟩

theorem raw_bounds {A : Set (Set I)} (h : B ∈ A) :
    raw q (⋂₀ A) ⊆ raw q B ∧ raw q B ⊆ raw q (⋃₀ A) :=
  ⟨raw_mono q (sInter_subset_of_mem h), raw_mono q (subset_sUnion_of_mem h)⟩

end Support

variable [Preorder P] (q : Issue I G P) (B : Set I)

/-- Maximality compares individual grounds before we forget their identities. -/
def selected : Set Bool :=
  q.sign '' {g | MaximalFor (· ∈ active q B) q.priority g}

theorem selected_eq_raw (h : (raw q B).Subsingleton) : selected q B = raw q B := by
  refine Subset.antisymm (image_mono fun _ hg => hg.1) ?_
  rintro b ⟨g, hg, rfl⟩
  have fin : (active q B).Finite := q.finite.subset fun _ ha => ha.1
  obtain ⟨k, hk⟩ := fin.exists_maximalFor q.priority _ ⟨g, hg⟩
  exact ⟨k, hk, h ⟨k, hk.1, rfl⟩ ⟨g, hg, rfl⟩⟩

open scoped Classical in
/-- The judge's guidance is the singleton containing this finding. -/
noncomputable def warrant : Option Bool :=
  if {true} = selected q B then some true
  else if {false} = selected q B then some false
  else none

open scoped Classical in
/-- Whether active grounds support both signs. -/
noncomputable def conflict : Bool := decide (true ∈ raw q B ∧ false ∈ raw q B)

/-- Recover the signs supported before priority from a finding and the conflict bit. -/
def decode (finding : Option Bool) (both : Bool) : Set Bool :=
  if both then univ else {b | finding = some b}

/-- One bit, recorded before priority is applied, suffices to recover raw support. -/
theorem recover : decode (warrant q B) (conflict q B) = raw q B := by
  by_cases h : true ∈ raw q B ∧ false ∈ raw q B
  · ext b
    cases b <;> simp [decode, conflict, h.1, h.2]
  have hs : (raw q B).Subsingleton := by
    rintro (_ | _) ha (_ | _) hb
    · rfl
    · exact (h ⟨hb, ha⟩).elim
    · exact (h ⟨ha, hb⟩).elim
    · rfl
  unfold warrant
  rw [selected_eq_raw q B hs]
  rcases subsingleton_iff_eq_empty_or_singleton.mp hs with he | ⟨b, he⟩
  · simp [decode, conflict, he]
  · cases b <;> simp [decode, conflict, he]

/-- With no negative support, warrant for affirmation and positive support agree. -/
theorem warrant_positive_iff (h : false ∉ raw q B) :
    warrant q B = some true ↔ true ∈ raw q B := by
  simpa [decode, conflict, h] using congrArg (fun s => true ∈ s) (recover q B)

/-- Even all records together cannot distinguish silence from two tied opposing
grounds that require the same item. Thus warrant alone cannot recover support. -/
theorem warrant_insufficient :
    ∃ q r : Issue Unit Bool ℕ, warrant q = warrant r ∧ raw q ≠ raw r := by
  let issue (s : Set Bool) : Issue Unit Bool ℕ :=
    ⟨s, toFinite _, fun _ => {()}, id, fun _ => 0⟩
  refine ⟨issue ∅, issue univ, ?_, ?_⟩
  · funext A
    unfold warrant selected
    by_cases h : () ∈ A <;>
      simp [MaximalFor, active, issue, h, Set.ext_iff, Bool.forall_bool]
  · intro h
    have := congrFun h univ
    exact empty_ne_univ (α := Bool) (by simpa [raw, active, issue] using this)

/-- The itemwise lower and upper bounds give attainable answers for every
monotone test precisely when both extremes are possible complete records. -/
theorem exact_bounds_iff (A : Set (Set I)) :
    (∀ f : Set I → Prop, Monotone f → f (⋂₀ A) ∈ f '' A ∧ f (⋃₀ A) ∈ f '' A) ↔
    ⋂₀ A ∈ A ∧ ⋃₀ A ∈ A := by
  constructor
  · intro h
    obtain ⟨L, hL, eqL⟩ := (h (fun B => ¬ B ⊆ ⋂₀ A)
      (fun _ _ hsub hn h' => hn (hsub.trans h'))).1
    obtain ⟨U, hU, eqU⟩ := (h (fun B => ⋃₀ A ⊆ B)
      (fun _ _ hsub h' => h'.trans hsub)).2
    have hl : L ⊆ ⋂₀ A := Classical.byContradiction fun hn => (eqL.mp hn) Subset.rfl
    have hu : ⋃₀ A ⊆ U := eqU.mpr Subset.rfl
    exact ⟨(Subset.antisymm hl (sInter_subset_of_mem hL)) ▸ hL,
      (Subset.antisymm (subset_sUnion_of_mem hU) hu) ▸ hU⟩
  · rintro ⟨hl, hu⟩ f _
    exact ⟨mem_image_of_mem f hl, mem_image_of_mem f hu⟩

end Normative.Evidence
