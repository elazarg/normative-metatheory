module

public import Normative.Identity
public import Normative.ReportChoice

/-!
# Choosing a plan before the claims are known

A plan reserves one unit for each named claim in a finite set. Extra
reservations are allowed. Compare explanations of the *same counts*.
The report is fixed, but the ranking can be designed after the claim
assignment has been specified.
-/

@[expose] public section

namespace Normative.Recovery

open Finset

variable {P I C : Type*} {A : P → Finset C}

/-- Plans that cover the claims established at a given record. -/
def plans (A : P → Finset C) (s : P) : Set (Finset C) := {B | A s ⊆ B}

theorem plans_subset_iff (A : P → Finset C) (s t : P) :
    plans A s ⊆ plans A t ↔ A t ⊆ A s :=
  ⟨fun h => h (show A s ∈ plans A s from Finset.Subset.rfl),
   fun h _ hb => h.trans hb⟩

/-- One priority ranking per report for every possible menu of plans. -/
theorem objective_iff (K : Channel P I) (A : P → Finset C) :
    (∃ R, K.AlignedObjective (plans A) R) ↔
      ∀ i, ∀ s ∈ K.cell i, ∀ t ∈ K.cell i, A s ⊆ A t ∨ A t ⊆ A s := by
  simp only [Channel.alignedObjective_iff, plans_subset_iff, or_comm]

/-- The minimum number of named reservations covering two possible
records. This may exceed both separate budgets. -/
theorem joint_budget_iff [DecidableEq C] (A : P → Finset C) (s t : P) (b : ℕ) :
    (∃ B ∈ plans A s ∩ plans A t, B.card ≤ b) ↔
      (A t).card + (A s \ A t).card ≤ b := by
  rw [Nat.add_comm, card_sdiff_add_card]
  exact ⟨fun ⟨_, h, hb⟩ => (card_le_card (union_subset h.1 h.2)).trans hb,
    fun h => ⟨_, ⟨subset_union_left, subset_union_right⟩, h⟩⟩

/-- In a minimal obstruction each record needs a claim missing everywhere
else in the obstruction. Omitting that claim gives the separating plan. -/
theorem essential_iff [Preorder P] [OrderTop P] (mono : Monotone A) (B : Set P) :
    Channel.Essential (plans A) B ↔
      ∀ s ∈ B, ∃ c ∈ A s, ∀ t ∈ B, t ≠ s → c ∉ A t := by
  classical
  constructor
  · intro he s hs
    obtain ⟨x, hx, good⟩ := he s hs
    obtain ⟨c, hc, hn⟩ := Finset.not_subset.mp hx
    exact ⟨c, hc, fun t ht ne hct => hn (good t ht ne hct)⟩
  · intro h s hs
    obtain ⟨c, hc, hn⟩ := h s hs
    refine ⟨(A ⊤).erase c, fun sub => notMem_erase _ _ (sub hc), ?_⟩
    intro t ht ne
    exact subset_erase.mpr ⟨mono le_top, hn t ht ne⟩

variable [Preorder P] [OrderBot P] {f : P → ℕ}

/-- For each explanation the planner may select a different plan. -/
theorem guaranteed_budget_iff (hf : Monotone f) (s t : P) (b : ℕ) :
    (∀ (C : Type) (A : P → Finset C), Explains f A →
      ∃ B ∈ plans A s ∩ plans A t, B.card ≤ b) ↔ f t + distance f s t ≤ b := by
  classical
  constructor
  · intro h
    have ha : Explains f (fun p => range (f p)) :=
      ⟨range_mono.comp hf, fun _ => card_range _⟩
    have lo := (ha.bounds s t).1.trans (ha.bounds s t).2
    obtain ⟨A, hA, eq⟩ := (sharp_bounds hf s t _).mpr ⟨lo, le_rfl⟩
    simpa only [hA.2, eq] using (joint_budget_iff ..).mp (h _ A hA)
  · intro h C A hA
    apply (joint_budget_iff ..).mpr
    rw [hA.2]
    exact (Nat.add_le_add_left (hA.bounds s t).2 _).trans h

/-- A report works in every explanation iff every comparison of counts
within a report already forces the corresponding inclusion of claims. -/
theorem all_objectives_iff (hf : Monotone f) (K : Channel P I) :
    (∀ (C : Type) (A : P → Finset C), Explains f A →
      ∃ R, K.AlignedObjective (plans A) R) ↔
      ∀ i, ∀ s ∈ K.cell i, ∀ t ∈ K.cell i, f s ≤ f t → distance f s t = 0 := by
  constructor
  · intro h i s hs t ht le
    refine (forced_subset_iff hf s t).mp fun C A hA => ?_
    rcases (objective_iff K A).mp (h C A hA) i s hs t ht with sub | sub
    · exact sub
    · rw [← hA.2, ← hA.2] at le
      exact (eq_of_subset_of_card_le sub le).symm.subset
  · intro h C A hA
    apply (objective_iff K A).mpr
    intro i s hs t ht
    rcases le_total (f s) (f t) with le | le
    · exact .inl ((forced_subset_iff hf s t).mpr (h i s hs t ht le) C A hA)
    · exact .inr ((forced_subset_iff hf t s).mpr (h i t ht s hs le) C A hA)

omit [OrderBot P] in
/-- No report is needed in at least one explanation, whatever the counts. -/
theorem some_objective (hf : Monotone f) (K : Channel P I) :
    ∃ A : P → Finset ℕ, Explains f A ∧ ∃ R, K.AlignedObjective (plans A) R := by
  refine ⟨fun p => range (f p), ⟨range_mono.comp hf, fun _ => card_range _⟩,
    (objective_iff ..).mpr fun _ s _ t _ => ?_⟩
  exact (le_total (f s) (f t)).imp (fun h => range_mono h) (fun h => range_mono h)

/-- In one release profile, identification up to a single renaming
is exactly what is needed to dispense with the report in every model. -/
theorem no_report_iff_unique [OrderTop P] (hf : Monotone f) :
    (∀ (C : Type) (A : P → Finset C), Explains f A →
      ∃ R, (Channel.read (fun _ : P => ())).AlignedObjective (plans A) R) ↔
    ∀ (C : Type) (A : P → Finset C), Explains f A → Numbered A := by
  rw [all_objectives_iff hf, unique_iff hf]
  simp [Channel.read, Channel.cell]

omit [OrderBot P] in
/-- If names are fixed but the assignment is hidden from the designer,
even full information about the record cannot resolve a proper nonempty
subset of names. A swap of two names preserves all the counts. -/
theorem shared_objective_iff [OrderTop P] (hA : Explains f A) (K : Channel P I) :
    (∃ R, ∀ B : P → Finset C, Explains f B → B ⊤ = A ⊤ →
      K.AlignedObjective (plans B) R) ↔ ∀ s, f s = 0 ∨ f s = f ⊤ := by
  classical
  constructor
  · rintro ⟨R, h⟩ s
    by_contra bad
    obtain ⟨a, ha⟩ := nonempty_of_ne_empty (show A s ≠ ∅ by
      intro e
      exact bad (.inl ((hA.2 s).symm.trans (card_eq_zero.mpr e))))
    obtain ⟨b, hb, hn⟩ := (ssubset_iff_of_subset (hA.1 (le_top : s ≤ ⊤))).mp
      ⟨hA.1 le_top, fun le => bad (.inr (by
        rw [← hA.2, ← hA.2, Finset.Subset.antisymm le (hA.1 le_top)]))⟩
    let σ := Equiv.swap a b
    let B := fun t => (A t).image σ
    have hB : Explains f B :=
      ⟨(image_mono σ).comp hA.1, fun t =>
        (card_image_of_injective _ σ.injective).trans (hA.2 t)⟩
    have top : B ⊤ = A ⊤ := by
      refine eq_of_subset_of_card_le ?_ (by rw [hA.2, hB.2])
      intro c hc
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
      by_cases ea : u = a
      · simpa [σ, ea] using hb
      by_cases eb : u = b
      · simpa [σ, eb] using hA.1 (le_top : s ≤ ⊤) ha
      rwa [show σ u = u from Equiv.swap_apply_of_ne_of_ne ea eb]
    obtain ⟨i, hi⟩ := K.total s
    have comp := (h A hA rfl i s hi).nested (h B hB top i s hi)
    rw [plans] at comp
    have eq : B s = A s := by
      rcases comp with sub | sub
      · exact eq_of_subset_of_card_le (sub (show A s ∈ plans A s from Finset.Subset.rfl))
          (by rw [hA.2, hB.2])
      · exact (eq_of_subset_of_card_le (sub (show B s ∈ plans B s from Finset.Subset.rfl))
          (by rw [hA.2, hB.2])).symm
    exact hn (eq ▸ (show b ∈ B s from mem_image.mpr ⟨a, ha, Equiv.swap_apply_left a b⟩))
  · intro h
    have fixed (B : P → Finset C) (hB : Explains f B) (top : B ⊤ = A ⊤) (s : P) :
        B s = if f s = 0 then ∅ else A ⊤ := by
      split
      · exact card_eq_zero.mp ((hB.2 s).trans (by assumption))
      · rw [← top]
        exact eq_of_subset_of_card_le (hB.1 le_top) (by
          rw [hB.2, hB.2, (h s).resolve_left (by assumption)])
    have nested : ∀ s t, f s ≤ f t → A s ⊆ A t := by
      intro s t le
      rw [fixed A hA rfl s, fixed A hA rfl t]
      split_ifs <;> first | exact empty_subset _ | exact Finset.Subset.rfl | omega
    obtain ⟨R, hr⟩ := (objective_iff K A).mpr fun _ s _ t _ =>
      (le_total (f s) (f t)).imp (nested s t) (nested t s)
    refine ⟨R, fun B hB top => ?_⟩
    have eq : B = A := funext fun s => (fixed B hB top s).trans (fixed A hA rfl s).symm
    exact eq.symm ▸ hr

end Normative.Recovery
