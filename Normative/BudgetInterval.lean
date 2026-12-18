module

public import Normative.Reservations

/-!
# Every intermediate reservation budget is attained

Move b to a whenever b is present without a. No report's union can
grow, and no union can shrink by more than one. The union of any pair
witnessing incomparability strictly shrinks. Summing over subfiles
therefore gives a decreasing natural number.
-/

@[expose] public section

namespace Normative.Recovery
open Finset

variable {C P : Type} [DecidableEq C] {a b : C} {S T : Finset C}

/-- Replace `b` by `a` when this preserves the size of the set. -/
def shift (a b : C) (S : Finset C) : Finset C :=
  if b ∈ S ∧ a ∉ S then insert a (S.erase b) else S

theorem shift_card (a b : C) (S : Finset C) : #(shift a b S) = #S := by
  unfold shift
  split
  · rename_i h
    rw [card_insert_of_notMem (fun ha ↦ h.2 (mem_of_mem_erase ha)), card_erase_add_one h.1]
  · rfl

theorem shift_mono (a b : C) : Monotone (shift a b) := by
  intro S T h x hx
  change S ⊆ T at h
  simp only [shift, subset_iff] at *
  grind

variable (A : P → Finset C) (K : Finset P)

/-- A budget is exactly the size of a union. -/
theorem reserve_iff (k : ℕ) :
    (∃ B : Finset C, (∀ s ∈ K, B ∈ plans A s) ∧ #B ≤ k) ↔ #(K.biUnion A) ≤ k :=
  ⟨fun ⟨_, h, le⟩ ↦ (card_le_card (biUnion_subset_iff_forall_subset.mpr h)).trans le,
    fun le ↦ ⟨_, fun _ h ↦ subset_biUnion_of_mem A h, le⟩⟩

theorem shift_budget (a b : C) :
    #(K.biUnion (shift a b ∘ A)) ≤ #(K.biUnion A) ∧
    #(K.biUnion A) ≤ #(K.biUnion (shift a b ∘ A)) + 1 := by
  constructor
  · rw [← shift_card a b (K.biUnion A)]
    apply card_le_card
    exact biUnion_subset_iff_forall_subset.mpr fun s hs ↦
      shift_mono a b (subset_biUnion_of_mem A hs)
  · apply le_trans _ (card_insert_le b _)
    apply card_le_card
    intro x hx
    obtain ⟨s, hs, mem⟩ := mem_biUnion.mp hx
    by_cases eq : x = b
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert.mpr
    right
    apply mem_biUnion.mpr
    refine ⟨s, hs, ?_⟩
    simp only [Function.comp_apply, shift]
    split <;> simp [mem, eq]

private theorem strict [DecidableEq P] {s t : P} (ha : a ∈ A s) (na : a ∉ A t)
    (hb : b ∈ A t) (nb : b ∉ A s) :
    #(({s,t} : Finset P).biUnion (shift a b ∘ A)) < #(({s,t} : Finset P).biUnion A) := by
  apply card_lt_card
  simp [shift, nb, hb, na, biUnion_insert]
  simp only [Finset.ssubset_def, subset_iff, mem_union, mem_insert, mem_erase]
  grind

/-- Take the worst report of a channel. An empty report contributes
zero to both budgets. -/
def advanceBudget (cells : Finset (Finset P)) (A : P → Finset C) :=
  cells.sup fun K ↦ #(K.biUnion A)

/-- Worst budget when the planner can wait until the actual record is known. -/
def delayedBudget (cells : Finset (Finset P)) (f : P → ℕ) :=
  cells.sup fun K ↦ K.sup f

variable [Preorder P] {f : P → ℕ} {A}

theorem delayed_le (cells : Finset (Finset P)) (ha : Explains f A) :
    delayedBudget cells f ≤ advanceBudget cells A := by
  apply Finset.sup_le
  intro K hk
  apply Finset.sup_le
  intro s hs
  rw [← ha.2]
  exact (card_le_card (subset_biUnion_of_mem A hs)).trans
    (le_sup (f := fun K ↦ #(K.biUnion A)) hk)

private theorem incomparable (ha : Explains f A) {k : ℕ} (lo : K.sup f ≤ k)
    (hi : k < #(K.biUnion A)) : ∃ s ∈ K, ∃ t ∈ K, ∃ a ∈ A s, ∃ b ∈ A t, a ∉ A t ∧ b ∉ A s := by
  have ne : K.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at hi
  obtain ⟨s, hs, max⟩ := exists_mem_eq_sup K ne f
  have notsub : ¬ K.biUnion A ⊆ A s := by
    intro sub
    have := card_le_card sub
    rw [ha.2, ← max] at this
    omega
  obtain ⟨b, h, nb⟩ := not_subset.mp notsub
  obtain ⟨t, ht, hb⟩ := mem_biUnion.mp h
  have miss : ¬ A s ⊆ A t := by
    intro sub
    have eq := eq_of_subset_of_card_le sub (by rw [ha.2, ha.2, ← max]; exact le_sup ht)
    exact nb (eq.symm ▸ hb)
  obtain ⟨a, ha, na⟩ := not_subset.mp miss
  exact ⟨s, hs, t, ht, a, ha, b, hb, na, nb⟩

/-- The same names can be kept throughout the descent. No finiteness
assumption on the universe of records or names is needed. -/
theorem budget_intermediate (cells : Finset (Finset P)) {k : ℕ}
    (ha : Explains f A) (lo : delayedBudget cells f ≤ k) (hi : k ≤ advanceBudget cells A) :
    ∃ B : P → Finset C, Explains f B ∧ advanceBudget cells B = k := by
  classical
  let files := (cells.biUnion id).powerset
  let score := fun B : P → Finset C ↦ ∑ L ∈ files, #(L.biUnion B)
  induction h : score A using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases hi.eq_or_lt with eq | lt
    · exact ⟨A, ha, eq.symm⟩
    have ne : cells.Nonempty := by
      by_contra hn
      simp [advanceBudget, not_nonempty_iff_eq_empty.mp hn] at lt
    obtain ⟨L, hl, eq⟩ := exists_mem_eq_sup cells ne (fun L ↦ #(L.biUnion A))
    change advanceBudget cells A = _ at eq
    obtain ⟨s, hs, t, ht, a, ha', b, hb, na, nb⟩ := incomparable L ha
      ((le_sup (f := fun L ↦ L.sup f) hl).trans lo) (lt.trans_eq eq)
    let B := shift a b ∘ A
    have smaller : score B < n := by
      rw [← h]
      refine sum_lt_sum (fun M _ ↦ (shift_budget A M a b).1) ?_
      have sub : L ⊆ cells.biUnion id := subset_biUnion_of_mem id hl
      exact ⟨{s,t}, mem_powerset.mpr (insert_subset (sub hs) (singleton_subset_iff.mpr (sub ht))),
        strict A ha' na hb nb⟩
    have hB : Explains f B :=
      ⟨(shift_mono a b).comp ha.1, fun t ↦ (shift_card a b _).trans (ha.2 t)⟩
    apply ih _ smaller hB _ rfl
    apply le_trans _ (le_sup (f := fun M ↦ #(M.biUnion B)) hl)
    have := (shift_budget A L a b).2
    unfold B
    omega

/-- Exact interval, with the upper endpoint expressed by the integer
program. -/
theorem budget_iff [OrderTop P] (f : P → ℕ) (K : Finset P) (k : ℕ) :
    (∃ (C : Type) (_ : DecidableEq C) (A : P → Finset C),
      Explains f A ∧ #(K.biUnion A) = k) ↔
    K.sup f ≤ k ∧ BudgetAtLeast f K k := by
  classical
  rw [budget_at_least_iff]
  constructor
  · rintro ⟨C, inst, A, ha, rfl⟩
    exact ⟨Finset.sup_le fun t ht ↦ by
      rw [← ha.2]; exact card_le_card (subset_biUnion_of_mem A ht), C, inst, A, ha, le_rfl⟩
  · rintro ⟨lo, C, inst, A, ha, hi⟩
    obtain ⟨B, hb, eq⟩ := budget_intermediate {K} ha
      (by simpa [delayedBudget] using lo) (by simpa [advanceBudget] using hi)
    exact ⟨C, inst, B, hb, by simpa [advanceBudget] using eq⟩

end Normative.Recovery
