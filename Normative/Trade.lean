module

public import Normative.Withdrawals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp bounds on signed differences invisible to small tests. -/

@[expose] public section

namespace Normative.Release
open Finset

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Sum the coefficients of sets disjoint from the test set. -/
def avoid (f : Finset A → ℤ) (T : Finset A) :=
  ∑ X, if Disjoint X T then f X else 0

/-- Total absolute weight of a signed family. -/
def mass (f : Finset A → ℤ) := ∑ X, |f X|

/-- Sum the coefficients of sets meeting the test set. -/
def hit (f : Finset A → ℤ) (T : Finset A) := (∑ X, f X) - avoid f T

@[simp] theorem avoid_empty (f : Finset A → ℤ) : avoid f ∅ = ∑ X, f X := by simp [avoid]

@[simp] theorem hit_empty (f : Finset A → ℤ) : hit f ∅ = 0 := by simp [hit]

theorem hit_univ {f : Finset A → ℤ} (hf : f ∅ = 0) : hit f univ = ∑ X, f X := by
  simp [hit, avoid, ← subset_compl_iff_disjoint_right, hf]

theorem avoid_injective : Function.Injective (avoid (A := A)) := by
  intro f g h
  apply cumulative_injective
  funext S
  have aux (u : Finset A → ℤ) : avoid u Sᶜ = cumulative u S := by
    rw [avoid, ← sum_filter]
    congr 1
    ext X
    simp [← subset_compl_iff_disjoint_right]
  rw [← aux, ← aux, h]

/-- A single induction proves both bounds. Fix the common value c of
the proper avoidance tests. Splitting on one item gives a zero baseline
on the part containing it and preserves c on the other part. -/
theorem trade (T : Finset A) (f : Finset A → ℤ) (c : ℤ)
    (h : ∀ S ⊂ T, avoid f S = c) :
    (2 ^ T.card - 1) * |avoid f T - c| + |avoid f T| ≤ mass f := by
  induction T using Finset.induction_on generalizing f c with
  | empty => simpa [mass] using abs_sum_le_sum_abs f univ
  | @insert a T ha ih =>
    let u := fun X : Finset A ↦ if a ∈ X then f X else 0
    let v := fun X : Finset A ↦ if a ∈ X then 0 else f X
    have part : mass u + mass v = mass f := by
      rw [mass, mass, mass, ← sum_add_distrib]
      apply sum_congr rfl
      intro X _
      by_cases hx : a ∈ X <;> simp [u, v, hx]
    have no (S) : avoid v S = avoid f (insert a S) := by
      unfold avoid
      apply sum_congr rfl
      intro X _
      by_cases hx : a ∈ X <;> simp [v, hx, disjoint_insert_right]
    have yes (S) : avoid u S = avoid f S - avoid f (insert a S) := by
      unfold avoid
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro X _
      by_cases hx : a ∈ X <;> simp [u, hx, disjoint_insert_right]
    have sub (S : Finset A) (hs : S ⊂ T) : insert a S ⊂ insert a T := by
      refine ⟨insert_subset_insert a hs.1, ?_⟩
      simp only [subset_iff, mem_insert] at *
      grind [Finset.ssubset_def]
    have hv := ih v c (fun S hs ↦ (no S).trans (h _ (sub S hs)))
    have hu := ih u 0 (by
      intro S hs
      rw [yes, h _ (sub S hs), h S (hs.trans (ssubset_insert ha)), sub_self])
    rw [no] at hv
    rw [yes, h T (ssubset_insert ha), sub_zero, abs_sub_comm] at hu
    rw [← part, card_insert_of_notMem ha, pow_succ]
    linarith

theorem avoid_bound {T : Finset A} {f : Finset A → ℤ} (h : ∀ S ⊂ T, avoid f S = 0) :
    2 ^ T.card * |avoid f T| ≤ mass f := by
  have le := trade T f 0 h
  rw [sub_zero] at le
  linarith

/-- Isolate one avoidance test by giving alternating signs to the
supersets of its complement. -/
def delta (T X : Finset A) : ℤ := if Tᶜ ⊆ X then (-1) ^ (X ∩ T).card else 0

private theorem delta_sum (T S : Finset A) (hs : S ⊆ T) (a : Finset A → ℤ) :
    (∑ X : Finset A, if Disjoint X S then (if Tᶜ ⊆ X then a (X ∩ T) else 0) else 0) =
      ∑ R ∈ (T \ S).powerset, a R := by
  simp_rw [← ite_and]
  rw [← sum_filter]
  apply sum_bij' (fun X _ ↦ X ∩ T) (fun R _ ↦ Tᶜ ∪ R)
  all_goals
    simp only [mem_filter, mem_univ, true_and, mem_powerset, disjoint_left,
      Finset.subset_iff, mem_sdiff, mem_inter, mem_compl, mem_union] at *
    intros
    try ext; simp only [mem_inter, mem_union, mem_compl]
    grind

theorem avoid_delta (T S : Finset A) : avoid (delta T) S = if S = T then 1 else 0 := by
  by_cases hs : S ⊆ T
  · unfold avoid delta
    rw [delta_sum T S hs (fun R ↦ (-1) ^ R.card), sum_powerset_neg_one_pow_card]
    simp [sdiff_eq_empty_iff_subset, show T ⊆ S ↔ S = T from
      ⟨Subset.antisymm hs, fun e ↦ e.symm.subset⟩]
  · rw [ite_eq_right (show S ≠ T from fun e ↦ hs (e ▸ Subset.rfl))]
    apply sum_eq_zero
    intro X _
    simp only [delta, disjoint_left, Finset.subset_iff, mem_compl] at *
    grind

theorem mass_delta (T : Finset A) : mass (delta T) = 2 ^ T.card := by
  have h := delta_sum T ∅ (empty_subset _) (fun _ ↦ 1)
  simpa [mass, delta, apply_ite abs, abs_pow] using h

/-- A different trade detects exactly the records containing T. -/
def cover (T X : Finset A) : ℤ :=
  if X ⊆ T then (-1) ^ X.card else 0

theorem hit_cover {T : Finset A} (ht : T.Nonempty) (B : Finset A) :
    hit (cover T) B = if T ⊆ B then -1 else 0 := by
  have av (S : Finset A) : avoid (cover T) S = if T ⊆ S then 1 else 0 := by
    unfold avoid cover
    simp_rw [← ite_and]
    rw [← sum_filter]
    have eq : (univ.filter fun X : Finset A ↦ Disjoint X S ∧ X ⊆ T) = (T \ S).powerset := by
      ext X
      simp only [mem_filter, mem_univ, true_and, mem_powerset, disjoint_left,
        Finset.subset_iff, mem_sdiff]
      grind
    simp only [eq, sum_powerset_neg_one_pow_card, sdiff_eq_empty_iff_subset]
  rw [hit, ← avoid_empty, av, av]
  by_cases h : T ⊆ B <;> simp [h, ht.ne_empty]

theorem mass_cover (T : Finset A) : mass (cover T) = 2 ^ T.card := by
  have eq : (univ.filter fun X : Finset A ↦ X ⊆ T) = T.powerset := by ext; simp
  simp only [mass, cover, apply_ite abs, abs_zero, abs_pow, abs_neg, abs_one, one_pow]
  rw [← sum_filter, eq]
  simp

end Normative.Release
