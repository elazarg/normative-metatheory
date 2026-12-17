module

public import Normative.Reconstruction
public import Mathlib.Data.Set.Card

/-! Finite iteration bounds for the two fixed points of the hidden
recognition test. The bounds allow early termination at equality. -/

@[expose] public section

namespace Normative.AttemptTable
open Set Function

private theorem stabilizes {α : Type} [Finite α] (s : ℕ → Set α)
    (up : ∀ n, s n ⊆ s (n+1)) (step : ∀ n, s n = s (n+1) → s (n+1) = s (n+2)) :
    s (Nat.card α) = s (Nat.card α + 1) := by
  have growth (n) (ne : s n ≠ s (n+1)) : n < (s (n+1)).ncard := by
    induction n with
    | zero =>
      exact (Nat.zero_le _).trans_lt (ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨up _, ne⟩))
    | succ n ih =>
      have h := ih (mt (step n) ne)
      exact lt_of_le_of_lt h (ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨up _, ne⟩))
  exact by_contra fun ne ↦ (growth _ ne).not_ge (ncard_le_card _)

variable {P Q D E : Type} (t : AttemptTable E P Q D)

/-- Generate transformations by one round of concatenation and
mandatory changes at the permanent basis. -/
def grow (H : Set (Q → Q)) : Set (Q → Q) :=
  {a | a ∈ H ∨ (∃ h ∈ H, ∃ k ∈ H, a = h ∘ k) ∨
    ∃ h ∈ H, ∃ e, t.step e (h (t.root ∅)) ≠ h (t.root ∅) ∧ a = t.step e ∘ h}

noncomputable def generated : Set (Q → Q) := t.grow^[Nat.card (Q → Q)] {id}

/-- One simultaneous deletion round. Output contributions and masks
range over the original finite alphabets. -/
def prune (H : Set (Q → Q)) (W : Set (Row P Q)) : Set (Row P Q) :=
  {r | r ∈ W ∧ (∀ L, ∀ q ∈ r L, L.Nonempty) ∧
    (∃ a : P → Set D, ∀ L, ∀ q ∈ r L, ∀ y, y ∈ t.out q ↔ ∃ p ∈ L, y ∈ a p) ∧
    (∀ h ∈ H, move h r ∈ W) ∧
    ∀ e, ∃ J, t.advance r e J ∈ W ∧ ∀ L, ∀ q ∈ r L, ¬(L ∩ J).Nonempty → t.step e q = q}

noncomputable def survivors : Set (Row P Q) :=
  (t.prune t.generated)^[Nat.card (Row P Q)] univ

private theorem stable_grow [Finite Q] : t.generated = t.grow t.generated := by
  let s := fun n ↦ t.grow^[n] {id}
  have next (n) : s (n+1) = t.grow (s n) := iterate_succ_apply' ..
  have eq := stabilizes s (fun n ↦ by rw [next]; exact fun _ h ↦ Or.inl h)
    (fun n h ↦ by rw [next (n+1), ← h, ← next]; exact h)
  exact eq.trans (next _)

private theorem stable_prune [Finite P] [Finite Q] :
    t.survivors = t.prune t.generated t.survivors := by
  let s := fun n ↦ (t.prune t.generated)^[n] univ
  have next (n) : s (n+1) = t.prune t.generated (s n) := iterate_succ_apply' ..
  have eq := stabilizes (fun n ↦ (s n)ᶜ) (fun n ↦ by
    apply compl_subset_compl.mpr
    rw [next]
    exact fun _ h ↦ h.1) (fun n h ↦ by
      have he : s n = s (n+1) := compl_injective h
      rw [next (n+1), ← he, ← next]; exact h)
  exact (compl_injective eq).trans (next _)

theorem generated_subset {H W} (v : t.Viable H W) : t.generated ⊆ H := by
  suffices ∀ n : ℕ, t.grow^[n] {id} ⊆ H from this _
  intro n
  induction n with
  | zero => exact singleton_subset_iff.mpr v.one
  | succ n ih =>
    rw [iterate_succ_apply']
    rintro _ (ha | ⟨h, hh, k, hk, rfl⟩ | ⟨h, hh, e, ne, rfl⟩)
    · exact ih ha
    · exact v.mul _ (ih hh) _ (ih hk)
    · exact v.change _ (ih hh) e ne

theorem subset_survivors {H W} (v : t.Viable H W) : W ⊆ t.survivors := by
  suffices ∀ n : ℕ, W ⊆ (t.prune t.generated)^[n] univ from this _
  intro n
  induction n with
  | zero => exact subset_univ _
  | succ n ih =>
    rw [iterate_succ_apply']
    intro r hr
    refine ⟨ih hr, v.live r hr, v.give r hr,
      fun h hh ↦ ih (v.suffix r hr h (t.generated_subset v hh)), ?_⟩
    intro e
    obtain ⟨J, hj, good⟩ := v.legal r hr e
    exact ⟨J, ih hj, good⟩

/-- The deletion procedure is equivalent to existence of a finite
charter. It needs only the original table and the two iteration bounds. -/
theorem deletion_iff [Finite P] [Finite Q] [Finite D] (red : t.Reduced) :
    t.Realizable ↔ (∀ L, t.out (t.root L) = ∅) ∧
      (∀ h ∈ t.generated, ∀ q, t.out (h (t.root ∅)) ⊆ t.out (h q)) ∧
      t.start ∈ t.survivors := by
  rw [realizable_iff t red]
  constructor
  · rintro ⟨H, W, v⟩
    exact ⟨v.initial, fun h hh ↦ v.bound _ (t.generated_subset v hh),
      t.subset_survivors v v.first⟩
  · rintro ⟨init, bound, first⟩
    have closed := t.stable_grow.ge
    have stay := t.stable_prune.le
    refine ⟨t.generated, t.survivors, init, ?_, ?_, ?_, bound, first, ?_, ?_, ?_, ?_⟩
    · suffices ∀ n : ℕ, id ∈ t.grow^[n] {id} from this _
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply']; exact Or.inl ih
    · exact fun h hh k hk ↦ closed (Or.inr (Or.inl ⟨h, hh, k, hk, rfl⟩))
    · exact fun h hh e ne ↦ closed (Or.inr (Or.inr ⟨h, hh, e, ne, rfl⟩))
    · exact fun _ hr ↦ (stay hr).2.1
    · exact fun _ hr ↦ (stay hr).2.2.1
    · exact fun _ hr ↦ (stay hr).2.2.2.1
    · exact fun _ hr ↦ (stay hr).2.2.2.2

end Normative.AttemptTable
