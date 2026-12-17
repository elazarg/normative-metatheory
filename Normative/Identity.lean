module

public import Normative.Recovery
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Lattice.Bounded

/-! Chapter 3. A single renaming must work across the whole family of records.
At the greatest record it numbers all active identities bijectively. -/

@[expose] public section

namespace Normative.Recovery

open Finset

variable {P C : Type*} {A : P → Finset C}

/-- One assignment of names makes every active set an initial segment. -/
def Numbered (A : P → Finset C) : Prop :=
  ∃ r : C → ℕ, ∀ x, (A x).image r = range (A x).card

/-- Peel off a claim whose set of occurrences is minimal. In a nested family
it can only occur together with every other remaining claim. -/
private theorem number_subsets (nested : ∀ x y, (A x).card ≤ (A y).card → A x ⊆ A y)
    (s : Finset C) : ∃ r : C → ℕ, s.image r = range s.card ∧
      ∀ x, A x ⊆ s → (A x).image r = range (A x).card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => 0, by simp, ?_⟩
      intro x hx
      simp [Finset.subset_empty.mp hx]
    let occ := fun i : C => {x : P | i ∈ A x}
    obtain ⟨i, hi, hmin⟩ := s.exists_minimalFor occ hne
    have last (x) (hix : i ∈ A x) : s ⊆ A x := by
      intro j hj
      by_contra hn
      have sub : occ j ⊆ occ i := by
        intro y hy
        rcases le_total (A y).card (A x).card with hyx | hxy
        · exact (hn (nested y x hyx hy)).elim
        · exact nested x y hxy hix
      exact hn (hmin hj sub hix)
    obtain ⟨r, hs, hA⟩ := ih (s.erase i) (erase_ssubset hi)
    let l := fun j => if j = i then (s.erase i).card else r j
    have agree (t : Finset C) (ht : t ⊆ s.erase i) : t.image l = t.image r := by
      apply image_congr
      intro j hj
      exact ite_eq_right (mem_erase.mp (ht hj)).1
    have full : s.image l = range s.card := by
      calc
        _ = (insert i (s.erase i)).image l := by rw [insert_erase hi]
        _ = insert (s.erase i).card (range (s.erase i).card) := by
          rw [image_insert, agree _ Finset.Subset.rfl, hs]
          simp [l]
        _ = _ := by rw [← range_add_one, card_erase_add_one hi]
    refine ⟨l, full, ?_⟩
    intro x hx
    by_cases has : i ∈ A x
    · rw [Finset.Subset.antisymm hx (last x has)]
      exact full
    · have sub := subset_erase.mpr ⟨hx, has⟩
      exact (agree _ sub).trans (hA x sub)

variable [Preorder P] [OrderTop P] {f : P → ℕ}

theorem numbered_iff (hA : Explains f A) :
    Numbered A ↔ ∀ x y, f x ≤ f y → A x ⊆ A y := by
  constructor
  · rintro ⟨r, hr⟩ x y h
    have inj : Set.InjOn r ↑(A ⊤) := card_image_iff.mp (by rw [hr, card_range])
    apply (image_subset_image_iff_of_injOn inj (hA.1 le_top) (hA.1 le_top)).mp
    rw [hr, hr, hA.2, hA.2]
    exact range_mono h
  · intro h
    have nested (x y) : (A x).card ≤ (A y).card → A x ⊆ A y := by
      rw [hA.2, hA.2]
      exact h x y
    obtain ⟨r, _, hr⟩ := number_subsets nested (A ⊤)
    exact ⟨r, fun x => hr x (hA.1 le_top)⟩

/-- The counts identify the whole explanation up to renaming precisely
when every comparison of counts forces inclusion of the active sets. -/
theorem unique_iff [OrderBot P] (hf : Monotone f) :
    (∀ (D : Type) (B : P → Finset D), Explains f B → Numbered B) ↔
      ∀ x y, f x ≤ f y → distance f x y = 0 := by
  constructor
  · intro all x y h
    exact (forced_subset_iff hf x y).mp fun D B hB => (numbered_iff hB).mp (all D B hB) x y h
  · intro h D B hB
    exact (numbered_iff hB).mpr fun x y hxy => (forced_subset_iff hf x y).mpr (h x y hxy) D B hB

end Normative.Recovery
