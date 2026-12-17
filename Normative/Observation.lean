module

public import Mathlib.Data.Set.Image

/-! Which questions can be answered from a representation? A theory on a
fixed model space is just a set. Inclusion, intersection, and direct image
give specialization, conjunction, and hiding. -/

@[expose] public section

namespace Normative
open Function Set

variable {H S I J O : Type*}

/-- All target situations are covered. The same reading is used at every point. -/
def Realizes (p : H → S) (b : H → I) (read : I → O) (o : S → O) : Prop :=
  Surjective p ∧ ∀ h, read (b h) = o (p h)

/-- A free reading only has to be defined on observations that occur.
This also works when there are no points and no possible answers. -/
theorem exists_reading_iff (p : H → S) (b : H → I) (o : S → O) :
    (∃ d, Realizes p (rangeFactorization b) d o) ↔
      Surjective p ∧ FactorsThrough (o ∘ p) b := by
  constructor
  · rintro ⟨d, hp, hd⟩
    refine ⟨hp, fun x y h ↦ ?_⟩
    exact (hd x).symm.trans ((congrArg d (Subtype.ext h)).trans (hd y))
  · rintro ⟨hp, h⟩
    exact ⟨o ∘ p ∘ rangeSplitting b, hp, fun x ↦
      h (Set.apply_rangeSplitting b (rangeFactorization b x))⟩

theorem Realizes.comp {K X : Type*} {p : H → S} {q : S → K}
    {b : H → I} {o : S → O} {t : K → X} {d : I → O} {e : O → X}
    (h : Realizes p b d o) (k : Realizes q o e t) :
    Realizes (q ∘ p) b (e ∘ d) t :=
  ⟨k.1.comp h.1, fun x ↦ (congrArg e (h.2 x)).trans (k.2 (p x))⟩

/-- When does hiding information leave membership in a theory determined
from the observation alone? -/
theorem identifies_iff (T : Set H) (p : H → S) :
    FactorsThrough (fun x ↦ x ∈ T) p ↔ p ⁻¹' (p '' T) = T := by
  constructor
  · intro h
    exact Set.Subset.antisymm
      (by rintro x ⟨y, hy, he⟩; exact (h he).mp hy) (subset_preimage_image p T)
  · intro h x y e
    change (x ∈ T) = (y ∈ T)
    rw [← h, mem_preimage, mem_preimage, e]

/-- The order on classes of answers determined by a view. -/
theorem dependence_le_iff [Nontrivial O] (u : S → I) (v : S → J) :
    {f : S → O | FactorsThrough f u} ⊆ {f | FactorsThrough f v} ↔ FactorsThrough u v := by
  classical
  constructor
  · obtain ⟨a,b,hab⟩ := exists_pair_ne O
    intro sub x y e
    let f : S → O := fun z ↦ if u z = u x then a else b
    have hf : FactorsThrough f u := by intro i j hij; simp [f, hij]
    have eq := (show FactorsThrough f v from sub hf) e
    by_contra ne
    simp [f, Ne.symm ne, hab] at eq
  · intro huv f hf x y e
    exact hf (huv e)

end Normative
