module

public import Normative.Alignment
public import Normative.Explanation

/-!
# Evidence for alignment

For maximal choice, observations require or forbid strict comparisons.
For a fixed scheme, the evidence may also concern power and force.
-/

@[expose] public section

namespace Normative.Ranking

open Relation

variable {X : Type*} {D F : X → X → Prop} {R T : Ranking X}

/-- D requires strict comparisons. F rules them out. -/
def Fits (R : Ranking X) (D F : X → X → Prop) : Prop :=
  (∀ x y, D x y → R.Strict x y) ∧ (∀ x y, F x y → ¬ R.Strict x y)

/-- Seeing x chosen among M rules out precisely these strict comparisons
when we only observe the selected act and know it was offered. -/
theorem observed_choice_iff (R : Ranking X) {M : Set X} {x : X} (hx : x ∈ M) :
    x ∈ R.maximal.choose M ↔ ∀ y ∈ M, ¬ R.Strict y x := by
  simp [maximal, Guidance.pairwise, Strict, hx]

/-- The least preorder containing the required comparisons. -/
def generated (D : X → X → Prop) : Ranking X :=
  ofTransitive (TransGen D)

theorem generated_ge_iff (D : X → X → Prop) (x y : X) :
    (generated D).ge x y ↔ x = y ∨ TransGen D x y :=
  (Relation.reflGen_iff _ x y).trans (or_congr eq_comm Iff.rfl)

theorem Fits.path (h : R.Fits D F) {x y : X} (p : TransGen D x y) : R.Strict x y := by
  induction p with
  | single he => exact h.1 _ _ he
  | tail _ he ih => exact ih.trans (h.1 _ _ he)

theorem generated_strict (ha : ∀ x, ¬ TransGen D x x) (x y : X) :
    (generated D).Strict x y ↔ TransGen D x y :=
  strict_ofTransitive ha x y

/-- Consistency amounts to two tests on nonempty paths. -/
theorem fits_iff (D F : X → X → Prop) :
    (∃ R : Ranking X, R.Fits D F) ↔
      (∀ x, ¬ TransGen D x x) ∧ (∀ x y, F x y → ¬ TransGen D x y) := by
  constructor
  · rintro ⟨R, h⟩
    exact ⟨fun x p => (h.path p).2 (R.refl x), fun x y hf p => h.2 x y hf (h.path p)⟩
  · rintro ⟨ha, hf⟩
    exact ⟨generated D, fun x y hd => (generated_strict ha x y).mpr (.single hd),
      fun x y h p => hf x y h ((generated_strict ha x y).mp p)⟩

/-- Test for an aligned explanation by adjoining the target comparisons. -/
theorem possible_refinement_iff (D F : X → X → Prop) (T : Ranking X) :
    (∃ R : Ranking X, R.Fits D F ∧ R.maximal.Refines T.maximal) ↔
      ∃ R : Ranking X, R.Fits (fun x y => D x y ∨ T.Strict x y) F := by
  constructor
  · rintro ⟨R, h, hr⟩
    exact ⟨R, fun x y e => e.elim (h.1 x y) ((maximal_refines_iff ..).mp hr x y), h.2⟩
  · rintro ⟨R, h⟩
    exact ⟨R, ⟨fun x y e => h.1 x y (.inl e), h.2⟩,
      (maximal_refines_iff ..).mpr fun x y e => h.1 x y (.inr e)⟩

/-- Once the data are consistent, only positive paths can force alignment. -/
theorem forced_refinement_iff (h : ∃ R : Ranking X, R.Fits D F) (T : Ranking X) :
    (∀ R : Ranking X, R.Fits D F → R.maximal.Refines T.maximal) ↔
      ∀ x y, T.Strict x y → TransGen D x y := by
  constructor
  · intro hall
    obtain ⟨ha, hf⟩ := (fits_iff ..).mp h
    have hg : (generated D).Fits D F := by
      simp only [Fits, generated_strict ha]
      exact ⟨fun _ _ hd => .single hd, hf⟩
    exact fun x y ht => (generated_strict ha x y).mp
      ((maximal_refines_iff ..).mp (hall _ hg) x y ht)
  · exact fun hp R hr => (maximal_refines_iff ..).mpr fun x y ht => hr.path (hp x y ht)

/-- A ranking that ties all acts explains every selection. Choices alone cannot
certify refinement of a target with even one strict comparison. -/
theorem choices_only_iff (F : X → X → Prop) (T : Ranking X) :
    (∀ R : Ranking X, R.Fits (fun _ _ => False) F → R.maximal.Refines T.maximal) ↔
      ∀ x y, ¬ T.Strict x y := by
  let tied : Ranking X := ⟨fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩
  have ht : ∀ x y, ¬ tied.Strict x y := fun _ _ h => h.2 trivial
  have hf : tied.Fits (fun _ _ => False) F :=
    ⟨fun _ _ h => h.elim, fun x y _ => ht x y⟩
  exact ⟨fun h x y e => ht x y ((maximal_refines_iff ..).mp (h tied hf) x y e),
    fun h _ _ => (maximal_refines_iff ..).mpr fun x y e => (h x y e).elim⟩

end Normative.Ranking

namespace Normative.Scheme

variable {S A E E' N N' : Type*} {X : A → Type*}
  {c : Scheme S E N X} {d : Scheme S E' N' X}
  {k : System S E N X} {l : System S E' N' X}
  {yes no : S → Set (Test S E N X)} {yes' no' : S → Set (Test S E' N' X)}

/-- A fixed constraint rejects an act on every menu containing it
exactly when it rejects it alone. -/
theorem aligned_iff_barred (hk : k ∈ c.models) (hl : l ∈ d.models) :
    k.GuidanceAligned l ↔
      ∀ s a x, .barred a x ∈ l.observed s → .barred a x ∈ k.observed s := by
  constructor
  · exact fun h s a x hx hx' => hx (h s a {x} hx')
  · intro h s a
    obtain ⟨_, _, hc⟩ := byUpperSet hk s a
    obtain ⟨_, _, hd⟩ := byUpperSet hl s a
    exact (Guidance.refines_iff_singletons hc hd).mpr fun x ↦ not_imp_not.mp (h s a x)

/-- With independent data, every source explanation refines every target
exactly when possible target prohibitions are forced at the source. -/
theorem all_aligned_iff (c : Scheme S E N X) (d : Scheme S E' N' X)
    (yes no : S → Set (Test S E N X)) (yes' no' : S → Set (Test S E' N' X)) :
    (∀ k ∈ c.fits yes no, ∀ l ∈ d.fits yes' no', k.GuidanceAligned l) ↔
      ∀ s a x, (∃ l ∈ d.fits yes' no', .barred a x ∈ l.observed s) →
        ∀ k ∈ c.fits yes no, .barred a x ∈ k.observed s := by
  constructor
  · rintro h s a x ⟨l, hl, hx⟩ k hk
    exact (aligned_iff_barred hk.1 hl.1).mp (h k hk l hl) s a x hx
  · exact fun h k hk l hl => (aligned_iff_barred hk.1 hl.1).mpr
      fun s a x hx => h s a x ⟨l, hl, hx⟩ k hk

/-- A single source explanation can meet every possible target exactly
when each possible target prohibition is separately possible at the source.
The greatest source realizes these prohibitions simultaneously. -/
theorem some_aligned_iff (hc : (c.fits yes no).Nonempty)
    (d : Scheme S E' N' X) (yes' no' : S → Set (Test S E' N' X)) :
    (∃ k ∈ c.fits yes no, ∀ l ∈ d.fits yes' no', k.GuidanceAligned l) ↔
      ∀ s a x, (∃ l ∈ d.fits yes' no', .barred a x ∈ l.observed s) →
        ∃ k ∈ c.fits yes no, .barred a x ∈ k.observed s := by
  constructor
  · rintro ⟨k, hk, h⟩ s a x ⟨l, hl, hx⟩
    exact ⟨k, hk, (aligned_iff_barred hk.1 hl.1).mp (h l hl) s a x hx⟩
  · intro h
    obtain ⟨k, hk, hmax⟩ := simultaneous hc
    refine ⟨k, hk, fun l hl => (aligned_iff_barred hk.1 hl.1).mpr ?_⟩
    intro s a x hx
    obtain ⟨m, hm, hp⟩ := h s a x ⟨l, hl, hx⟩
    exact hmax m hm s hp

end Normative.Scheme
