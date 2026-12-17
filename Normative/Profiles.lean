module

public import Normative.BudgetInterval
import Mathlib.Data.Fintype.BigOperators

/-! Profile counts are identified separately by release inversion.
Labeling a claim by its profile then makes the names disjoint. -/

@[expose] public section

namespace Normative.Recovery.Profiles
open Finset

variable {L P I J : Type} [Fintype L] {C : L → Type}

def bundle (A : ∀ l, P → Finset (C l)) (s : P) : Finset (Σ l, C l) :=
  univ.sigma fun l ↦ A l s

theorem bundle_subset (A : ∀ l, P → Finset (C l)) (s t : P) :
    bundle A s ⊆ bundle A t ↔ ∀ l, A l s ⊆ A l t := by
  constructor
  · intro h l c hc
    have mem : (⟨l, c⟩ : Σ l, C l) ∈ bundle A s := mem_sigma.mpr ⟨mem_univ _, hc⟩
    exact (mem_sigma.mp (h mem)).2
  · exact sigma_mono Subset.rfl

theorem budget_sum [DecidableEq L] [∀ l, DecidableEq (C l)]
    (A : ∀ l, P → Finset (C l)) (K : Finset P) :
    #(K.biUnion (bundle A)) = ∑ l, #(K.biUnion (A l)) := by
  rw [← card_sigma]
  congr 1
  ext x
  simp [bundle]

variable [Preorder P] {f : L → P → ℕ}

def Chains (B : Channel P I) (r : P → P → Prop) : Prop :=
  ∀ i, ∀ s ∈ B.cell i, ∀ t ∈ B.cell i, r s t ∨ r t s

omit [Preorder P] in
theorem priorities (A : ∀ l, P → Finset (C l)) (B : Channel P I) :
    (∃ R, B.AlignedObjective (plans (bundle A)) R) ↔
      Chains B (fun s t ↦ ∀ l, A l s ⊆ A l t) := by
  simp only [objective_iff, bundle_subset, Chains]

/-- Nested counts suffice simultaneously for every report. -/
theorem some_iff (hf : ∀ l, Monotone (f l)) (B : Channel P I) :
    (∃ (C : L → Type) (A : ∀ l, P → Finset (C l)), (∀ l, Explains (f l) (A l)) ∧
      ∃ R, B.AlignedObjective (plans (bundle A)) R) ↔
    Chains B (fun s t ↦ ∀ l, f l s ≤ f l t) := by
  constructor
  · rintro ⟨C, A, ha, ok⟩ i s hs t ht
    have le (x y : P) (h : ∀ l, A l x ⊆ A l y) (l) : f l x ≤ f l y := by
      rw [← (ha l).2, ← (ha l).2]
      exact card_le_card (h l)
    exact ((priorities A B).mp ok i s hs t ht).imp (le s t) (le t s)
  · intro h
    refine ⟨fun _ ↦ ℕ, fun l s ↦ range (f l s),
      fun l ↦ ⟨range_mono.comp (hf l), fun _ ↦ card_range _⟩, (priorities ..).mpr ?_⟩
    intro i s hs t ht
    exact (h i s hs t ht).imp (fun le l ↦ range_mono (le l)) (fun le l ↦ range_mono (le l))

/-- For the universal test, each direction is forced by zero distance
in *every* profile. If one orientation is possible by counts, a
counterexample in just one profile defeats it. -/
theorem every_iff [OrderBot P] (hf : ∀ l, Monotone (f l)) (B : Channel P I) :
    (∀ (C : L → Type) (A : ∀ l, P → Finset (C l)), (∀ l, Explains (f l) (A l)) →
      ∃ R, B.AlignedObjective (plans (bundle A)) R) ↔
    Chains B (fun s t ↦ ∀ l, distance (f l) s t = 0) := by
  simp_rw [priorities]
  constructor
  · intro all i s hs t ht
    have init (l) : Explains (f l) (fun x ↦ range (f l x)) :=
      ⟨range_mono.comp (hf l), fun _ ↦ card_range _⟩
    have force (x y : P) (hx : x ∈ B.cell i) (hy : y ∈ B.cell i)
        (le : ∀ l, range (f l x) ⊆ range (f l y)) : ∀ l, distance (f l) x y = 0 := by
      have best (l) := (sharp_bounds (hf l) x y _).mpr
        ⟨((init l).bounds x y).1.trans ((init l).bounds x y).2, le_rfl⟩
      choose A ha eq using best
      intro l
      rw [← eq l, card_eq_zero, sdiff_eq_empty_iff_subset]
      rcases all (fun _ ↦ ℕ ⊕ ℕ) A ha i x hx y hy with sub | sub
      · exact sub l
      · exact (eq_of_subset_of_card_le (sub l) (by
          rw [(ha l).2, (ha l).2]; simpa using card_le_card (le l))).symm.subset
    exact (all (fun _ ↦ ℕ) _ init i s hs t ht).imp (force s t hs ht) (force t s ht hs)
  · intro h C A ha i s hs t ht
    have sub (x y) (le : ∀ l, distance (f l) x y = 0) (l) : A l x ⊆ A l y :=
      (forced_subset_iff (hf l) x y).mpr (le l) _ _ (ha l)
    exact (h i s hs t ht).imp (sub s t) (sub t s)

variable [OrderTop P] [DecidableEq L]

/-- Each private claim needs just one profile. A marker must be absent
at all other records in K, including those assigned to other profiles. -/
def Assigned (f : L → P → ℕ) (K : Finset P) : Prop :=
  ∃ tag : P → L, ∀ l, MarkersFor (f l) K (K.filter fun s ↦ tag s = l)

theorem assigned_iff [Nonempty L] (K : Finset P) :
    Assigned f K ↔ ∃ (C : L → Type) (A : ∀ l, P → Finset (C l)),
      (∀ l, Explains (f l) (A l)) ∧ Channel.Essential (plans (bundle A)) K := by
  classical
  have mono {C : L → Type} {A : ∀ l, P → Finset (C l)}
      (ha : ∀ l, Explains (f l) (A l)) : Monotone (bundle A) :=
    fun s t le ↦ (bundle_subset A s t).mpr fun l ↦ (ha l).1 le
  constructor
  · rintro ⟨tag, test⟩
    choose C A ha privateClaim using fun l ↦
      (markers_for_iff (filter_subset _ K)).mp (test l)
    refine ⟨C, A, ha, (essential_iff (mono ha) _).mpr ?_⟩
    intro s hs
    obtain ⟨c, mem, no⟩ := privateClaim (tag s) s (mem_filter.mpr ⟨hs, rfl⟩)
    exact ⟨⟨tag s, c⟩, mem_sigma.mpr ⟨mem_univ _, mem⟩,
      fun t ht ne h ↦ no t ht ne (mem_sigma.mp h).2⟩
  · rintro ⟨C, A, ha, he⟩
    have ex (s : P) : ∃ l, s ∈ K → ∃ c ∈ A l s, ∀ t ∈ K, t ≠ s → c ∉ A l t := by
      by_cases hs : s ∈ K
      · obtain ⟨⟨l, c⟩, mem, no⟩ := (essential_iff (mono ha) _).mp he s hs
        exact ⟨l, fun _ ↦ ⟨c, (mem_sigma.mp mem).2,
          fun t ht ne h ↦ no t ht ne (mem_sigma.mpr ⟨mem_univ _, h⟩)⟩⟩
      · exact ⟨Classical.arbitrary L, fun h ↦ (hs h).elim⟩
    choose tag wit using ex
    refine ⟨tag, fun l ↦ (markers_for_iff (filter_subset _ K)).mpr ⟨C l, A l, ha l, ?_⟩⟩
    intro s hs
    obtain ⟨hk, eq⟩ := mem_filter.mp hs
    subst l
    exact wit s hk

theorem replacement_iff [Nonempty L] (B : Channel P I) (D : Channel P J) :
    (∀ (C : L → Type) (A : ∀ l, P → Finset (C l)), (∀ l, Explains (f l) (A l)) →
      ∀ F : Set P, F.Finite → ∀ M, D.Solves (plans (bundle A)) F M →
        B.Solves (plans (bundle A)) F M) ↔
    ∀ K : Finset P, K.Nonempty → Assigned f K → B.Together K → D.Together K := by
  simp_rw [Channel.substitutes_iff]
  constructor
  · intro h K ne mk
    obtain ⟨C, A, ha, he⟩ := (assigned_iff K).mp mk
    exact h C A ha K K.finite_toSet ne he
  · intro test C A ha S hs ne he
    have mk : Assigned f hs.toFinset :=
      (assigned_iff ..).mpr ⟨C, A, ha, by rwa [hs.coe_toFinset]⟩
    simpa using test hs.toFinset (by simpa) mk

private theorem distribute {a b : L → ℕ} (le : ∀ l, a l ≤ b l)
    {k : ℕ} (lo : ∑ l, a l ≤ k) (hi : k ≤ ∑ l, b l) :
    ∃ m : L → ℕ, (∀ l, a l ≤ m l ∧ m l ≤ b l) ∧ ∑ l, m l = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lo.eq_or_lt with eq | lt
    · exact ⟨a, fun l ↦ ⟨le_rfl, le l⟩, eq⟩
    obtain ⟨m, hm, sum⟩ := ih (k - 1) (by omega) (by omega) (by omega)
    have room : ∃ i, m i < b i := by
      by_contra! full
      have := sum_le_sum (s := univ) (fun i _ ↦ full i)
      omega
    obtain ⟨i, room⟩ := room
    refine ⟨fun l ↦ m l + if l = i then 1 else 0, ?_, ?_⟩
    · intro l
      have := hm l
      by_cases e : l = i
      · subst l
        simp
        omega
      · simpa [e]
    · simp [sum_add_distrib, sum]
      omega

/-- The exact interval for several profiles. The lower endpoint adds
the separate maxima. At the upper endpoint one may optimize each
profile independently. -/
theorem budget_iff (K : Finset P) (k : ℕ) :
    (∃ (C : L → Type) (_ : ∀ l, DecidableEq (C l)) (A : ∀ l, P → Finset (C l)),
      (∀ l, Explains (f l) (A l)) ∧ #(K.biUnion (bundle A)) = k) ↔
    (∑ l, K.sup (f l)) ≤ k ∧
      ∃ u : L → ℕ, (∀ l, BudgetAtLeast (f l) K (u l)) ∧ k ≤ ∑ l, u l := by
  constructor
  · rintro ⟨C, dec, A, ha, rfl⟩
    rw [budget_sum]
    have each (l) := (Recovery.budget_iff (f l) K #(K.biUnion (A l))).mp
      ⟨C l, dec l, A l, ha l, rfl⟩
    exact ⟨sum_le_sum fun l _ ↦ (each l).1, _, fun l ↦ (each l).2, le_rfl⟩
  · rintro ⟨lo, u, test, hi⟩
    choose C dec A ha upper using fun l ↦ (budget_at_least_iff ..).mp (test l)
    let b := fun l ↦ #(K.biUnion (A l))
    have each (l) := (Recovery.budget_iff (f l) K (b l)).mp
      ⟨C l, dec l, A l, ha l, rfl⟩
    obtain ⟨m, hm, sum⟩ := distribute (fun l ↦ (each l).1) lo
      (hi.trans (sum_le_sum fun l _ ↦ upper l))
    have exactCost (l) := (Recovery.budget_iff (f l) K (m l)).mpr
      ⟨(hm l).1, (budget_at_least_iff ..).mpr ⟨C l, dec l, A l, ha l, (hm l).2⟩⟩
    choose D inst B hb cost using exactCost
    exact ⟨D, inst, B, hb, by rw [budget_sum, ← sum]; exact sum_congr rfl fun l _ ↦ cost l⟩

end Normative.Recovery.Profiles
