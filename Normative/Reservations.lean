module

public import Normative.ClaimChoice
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reservations from counts alone

Partition the claims into groups indexed by the records in a report and
a residual group. The same construction answers two different questions.
How large can the budget be? Can this file be a minimal obstruction?
-/

@[expose] public section

namespace Normative.Recovery
open Finset

variable {P C : Type} [Preorder P] {f : P → ℕ} {K : Finset P}
  {A : P → Finset C} {g : P → P → ℕ}

/-- The unseen remainder must itself be a possible count table. -/
def Splits (f : P → ℕ) (K : Finset P) (g : P → P → ℕ) : Prop :=
  (∀ i ∈ K, Monotone (g i)) ∧
  ∃ r : P → ℕ, Monotone r ∧ ∀ t, (∑ i ∈ K, g i t) + r t = f t

theorem split_groups [DecidableEq C] (ha : Explains f A) (F : P → Finset C)
    (hd : (K : Set P).PairwiseDisjoint F) :
    Splits f K (fun i t ↦ #(A t ∩ F i)) := by
  refine ⟨fun i _ _ _ h ↦ card_le_card (inter_subset_inter (ha.1 h) Subset.rfl),
    fun t ↦ #(A t \ K.biUnion F),
    fun _ _ h ↦ card_le_card (sdiff_subset_sdiff (ha.1 h) Subset.rfl), ?_⟩
  intro t
  have dis : (K : Set P).PairwiseDisjoint (fun i ↦ A t ∩ F i) := by
    intro i hi j hj ne
    exact (hd hi hj ne).mono inter_subset_right inter_subset_right
  rw [← card_biUnion dis, ← inter_biUnion, card_inter_add_card_sdiff, ha.2]

abbrev Label (P : Type) := (Σ _ : P, ℕ) ⊕ ℕ

/-- Separate initial segments give names without imposing any
coincidences between different groups. -/
theorem Splits.realize (h : Splits f K g) :
    ∃ A : P → Finset (Label P), Explains f A ∧ ∀ i ∈ K, ∀ t j,
      Sum.inl ⟨i, j⟩ ∈ A t ↔ j < g i t := by
  classical
  obtain ⟨mono, r, mr, eq⟩ := h
  let labels (i t : P) := if i ∈ K then range (g i t) else ∅
  let A := fun t ↦ (K.sigma fun i ↦ labels i t).disjSum (range (r t))
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro t u le
    apply disjSum_mono _ (range_mono (mr le))
    apply sigma_mono Subset.rfl
    intro i
    by_cases hi : i ∈ K
    · simpa [labels, hi] using range_mono (mono i hi le)
    · simp [labels, hi]
  · intro t
    unfold A
    rw [card_disjSum, card_sigma, card_range, ← eq t]
    exact congrArg (· + r t) (sum_congr rfl fun i hi ↦ by simp [labels, hi])
  · intro i hi t j
    simp [A, labels, hi]

variable [OrderTop P]

/-- Feasibility of the upper endpoint program, stated at an arbitrary
target so no maximizer or bounded search needs to be assumed. -/
def BudgetAtLeast (f : P → ℕ) (K : Finset P) (b : ℕ) : Prop :=
  ∃ g, Splits f K g ∧ (∀ i ∈ K, g i i = g i ⊤) ∧ b ≤ ∑ i ∈ K, g i ⊤

theorem budget_at_least_iff (f : P → ℕ) (K : Finset P) (b : ℕ) :
    BudgetAtLeast f K b ↔
    ∃ (C : Type) (_ : DecidableEq C) (A : P → Finset C), Explains f A ∧ b ≤ #(K.biUnion A) := by
  classical
  constructor
  · rintro ⟨g, h, full, le⟩
    obtain ⟨A, ha, mem⟩ := h.realize
    refine ⟨Label P, inferInstance, A, ha, le.trans ?_⟩
    let S : Finset (Σ _ : P, ℕ) := K.sigma fun i ↦ range (g i ⊤)
    have eq : #(S.disjSum (∅ : Finset ℕ)) = ∑ i ∈ K, g i ⊤ := by
      simp [S, card_sigma]
    rw [← eq]
    apply card_le_card
    intro a h
    obtain (⟨⟨i, j⟩, hij, rfl⟩ | ⟨_, hn, _⟩) := mem_disjSum.mp h
    · obtain ⟨hi, hj⟩ := mem_sigma.mp hij
      exact mem_biUnion.mpr ⟨i, hi, (mem i hi i j).mpr (by rw [full i hi]; exact mem_range.mp hj)⟩
    · simp at hn
  · rintro ⟨C, _, A, ha, le⟩
    have witness (c : C) : ∃ i, c ∈ K.biUnion A → i ∈ K ∧ c ∈ A i := by
      by_cases hc : c ∈ K.biUnion A
      · obtain ⟨i, hi, h⟩ := mem_biUnion.mp hc
        exact ⟨i, fun _ ↦ ⟨hi, h⟩⟩
      · exact ⟨⊤, fun h ↦ (hc h).elim⟩
    choose owner assigned using witness
    let F := fun i ↦ (K.biUnion A).filter fun c ↦ owner c = i
    have dis : (K : Set P).PairwiseDisjoint F := by
      intro i _ j _ ne
      exact disjoint_left.mpr fun _ hi hj ↦ ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have present (i) : F i ⊆ A i := by
      intro c hc
      obtain ⟨h, eq⟩ := mem_filter.mp hc
      exact eq ▸ (assigned c h).2
    have top (i) : A ⊤ ∩ F i = F i := inter_eq_right.mpr ((present i).trans (ha.1 le_top))
    refine ⟨_, split_groups ha F dis, fun i _ ↦ by rw [top, inter_eq_right.mpr (present i)], ?_⟩
    simp_rw [top]
    rw [← card_biUnion dis]
    apply le.trans
    apply card_le_card
    exact fun c hc ↦ mem_biUnion.mpr ⟨owner c, (assigned c hc).1, mem_filter.mpr ⟨hc, rfl⟩⟩

omit [OrderTop P] in
/-- A binary group for each designated record, present there alone within K. -/
def MarkersFor (f : P → ℕ) (K S : Finset P) : Prop :=
  ∃ g, Splits f S g ∧ ∀ i ∈ S,
    (∀ t, g i t ≤ 1) ∧ g i i = 1 ∧ ∀ t ∈ K, t ≠ i → g i t = 0

omit [OrderTop P] in
theorem markers_for_iff {S : Finset P} (sub : S ⊆ K) :
    MarkersFor f K S ↔ ∃ (C : Type) (A : P → Finset C),
      Explains f A ∧ ∀ i ∈ S, ∃ c ∈ A i, ∀ t ∈ K, t ≠ i → c ∉ A t := by
  classical
  constructor
  · rintro ⟨g, h, separate⟩
    obtain ⟨A, ha, mem⟩ := h.realize
    refine ⟨_, A, ha, ?_⟩
    intro i hi
    obtain ⟨_, one, zero⟩ := separate i hi
    refine ⟨.inl ⟨i, 0⟩, (mem i hi i 0).mpr (by rw [one]; decide), ?_⟩
    intro t ht ne
    rw [mem i hi, zero t ht ne]
    exact lt_irrefl _
  · rintro ⟨C, A, ha, priv⟩
    choose c hc hd using priv
    let F := fun i ↦ if hi : i ∈ S then ({c i hi} : Finset C) else ∅
    have dis : (S : Set P).PairwiseDisjoint F := by
      intro i hi j hj ne
      have diff : c i hi ≠ c j hj := fun eq ↦ hd i hi j (sub hj) ne.symm (eq.symm ▸ hc j hj)
      change Disjoint (F i) (F j)
      simp [F, show i ∈ S from hi, show j ∈ S from hj, diff]
    refine ⟨_, split_groups ha F dis, ?_⟩
    intro i hi
    rw [show F i = {c i hi} by simp [F, hi]]
    refine ⟨fun t ↦ (card_le_card inter_subset_right).trans (card_singleton _).le, ?_, ?_⟩
    · simp [hc i hi]
    · intro t ht ne
      simp [hd i hi t ht ne]

abbrev Markers (f : P → ℕ) (K : Finset P) := MarkersFor f K K

theorem markers_iff (f : P → ℕ) (K : Finset P) :
    Markers f K ↔ ∃ (C : Type) (A : P → Finset C),
      Explains f A ∧ Channel.Essential (plans A) K := by
  rw [Markers, markers_for_iff (Subset.rfl : K ⊆ K)]
  exact ⟨fun ⟨C, A, ha, h⟩ ↦ ⟨C, A, ha, (essential_iff ha.1 _).mpr h⟩,
    fun ⟨C, A, ha, h⟩ ↦ ⟨C, A, ha, (essential_iff ha.1 _).mp h⟩⟩

/-- Test uniform replacement without guessing any names. -/
theorem replacement_iff {I J : Type} (f : P → ℕ) (B : Channel P I) (D : Channel P J) :
    (∀ (C : Type) (A : P → Finset C), Explains f A →
      ∀ F : Set P, F.Finite → ∀ M, D.Solves (plans A) F M → B.Solves (plans A) F M) ↔
    ∀ K : Finset P, K.Nonempty → Markers f K → B.Together K → D.Together K := by
  simp_rw [Channel.substitutes_iff]
  constructor
  · intro h K ne mk
    obtain ⟨C, A, ha, he⟩ := (markers_iff f K).mp mk
    exact h C A ha K K.finite_toSet ne he
  · intro test C A ha S hs ne he
    have mk : Markers f hs.toFinset :=
      (markers_iff ..).mpr ⟨C, A, ha, by rwa [hs.coe_toFinset]⟩
    simpa using test hs.toFinset (by simpa) mk

end Normative.Recovery
