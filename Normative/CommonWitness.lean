module

public import Normative.Hyperproperty

/-!
# Auditing a requirement with a shared witness

A witness can be a deadline, a response policy, or a system of priorities.
Each witness works on some set of histories. The audit sees the union of
the records supplied by the histories in a family.
-/

@[expose] public section

namespace Normative.Hyperproperty

open Records Set

variable {H I W : Type*}

/-- The same witness has to work throughout the family. -/
def common (passes : W → Set H) : Set (Set H) := {T | ∃ w, T ⊆ passes w}

universe u

/-- The precise hypothesis that lets the auditor choose a single witness
for an entire class of candidate families, for every task. Even an empty
candidate class is handled, since the witness type may be empty. -/
theorem uniformization_iff {H : Type u} (D : Set (Set H)) :
    (∀ (W : Type u) (passes : W → Set H), (∀ T ∈ D, T ∈ common passes) →
      ∃ w, ∀ T ∈ D, T ⊆ passes w) ↔ ∃ U, IsGreatest D U := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h D Subtype.val (fun T ht => ⟨⟨T, ht⟩, Subset.rfl⟩)
    exact ⟨w.val, w.property, fun T ht => hw T ht⟩
  · rintro ⟨U, hU, top⟩ W passes ok
    obtain ⟨w, hw⟩ := ok U hU
    exact ⟨w, fun _ ht => (top ht).trans hw⟩

variable (E : H → Set I) (passes : W → Set H) (T : Set H)

/-- Every family with the given records admits a witness iff one witness
works throughout the largest family with those records. -/
theorem common_forced_iff :
    (∀ U, seen E U = seen E T → U ∈ common passes) ↔ hull E T ∈ common passes := by
  constructor
  · exact fun h => h _ (seen_hull E T)
  · rintro ⟨w, hw⟩ U he
    exact ⟨w, (robust_iff ..).mpr hw U he⟩

theorem common_uniform_iff :
    (∀ U, seen E U = seen E T → U ∈ common passes) ↔
      ∃ w, ∀ U, seen E U = seen E T → U ⊆ passes w := by
  rw [common_forced_iff]
  simp only [common, mem_ofPred_eq, robust_iff]

/-- For compatibility the sources of the different records may differ,
provided the same witness works on all chosen sources and none of
them reveals a record outside the observed set. -/
theorem common_possible_iff :
    (∃ U, seen E U = seen E T ∧ U ∈ common passes) ↔
      ∃ w, seen E T ⊆ seen E (passes w ∩ hull E T) := by
  constructor
  · rintro ⟨U, he, w, hw⟩
    have sub := (robust_iff ..).mpr (Subset.rfl : hull E T ⊆ hull E T) U he
    rw [← he]
    exact ⟨w, fun _ ⟨u, hu, hi⟩ => ⟨u, ⟨hw hu, sub hu⟩, hi⟩⟩
  · rintro ⟨w, hw⟩
    refine ⟨passes w ∩ hull E T, Set.Subset.antisymm ?_ ?_, w, inter_subset_left⟩
    · exact fun _ ⟨_, h, hi⟩ => h.2 hi
    · exact hw

/-- A sample, unlike a complete register, says nothing about the
absence of other records. It refutes the task iff it rules out each witness. -/
theorem common_safety_iff (k : ℕ) :
    Safety (atMost E k) (common passes) ↔
      ∀ U ∉ common passes, ∃ F ∈ atMost E k U,
        ∀ w, ∃ i ∈ F, i ∉ seen E (passes w) := by
  constructor
  · intro hs U hu
    obtain ⟨F, hf, bad⟩ := hs U hu
    exact ⟨F, hf, fun w => Set.not_subset.mp fun h =>
      bad ⟨passes w, ⟨w, Subset.rfl⟩, ⟨hf.1.1, h⟩, hf.2⟩⟩
  · intro h U hu
    obtain ⟨F, hf, bad⟩ := h U hu
    refine ⟨F, hf, ?_⟩
    rintro ⟨V, ⟨w, hw⟩, ⟨_, he⟩, _⟩
    obtain ⟨i, hi, hn⟩ := bad w
    obtain ⟨v, hv, hvi⟩ := he hi
    exact hn ⟨v, hw hv, hvi⟩

/-- The complete register determines success iff each witness can be
replaced by one that also covers all indistinguishable additions. -/
theorem common_preserved_iff :
    (∀ T U, seen E T = seen E U → T ∈ common passes → U ∈ common passes) ↔
      ∀ w, hull E (passes w) ∈ common passes := by
  constructor
  · exact fun h w ↦ h _ _ (seen_hull ..).symm ⟨w, Subset.rfl⟩
  · rintro h T U eq ⟨w, hw⟩
    obtain ⟨v, hv⟩ := h w
    refine ⟨v, fun u hu ↦ hv ?_⟩
    intro i hi
    obtain ⟨t, ht, hti⟩ := eq.ge (show i ∈ seen E U from ⟨u, hu, hi⟩)
    exact ⟨t, hw ht, hti⟩

/-- Each small sample from the pooled register occurs together in at
least one candidate. Its records may have different sources there. -/
def CoversSamples (E : H → Set I) (k : ℕ) (D : Set (Set H)) : Prop :=
  ∀ F ∈ atMost E k (⋃₀ D), ∃ T ∈ D, F ⊆ seen E T

theorem CoversSamples.uniformize {E : H → Set I} {k : ℕ} {D : Set (Set H)}
    {passes : W → Set H} (cover : CoversSamples E k D)
    (safe : Safety (atMost E k) (common passes)) (ok : ∀ T ∈ D, T ∈ common passes) :
    ∃ w, ∀ T ∈ D, T ⊆ passes w := by
  have pooled : ⋃₀ D ∈ common passes := by
    by_contra hn
    obtain ⟨F, hf, bad⟩ := safe _ hn
    obtain ⟨T, ht, sub⟩ := cover F hf
    exact bad ⟨T, ok T ht, ⟨hf.1.1, sub⟩, hf.2⟩
  obtain ⟨w, hw⟩ := pooled
  exact ⟨w, fun _ ht ↦ (subset_sUnion_of_mem ht).trans hw⟩

universe v

/-- If failures have certificates of size at most k, sample coverage
replaces the greatest-member hypothesis. A missing sample separates
the two quantifier orders using its own records as witnesses. -/
theorem bounded_uniformization_iff {I : Type v} (E : H → Set I) (k : ℕ) (D : Set (Set H)) :
    (∀ (W : Type v) (passes : W → Set H), Safety (atMost E k) (common passes) →
      (∀ T ∈ D, T ∈ common passes) → ∃ w, ∀ T ∈ D, T ⊆ passes w) ↔
    CoversSamples E k D := by
  constructor
  · intro h F hf
    by_contra bad
    let avoids := fun i : F ↦ {t : H | i.val ∉ E t}
    have survives (U : Set H) : U ∈ common avoids ↔ ¬ F ⊆ seen E U := by
      constructor
      · rintro ⟨i, hi⟩ sub
        obtain ⟨t, ht, hit⟩ := sub i.property
        exact hi ht hit
      · intro hn
        obtain ⟨i, hi, miss⟩ := not_subset.mp hn
        exact ⟨⟨i, hi⟩, fun t ht hit ↦ miss ⟨t, ht, hit⟩⟩
    have safe : Safety (atMost E k) (common avoids) := by
      intro U hu
      exact ⟨F, ⟨⟨hf.1.1, not_not.mp (mt (survives U).mpr hu)⟩, hf.2⟩,
        fun ⟨V, hv, hF⟩ ↦ (survives V).mp hv hF.1.2⟩
    obtain ⟨i, hi⟩ := h F avoids safe fun T ht ↦
      (survives T).mpr fun sub ↦ bad ⟨T, ht, sub⟩
    exact (survives _).mp ⟨i, sUnion_subset hi⟩ hf.1.2
  · exact fun cover _ _ ↦ cover.uniformize

end Normative.Hyperproperty
