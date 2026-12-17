module

public import Normative.Objectives

/-!
# A fixed task with overlapping reports

Vary both the file and the menu. On finite files it suffices to test
minimal obstructions. Arbitrary files require the full intersection test.
-/

@[expose] public section

namespace Normative.Channel

open Set

variable {S I J X : Type*}

/-- Choose from M for each report still possible in F. -/
def Solves (K : Channel S I) (L : S → Set X) (F : Set S) (M : Set X) : Prop :=
  ∀ i, (F ∩ K.cell i).Nonempty → ∃ x ∈ M, ∀ s ∈ F ∩ K.cell i, x ∈ L s

theorem solves_read (v : S → I) (L : S → Set X) (F : Set S) (M : Set X) :
    (read v).Solves L F M ↔ Policy.Feasible v L F M := by
  simp [Solves, Policy.feasible_iff, read, cell, Set.Nonempty, eq_comm]

/-- Every row rules out some act that all the others accept. -/
def Essential (L : S → Set X) (A : Set S) : Prop :=
  ∀ s ∈ A, ∃ x, x ∉ L s ∧ ∀ t ∈ A, t ≠ s → x ∈ L t

/-- One report can leave the entire subfile open. -/
def Together (K : Channel S I) (A : Set S) : Prop := ∃ i, A ⊆ K.cell i

variable {K : Channel S I} {D : Channel S J} {L : S → Set X} {A F : Set S} {M : Set X}

/-- Acts acceptable throughout the subfile before the menu is known. -/
def commonActs (L : S → Set X) (A : Set S) : Set X := {x | ∀ s ∈ A, x ∈ L s}

/-- A replacement works on arbitrary files iff every subfile it can
leave together has the same common acts as one of the old reports
restricted to that subfile. Test with all acts outside the intersection. -/
theorem substitutes_all_iff (K : Channel S I) (D : Channel S J) (L : S → Set X) :
    (∀ F M, D.Solves L F M → K.Solves L F M) ↔
    ∀ A, A.Nonempty → K.Together A →
      ∃ j, (A ∩ D.cell j).Nonempty ∧ commonActs L (A ∩ D.cell j) = commonActs L A := by
  constructor
  · rintro transfer A ⟨s, hs⟩ ⟨i, sub⟩
    have bad : ¬ D.Solves L A (commonActs L A)ᶜ := by
      intro ok
      obtain ⟨x, hx, good⟩ := transfer _ _ ok i ⟨s, hs, sub hs⟩
      exact hx fun t ht ↦ good t ⟨ht, sub ht⟩
    unfold Solves at bad
    push Not at bad
    obtain ⟨j, ne, fail⟩ := bad
    refine ⟨j, ne, Subset.antisymm ?_ (fun _ good t ht ↦ good t ht.1)⟩
    intro x hx
    by_contra hn
    obtain ⟨t, ht, no⟩ := fail x hn
    exact no (hx t ht)
  · intro h F M ok i hi
    obtain ⟨j, ⟨s, hs, hj⟩, eq⟩ := h _ hi ⟨i, inter_subset_right⟩
    obtain ⟨x, hx, good⟩ := ok j ⟨s, hs.1, hj⟩
    refine ⟨x, hx, ?_⟩
    change x ∈ commonActs L (F ∩ K.cell i)
    rw [← eq]
    exact fun t ht ↦ good t ⟨ht.1.1, ht.2⟩

/-- With no finiteness restriction, every nonempty subfile within
one report must have a least permission set under inclusion. -/
theorem substitutes_id_iff_least (K : Channel S I) (L : S → Set X) :
    (∀ F M, (read id).Solves L F M → K.Solves L F M) ↔
    ∀ A, A.Nonempty → K.Together A → ∃ s ∈ A, ∀ t ∈ A, L s ⊆ L t := by
  rw [substitutes_all_iff]
  constructor
  · intro h A ne together
    obtain ⟨j, ⟨s, hs, hj⟩, eq⟩ := h A ne together
    change j = s at hj
    subst j
    refine ⟨s, hs, fun t ht x hx ↦ ?_⟩
    have good : x ∈ commonActs L (A ∩ (read id).cell s) :=
      fun u hu ↦ (show s = u from hu.2) ▸ hx
    exact (eq.subset good) t ht
  · intro h A ne together
    obtain ⟨s, hs, least⟩ := h A ne together
    exact ⟨s, ⟨s, hs, rfl⟩, Subset.antisymm
      (fun _ good t ht ↦ least t ht (good s ⟨hs, rfl⟩)) (fun _ good t ht ↦ good t ht.1)⟩

private theorem separation (K : Channel S I) (h : Essential L A) (ha : A.Nonempty) :
    K.Solves L A {x | ∃ s ∈ A, x ∉ L s} ↔ ¬ K.Together A := by
  constructor
  · rintro hp ⟨i, sub⟩
    obtain ⟨s, hs⟩ := ha
    obtain ⟨x, ⟨t, ht, bad⟩, good⟩ := hp i ⟨s, hs, sub hs⟩
    exact bad (good t ⟨ht, sub ht⟩)
  · intro hn i _
    obtain ⟨s, hs, hi⟩ := not_subset.mp fun sub => hn ⟨i, sub⟩
    obtain ⟨x, hx, hgood⟩ := h s hs
    exact ⟨x, ⟨s, hs, hx⟩, fun t ht => hgood t ht.1 (fun e => hi (e ▸ ht.2))⟩

theorem Solves.transfer (hp : D.Solves L F M) (hf : F.Finite)
    (h : ∀ B : Set S, B.Finite → B.Nonempty → Essential L B → K.Together B → D.Together B) :
    K.Solves L F M := by
  intro i hi
  obtain ⟨s, hs, _⟩ := hi
  obtain ⟨j, hj⟩ := D.total s
  obtain ⟨x₀, hx₀, _⟩ := hp j ⟨s, hs, hj⟩
  by_contra bad
  let fail := fun B : Set S => ¬ ∃ x ∈ M, ∀ t ∈ B, x ∈ L t
  have fin : (𝒫 (F ∩ K.cell i)).Finite := (hf.inter_of_left _).powerset
  obtain ⟨B, ⟨hb, failB⟩, hmin⟩ :=
    (fin.sep fail).exists_minimal ⟨_, Subset.rfl, bad⟩
  change B ⊆ F ∩ K.cell i at hb
  have ne : B.Nonempty := by
    by_contra hn
    exact failB ⟨x₀, hx₀, fun t ht => (hn ⟨t, ht⟩).elim⟩
  have ess : Essential L B := by
    intro t ht
    have good : ¬ fail (B \ {t}) := by
      intro hn
      have sub : B ⊆ B \ {t} := hmin ⟨sdiff_subset.trans hb, hn⟩ sdiff_subset
      exact (sub ht).2 rfl
    obtain ⟨x, hx, ok⟩ := not_not.mp good
    refine ⟨x, fun hxt => failB ⟨x, hx, ?_⟩, fun u hu he => ok u ⟨hu, he⟩⟩
    intro u hu
    by_cases e : u = t
    · exact e.symm ▸ hxt
    · exact ok u ⟨hu, e⟩
  obtain ⟨k, sub⟩ := h B (hf.subset (hb.trans inter_subset_left)) ne ess
    ⟨i, hb.trans inter_subset_right⟩
  obtain ⟨t, ht⟩ := ne
  obtain ⟨x, hx, good⟩ := hp k ⟨t, (hb ht).1, sub ht⟩
  exact failB ⟨x, hx, fun u hu => good u ⟨(hb hu).1, sub hu⟩⟩

/-- Direction matters. A replacement may separate old obstructions,
but must never introduce a new one. -/
theorem substitutes_iff (K : Channel S I) (D : Channel S J) (L : S → Set X) :
    (∀ F : Set S, F.Finite → ∀ M, D.Solves L F M → K.Solves L F M) ↔
    ∀ B : Set S, B.Finite → B.Nonempty → Essential L B → K.Together B → D.Together B := by
  constructor
  · intro h B hf hb he hk
    by_contra hn
    exact (separation K he hb).mp (h B hf _ ((separation D he hb).mpr hn)) hk
  · exact fun h _ hf _ hp => hp.transfer hf h

/-- Even an overlapping report matches full information on every finite
file and menu precisely when it supports a priority ranking. -/
theorem aligned_iff_substitutes_id (K : Channel S I) (L : S → Set X) :
    (∃ R, K.AlignedObjective L R) ↔
      ∀ F : Set S, F.Finite → ∀ M, (read id).Solves L F M → K.Solves L F M := by
  rw [alignedObjective_iff, substitutes_iff]
  constructor
  · rintro h B _ ⟨s, hs⟩ he ⟨i, sub⟩
    refine ⟨s, fun t ht => ?_⟩
    change s = t
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := he s hs
    obtain ⟨y, hy, hy'⟩ := he t ht
    exact (h i s (sub hs) t (sub ht)).elim
      (fun le => hy (le (hy' s hs hn))) (fun le => hx (le (hx' t ht (Ne.symm hn))))
  · intro h i s hs t ht
    by_contra hn
    obtain ⟨x, hx, hxt⟩ := not_subset.mp fun sub => hn (.inl sub)
    obtain ⟨y, hy, hys⟩ := not_subset.mp fun sub => hn (.inr sub)
    have ess : Essential L {s,t} := by
      simp only [Essential, forall_mem_insert, forall_mem_singleton]
      exact ⟨⟨y, hys, fun h => (h rfl).elim, fun _ => hy⟩,
        ⟨x, hxt, fun _ => hx, fun h => (h rfl).elim⟩⟩
    obtain ⟨u, hu⟩ := h {s,t} ((finite_singleton t).insert s) ⟨s, mem_insert _ _⟩ ess
      ⟨i, pair_subset hs ht⟩
    have us : u = s := hu (mem_insert _ _)
    have ut : u = t := hu (mem_insert_of_mem _ rfl)
    exact hxt (us.symm.trans ut ▸ hx)

/-- For arbitrary files the extra requirement on priorities is
attainment, even on infinite menus. -/
theorem substitutes_id_iff_attained (K : Channel S I) (L : S → Set X) :
    (∀ F M, (read id).Solves L F M → K.Solves L F M) ↔
    ∃ R, K.AlignedObjective L R ∧
      ∀ i, ∀ M : Set X, M.Nonempty → ((R i).maximal.choose M).Nonempty := by
  constructor
  · intro h
    have aligned := (aligned_iff_substitutes_id K L).mpr fun F _ ↦ h F
    refine ⟨K.objective L, K.objective_aligned L ((alignedObjective_iff ..).mp aligned), ?_⟩
    intro i M hm
    let A := {s ∈ K.cell i | (M ∩ L s).Nonempty}
    by_cases ne : A.Nonempty
    · obtain ⟨s, hs, least⟩ := (substitutes_id_iff_least ..).mp h A ne ⟨i, fun _ ht ↦ ht.1⟩
      obtain ⟨x, hx, ok⟩ := hs.2
      exact ⟨x, mem_objective hx fun t ht feasible ↦ least t ⟨ht, feasible⟩ ok⟩
    · obtain ⟨x, hx⟩ := hm
      exact ⟨x, mem_objective hx fun t ht feasible ↦ (ne ⟨t, ht, feasible⟩).elim⟩
  · rintro ⟨R, aligned, attained⟩ F M full i ⟨s, hs, _⟩
    obtain ⟨z, hz, _⟩ := full s ⟨s, hs, rfl⟩
    obtain ⟨x, hx⟩ := attained i M ⟨z, hz⟩
    refine ⟨x, hx.1, fun t ht ↦ aligned i t ht.2 M ?_ hx⟩
    obtain ⟨y, hy, ok⟩ := full t ⟨t, ht.1, rfl⟩
    exact ⟨y, hy, ok t ⟨ht.1, rfl⟩⟩

end Normative.Channel
