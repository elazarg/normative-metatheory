module

public import Normative.Objectives

/-!
# A fixed task with overlapping reports

Vary both the file and the menu. The tests that distinguish two channels
are exactly the finite sets of rows that can form a minimal obstruction.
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

end Normative.Channel
