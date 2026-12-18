module

public import Normative.Objectives

/-!
# A fixed task with overlapping reports

Vary both the file and the menu. If either is finite, a loss can
be witnessed on equally many rows and acts. With neither restriction
the full intersection test applies.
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

/-- Full information allows a separate choice at every situation. -/
@[simp] theorem solves_id_iff (L : S → Set X) (F : Set S) (M : Set X) :
    (read id).Solves L F M ↔ ∀ s ∈ F, (M ∩ L s).Nonempty := by
  simp +contextual [Solves, read, cell, Set.Nonempty]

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

/-- Choose one act per row, rejected there and nowhere else in the
file. The acts are distinct. Any old report leaves out some row and
can use that row's act. One new report rules out the whole menu. -/
private theorem separating_menu (hf : A.Finite) (ha : A.Nonempty)
    (hk : K.Together A) (hd : ¬ D.Together A)
    (w : ∀ s ∈ A, ∃ x ∈ M, x ∉ L s ∧ ∀ t ∈ A, t ≠ s → x ∈ L t) :
    ∃ N ⊆ M, N.Finite ∧ N.ncard = A.ncard ∧ D.Solves L A N ∧ ¬ K.Solves L A N := by
  let : Finite A := hf.to_subtype
  choose act mem reject accept using fun s : A ↦ w s s.property
  have inj : Function.Injective act := by
    intro s t eq
    apply Subtype.ext
    by_contra ne
    exact reject s (eq.symm ▸ accept t s s.property ne)
  refine ⟨range act, ?_, finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact mem s
  · rw [ncard_range_of_injective inj, Nat.card_coe_set_eq]
  · intro i _
    obtain ⟨s, hs, miss⟩ := not_subset.mp fun sub ↦ hd ⟨i, sub⟩
    refine ⟨act ⟨s, hs⟩, mem_range_self _, fun t ht ↦ accept ⟨s, hs⟩ t ht.1 ?_⟩
    exact fun (e : t = s) ↦ miss (e ▸ ht.2)
  · intro ok
    obtain ⟨i, sub⟩ := hk
    obtain ⟨s, hs⟩ := ha
    obtain ⟨_, ⟨t, rfl⟩, good⟩ := ok i ⟨s, hs, sub hs⟩
    exact reject t (good t ⟨t.property, sub t.property⟩)

theorem Essential.separates (he : Essential L A) (hf : A.Finite) (ha : A.Nonempty)
    (hk : K.Together A) (hd : ¬ D.Together A) :
    ∃ M : Set X, M.Finite ∧ M.ncard = A.ncard ∧ D.Solves L A M ∧ ¬ K.Solves L A M := by
  obtain ⟨M, _, h⟩ := separating_menu (L := L) (M := univ) hf ha hk hd
    (by simpa [Essential] using he)
  exact ⟨M, h⟩

/-- When either side of a failed decision is finite, retain a finite
group behind one new report. For a finite menu, one rejecting row
per act suffices even if the original file is infinite. -/
private theorem Solves.finite_failure (hp : D.Solves L F M) (bad : ¬ K.Solves L F M)
    (fin : F.Finite ∨ M.Finite) :
    M.Nonempty ∧ ∃ A ⊆ F, A.Finite ∧ K.Together A ∧ ¬ ∃ x ∈ M, ∀ s ∈ A, x ∈ L s := by
  unfold Solves at bad
  push Not at bad
  obtain ⟨i, ⟨s, hs, _⟩, no⟩ := bad
  obtain ⟨j, hj⟩ := D.total s
  obtain ⟨x, hx, _⟩ := hp j ⟨s, hs, hj⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  rcases fin with hf | hm
  · refine ⟨_, inter_subset_left, hf.inter_of_left _, ⟨i, inter_subset_right⟩, ?_⟩
    rintro ⟨a, ha, good⟩
    obtain ⟨t, ht, reject⟩ := no a ha
    exact reject (good t ht)
  · let : Finite M := hm.to_subtype
    choose row mem reject using fun x : M ↦ no x x.property
    have sub : range row ⊆ F ∩ K.cell i := by
      rintro _ ⟨x, rfl⟩
      exact mem x
    exact ⟨_, sub.trans inter_subset_left, finite_range _, ⟨i, sub.trans inter_subset_right⟩,
      fun ⟨x, hx, good⟩ ↦ reject ⟨x, hx⟩ (good _ (mem_range_self _))⟩

/-- Every separation with finite file or finite menu contains a
separation on an essential subfile and an equally large submenu.
The original channels and permissions stay fixed. -/
theorem Solves.separating_subsets (hp : D.Solves L F M) (bad : ¬ K.Solves L F M)
    (fin : F.Finite ∨ M.Finite) :
    ∃ B ⊆ F, B.Finite ∧ (B.Nonempty ∧ Essential L B ∧ K.Together B ∧ ¬ D.Together B) ∧
      ∃ N ⊆ M, N.Finite ∧ N.ncard = B.ncard ∧ D.Solves L B N ∧ ¬ K.Solves L B N := by
  obtain ⟨⟨x₀, hx₀⟩, A, sub, ha, ⟨i, cell⟩, no⟩ := hp.finite_failure bad fin
  let fail := fun B : Set S ↦ ¬ ∃ x ∈ M, ∀ t ∈ B, x ∈ L t
  obtain ⟨B, ⟨hb, failB⟩, hmin⟩ := (ha.powerset.sep fail).exists_minimal ⟨_, Subset.rfl, no⟩
  change B ⊆ A at hb
  have ne : B.Nonempty := by
    by_contra empty
    exact failB ⟨x₀, hx₀, fun t ht ↦ (empty ⟨t, ht⟩).elim⟩
  have hk : K.Together B := ⟨i, hb.trans cell⟩
  have hd : ¬ D.Together B := by
    rintro ⟨j, all⟩
    obtain ⟨s, hs⟩ := ne
    obtain ⟨x, hx, good⟩ := hp j ⟨s, sub (hb hs), all hs⟩
    exact failB ⟨x, hx, fun t ht ↦ good t ⟨sub (hb ht), all ht⟩⟩
  have w : ∀ s ∈ B, ∃ x ∈ M, x ∉ L s ∧ ∀ t ∈ B, t ≠ s → x ∈ L t := by
    intro s hs
    have good : ¬ fail (B \ {s}) := by
      intro hn
      have le : B ⊆ B \ {s} := hmin ⟨sdiff_subset.trans hb, hn⟩ sdiff_subset
      exact (le hs).2 rfl
    obtain ⟨x, hx, ok⟩ := not_not.mp good
    refine ⟨x, hx, fun hxs ↦ failB ⟨x, hx, ?_⟩, fun t ht ne ↦ ok t ⟨ht, ne⟩⟩
    intro t ht
    by_cases e : t = s
    · exact e.symm ▸ hxs
    · exact ok t ⟨ht, e⟩
  refine ⟨B, hb.trans sub, ha.subset hb, ⟨ne, ?_, hk, hd⟩,
    separating_menu (ha.subset hb) ne hk hd w⟩
  intro s hs
  obtain ⟨x, _, h⟩ := w s hs
  exact ⟨x, h⟩

theorem Solves.transfer (hp : D.Solves L F M) (hf : F.Finite)
    (h : ∀ B : Set S, B.Finite → B.Nonempty → Essential L B → K.Together B → D.Together B) :
    K.Solves L F M := by
  by_contra bad
  obtain ⟨B, _, fin, ⟨ne, ess, hk, hd⟩, _⟩ := hp.separating_subsets bad (.inl hf)
  exact hd (h B fin ne ess hk)

/-- Direction matters. A replacement may separate old obstructions,
but must never introduce a new one. -/
theorem substitutes_iff (K : Channel S I) (D : Channel S J) (L : S → Set X) :
    (∀ F : Set S, F.Finite → ∀ M, D.Solves L F M → K.Solves L F M) ↔
    ∀ B : Set S, B.Finite → B.Nonempty → Essential L B → K.Together B → D.Together B := by
  constructor
  · intro h B hf hb he hk
    by_contra hn
    obtain ⟨M, _, _, ok, bad⟩ := he.separates hf hb hk hn
    exact bad (h B hf M ok)
  · exact fun h _ hf _ hp ↦ hp.transfer hf h

/-- A version of the replacement test indexed by finite sets of records. -/
theorem substitutes_finset_iff (K : Channel S I) (D : Channel S J) (L : S → Set X) :
    (∀ F : Set S, F.Finite → ∀ M, D.Solves L F M → K.Solves L F M) ↔
    ∀ B : Finset S, B.Nonempty → Essential L B → K.Together B → D.Together B := by
  rw [substitutes_iff]
  exact ⟨fun h B ↦ h B B.finite_toSet, fun h B hb ↦ by simpa using h hb.toFinset⟩

/-- With at most k acts, even on arbitrary files, only essential
groups of at most k situations can obstruct replacement. -/
theorem substitutes_bounded_iff (K : Channel S I) (D : Channel S J) (L : S → Set X) (k : ℕ) :
    (∀ F, ∀ M : Set X, M.Finite → M.ncard ≤ k → D.Solves L F M → K.Solves L F M) ↔
    ∀ B : Set S, B.Finite → B.ncard ≤ k → B.Nonempty → Essential L B →
      K.Together B → D.Together B := by
  constructor
  · intro h B hf size ne he hk
    by_contra hd
    obtain ⟨M, hm, eq, ok, bad⟩ := he.separates hf ne hk hd
    exact bad (h B M hm (eq.le.trans size) ok)
  · intro h F M hm size ok
    by_contra bad
    obtain ⟨B, _, hf, ⟨ne, he, hk, hd⟩, N, sub, _, eq, _⟩ :=
      ok.separating_subsets bad (.inr hm)
    exact hd (h B hf (eq.ge.trans ((ncard_le_ncard sub hm).trans size)) ne he hk)

/-- The least finite separating file and the least finite separating
menu have the same size. The unrestricted side may be infinite. -/
theorem separation_size_iff (K : Channel S I) (D : Channel S J) (L : S → Set X) (k : ℕ) :
    (∃ F : Set S, F.Finite ∧ F.ncard ≤ k ∧ ∃ M, D.Solves L F M ∧ ¬ K.Solves L F M) ↔
    ∃ M : Set X, M.Finite ∧ M.ncard ≤ k ∧ ∃ F, D.Solves L F M ∧ ¬ K.Solves L F M := by
  constructor
  · rintro ⟨F, hf, size, M, ok, bad⟩
    obtain ⟨B, sub, _, _, N, _, hn, eq, loss⟩ := ok.separating_subsets bad (.inl hf)
    exact ⟨N, hn, eq.le.trans ((ncard_le_ncard sub hf).trans size), B, loss⟩
  · rintro ⟨M, hm, size, F, ok, bad⟩
    obtain ⟨B, _, hb, _, N, sub, _, eq, loss⟩ := ok.separating_subsets bad (.inr hm)
    exact ⟨B, hb, eq.ge.trans ((ncard_le_ncard sub hm).trans size), N, loss⟩

/-- Even an overlapping report matches full information on every finite
file and menu precisely when it supports a priority ranking. -/
theorem aligned_iff_substitutes_id (K : Channel S I) (L : S → Set X) :
    (∃ R, K.AlignedObjective L R) ↔
      ∀ F : Set S, F.Finite → ∀ M, (read id).Solves L F M → K.Solves L F M := by
  rw [alignedObjective_iff]
  simp_rw [solves_id_iff]
  constructor
  · intro nested F hf M full i ne
    obtain ⟨s, hs, minimal⟩ := (hf.inter_of_left _).exists_minimalFor L _ ne
    obtain ⟨x, hx, ok⟩ := full s hs.1
    refine ⟨x, hx, fun t ht ↦ ?_⟩
    exact ((nested i s hs.2 t ht.2).elim id (minimal ht)) ok
  · intro h i s hs t ht
    by_contra! bad
    obtain ⟨x, hx, hxt⟩ := not_subset.mp bad.1
    obtain ⟨y, hy, hys⟩ := not_subset.mp bad.2
    have full : ∀ u ∈ ({s, t} : Set S), (({x, y} : Set X) ∩ L u).Nonempty := by
      simp only [forall_mem_insert, forall_mem_singleton]
      exact ⟨⟨x, by simp, hx⟩, ⟨y, by simp, hy⟩⟩
    obtain ⟨z, hz, ok⟩ := h _ ((finite_singleton _).insert _) _ full i ⟨s, by simp, hs⟩
    rcases mem_insert_iff.mp hz with rfl | rfl
    · exact hxt (ok t ⟨by simp, ht⟩)
    · exact hys (ok s ⟨by simp, hs⟩)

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
    rw [solves_id_iff] at full
    obtain ⟨x, hx⟩ := attained i M (full s hs).left
    exact ⟨x, hx.1, fun t ht ↦ aligned i t ht.2 M (full t ht.1) hx⟩

end Normative.Channel
