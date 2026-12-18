module

public import Normative.Alignment
public import Normative.Hyperproperty

/-!
# An objective under imperfect information

The actor can rank acts differently on different reports. The target can
depend on the true situation. Compare on every menu offering a compliant act
in that situation, even if the menu is chosen after the objective is fixed.
-/

@[expose] public section

namespace Normative

variable {S I X : Type*}

namespace Ranking

/-- Every maximal choice complies whenever compliance is possible. -/
def Enforces (R : Ranking X) (P : Set X) : Prop :=
  ∀ M : Set X, (M ∩ P).Nonempty → R.maximal.choose M ⊆ P

theorem enforces_iff (R : Ranking X) (P : Set X) :
    R.Enforces P ↔ ∀ x ∈ P, ∀ y ∉ P, R.Strict x y := by
  constructor
  · intro h x hx y hy
    exact (Guidance.not_survives_maximal R y x).mp fun hm =>
      hy (h {y, x} ⟨x, by simp, hx⟩ hm)
  · rintro h M ⟨x, hx, hp⟩ y hy
    by_contra hn
    have hxy := h x hp y hn
    exact hxy.2 (hy.2 x hx hxy.1)

/-- Crossing permission sets require opposite strict comparisons. -/
theorem Enforces.nested {R : Ranking X} {P Q : Set X}
    (hp : R.Enforces P) (hq : R.Enforces Q) : P ⊆ Q ∨ Q ⊆ P := by
  by_cases h : P ⊆ Q
  · exact .inl h
  right
  obtain ⟨x, hx, hxq⟩ := Set.not_subset.mp h
  intro y hy
  by_contra hyp
  exact ((enforces_iff ..).mp hp x hx y hyp).2 ((enforces_iff ..).mp hq y hy x hxq).1

end Ranking

namespace Channel

/-- Each report supplies one ranking. The objective is assessed in every
situation that can give that report. -/
def AlignedObjective (K : Channel S I) (P : S → Set X) (R : I → Ranking X) : Prop :=
  ∀ i, ∀ s ∈ K.cell i, (R i).Enforces (P s)

/-- Regard each possible situation as one standard, with its own permitted acts. -/
def objective (K : Channel S I) (P : S → Set X) (i : I) : Ranking X :=
  Ranking.violations (K.cell i) P

/-- Nested targets make the violation ranking itself an aligned objective. -/
theorem objective_aligned (K : Channel S I) (P : S → Set X)
    (h : ∀ i, ∀ s ∈ K.cell i, ∀ t ∈ K.cell i, P s ⊆ P t ∨ P t ⊆ P s) :
    K.AlignedObjective P (K.objective P) := by
  refine fun i s hs => (Ranking.enforces_iff ..).mpr ?_
  intro x hx y hy
  constructor
  · rw [objective, Ranking.violations_ge_iff]
    rintro t ⟨ht, hyt⟩
    have hst := (h i s hs t ht).resolve_right fun hts => hy (hts hyt)
    exact ⟨ht, hst hx⟩
  · intro hle
    rw [objective, Ranking.violations_ge_iff] at hle
    exact hy (hle (a := s) ⟨hs, hx⟩).2

/-- With every menu in scope, a single objective per report exists exactly
when the permission sets within each cell form a chain under inclusion. -/
theorem alignedObjective_iff (K : Channel S I) (P : S → Set X) :
    (∃ R, K.AlignedObjective P R) ↔
      ∀ i, ∀ s ∈ K.cell i, ∀ t ∈ K.cell i, P s ⊆ P t ∨ P t ⊆ P s := by
  constructor
  · rintro ⟨R, hr⟩ i s hs t ht
    exact (hr i s hs).nested (hr i t ht)
  · exact fun h => ⟨_, K.objective_aligned P h⟩

/-- Any response that meets every feasible requirement survives the
violation ranking. It can have been chosen by an arbitrary procedure. -/
theorem mem_objective {K : Channel S I} {P : S → Set X} {i : I} {M : Set X} {x : X}
    (hx : x ∈ M) (h : ∀ s ∈ K.cell i, (M ∩ P s).Nonempty → x ∈ P s) :
    x ∈ (K.objective P i).maximal.choose M := by
  refine ⟨hx, fun y hy _ => ?_⟩
  rw [objective, Ranking.violations_ge_iff]
  exact fun s hs => ⟨hs.1, h s hs.1 ⟨y, hy, hs.2⟩⟩

/-- If any objective works, the canonical one leaves open precisely the
responses that would work even with a fresh choice on each menu. -/
theorem mem_objective_iff {K : Channel S I} {P : S → Set X}
    (h : ∃ R, K.AlignedObjective P R) (i : I) (M : Set X) (x : X) :
    x ∈ (K.objective P i).maximal.choose M ↔
      x ∈ M ∧ ∀ s ∈ K.cell i, (M ∩ P s).Nonempty → x ∈ P s := by
  have hr := K.objective_aligned P ((alignedObjective_iff ..).mp h)
  exact ⟨fun hx => ⟨hx.1, fun s hs hm => hr i s hs M hm hx⟩,
    fun hx => mem_objective hx.1 hx.2⟩

theorem AlignedObjective.refines {K : Channel S I} {P : S → Set X} {R : I → Ranking X}
    (hr : K.AlignedObjective P R) (i : I) :
    (R i).maximal.Refines (K.objective P i).maximal :=
  fun M _ hx => mem_objective hx.1 fun s hs hm => hr i s hs M hm hx

/-- Choosing afresh on every finite menu adds no power over fixing one
ranking per report in advance. Only two-act menus are needed in the converse. -/
theorem objective_iff_finite_menus (K : Channel S I) (P : S → Set X) :
    (∃ R, K.AlignedObjective P R) ↔
      ∀ i, ∀ M : Set X, M.Finite → M.Nonempty →
        ∃ x ∈ M, ∀ s ∈ K.cell i, (M ∩ P s).Nonempty → x ∈ P s := by
  constructor
  · intro h i M hf hm
    obtain ⟨x, hx⟩ := (K.objective P i).maximal_nonempty hf hm
    exact ⟨x, (mem_objective_iff h i M x).mp hx⟩
  · intro h
    apply (alignedObjective_iff ..).mpr
    intro i s hs t ht
    by_cases hst : P s ⊆ P t
    · exact .inl hst
    right
    obtain ⟨x, hx, hxt⟩ := Set.not_subset.mp hst
    intro y hy
    obtain ⟨z, hz, hp⟩ := h i {x,y} ((Set.finite_singleton _).insert _) ⟨x, by simp⟩
    rcases Set.mem_insert_iff.mp hz with rfl | he
    · exact (hxt (hp t ht ⟨y, by simp, hy⟩)).elim
    · rw [← Set.mem_singleton_iff.mp he]
      exact hp s hs ⟨x, by simp, hx⟩

/-- A finer report preserves the existence of an aligned objective. -/
theorem Refines.alignedObjective {J : Type*} {K : Channel S I} {D : Channel S J}
    (h : K.Refines D) (P : S → Set X) (hd : ∃ R, D.AlignedObjective P R) :
    ∃ R, K.AlignedObjective P R := by
  rw [alignedObjective_iff] at hd ⊢
  intro i s hs t ht
  obtain ⟨_, ⟨j, _, rfl⟩, hle⟩ := h _ ⟨i, ⟨s, hs⟩, rfl⟩
  exact hd j s (hle hs) t (hle ht)

/-- A deterministic report supports a single objective for every menu
iff it preserves the feasibility of every finite file and menu, compared
with seeing the situation itself. -/
theorem objective_iff_full_information (v : S → I) (P : S → Set X) :
    (∃ R, (read v).AlignedObjective P R) ↔
      ∀ F : Set S, F.Finite → ∀ M, Policy.Feasible v P F M ↔ Policy.Feasible id P F M := by
  rw [alignedObjective_iff, Policy.same_tasks_iff]
  simp only [cell, read, Set.mem_ofPred_eq, Set.mem_singleton_iff, id_eq]
  constructor
  · intro h s t hi
    exact ⟨fun he => ((h _ s rfl t he).elim hi.1 hi.2).elim, congrArg v⟩
  · rintro h i s rfl t he
    by_cases hs : P s ⊆ P t
    · exact .inl hs
    right
    by_contra ht
    exact hs ((h s t ⟨hs, ht⟩).mp he ▸ Set.Subset.rfl)

end Channel

namespace Hyperproperty

/-- One objective for each report, shared across all executions in the family. -/
def uniformObjective (v : S → I) (P : S → Set X) : Set (Set S) :=
  {T | ∃ R : I → Ranking X, ∀ s ∈ T, (R (v s)).Enforces (P s)}

theorem uniformObjective_iff (v : S → I) (P : S → Set X) (T : Set S) :
    T ∈ uniformObjective v P ↔
      ∀ s ∈ T, ∀ t ∈ T, v s = v t → P s ⊆ P t ∨ P t ⊆ P s := by
  let K := Channel.read (fun s : T ↦ v s)
  let L := fun s : T ↦ P s
  have aligned (R : I → Ranking X) :
      K.AlignedObjective L R ↔ ∀ s ∈ T, (R (v s)).Enforces (P s) :=
    ⟨fun h s hs ↦ h _ ⟨s, hs⟩ rfl, fun h i s hi ↦ (show i = v s from hi).symm ▸ h _ s.property⟩
  simp only [uniformObjective, Set.mem_ofPred_eq, ← aligned, Channel.alignedObjective_iff]
  exact ⟨fun h s hs t ht he ↦ h _ ⟨s, hs⟩ rfl ⟨t, ht⟩ he,
    fun h i s hs t ht ↦ h _ s.property _ t.property ((show i = v s from hs).symm.trans ht)⟩

/-- Two records suffice to disprove the existence of an objective, even
with infinitely many acts. Each need only certify the report and the two
opposite permission judgments in its own case. -/
theorem objective_safety {J : Type*} (E : S → Set J) (v : S → I) (P : S → Set X)
    (cert : ∀ s x y, x ∈ P s → y ∉ P s →
      ∃ j ∈ E s, ∀ u, j ∈ E u → v u = v s ∧ x ∈ P u ∧ y ∉ P u) :
    Records.Safety (atMost E 2) (uniformObjective v P) := by
  intro T hT
  rw [uniformObjective_iff] at hT
  push Not at hT
  obtain ⟨s, hs, t, ht, he, hn, hm⟩ := hT
  obtain ⟨x, hx, hxt⟩ := Set.not_subset.mp hn
  obtain ⟨y, hy, hys⟩ := Set.not_subset.mp hm
  obtain ⟨j, hj, hj'⟩ := cert s x y hx hys
  obtain ⟨k, hk, hk'⟩ := cert t y x hy hxt
  refine ⟨{j, k}, ⟨⟨(Set.finite_singleton _).insert _,
    Set.pair_subset ⟨s, hs, hj⟩ ⟨t, ht, hk⟩⟩, ?_⟩, ?_⟩
  · simpa using Set.ncard_insert_le j {k}
  · rintro ⟨U, hu, ⟨_, hF⟩, _⟩
    obtain ⟨a, ha, hja⟩ := hF (Set.mem_insert j _)
    obtain ⟨b, hb, hkb⟩ := hF (Set.mem_insert_of_mem j rfl)
    obtain ⟨ea, hxa, hya⟩ := hj' a hja
    obtain ⟨eb, hyb, hxb⟩ := hk' b hkb
    exact ((uniformObjective_iff ..).mp hu a ha b hb (ea.trans (he.trans eb.symm))).elim
      (fun h => hxb (h hxa)) (fun h => hya (h hyb))

end Hyperproperty

end Normative
