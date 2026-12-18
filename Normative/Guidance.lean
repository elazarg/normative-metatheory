module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Logic.Relation

/-! Value and choice on a single actor's menus, with no finiteness assumption. -/

@[expose] public section

namespace Normative

/-- A menu may have no permissible option. -/
@[ext] structure Guidance (X : Type*) where
  /-- The permissible acts on each menu. -/
  choose : Set X → Set X
  /-- Only offered acts may be selected. -/
  subset : ∀ M, choose M ⊆ M

/-- A preorder with `ge x y` read as “x is at least as good as y”. -/
@[ext] structure Ranking (X : Type*) where
  /-- The weak preference relation, with the better act on the left. -/
  ge : X → X → Prop
  /-- Every act is at least as good as itself. -/
  refl (x : X) : ge x x
  /-- Weak preference is transitive. -/
  trans {x y z : X} : ge x y → ge y z → ge x z

variable {X N : Type*}

/-- The live standards violated by an act. -/
def violated (F : Set N) (P : N → Set X) (x : X) : Set N :=
  {n | n ∈ F ∧ x ∉ P n}

namespace Guidance

/-- Each rival on the menu must pass a separate test, including the act itself. -/
def pairwise (passes : X → X → Prop) : Guidance X where
  choose M := {x | x ∈ M ∧ ∀ y ∈ M, passes x y}
  subset _ _ h := h.1

/-- Permit exactly the offered acts that violate no live standard. -/
def compliance (F : Set N) (P : N → Set X) : Guidance X where
  choose M := {x | x ∈ M ∧ violated F P x = ∅}
  subset _ _ h := h.1

theorem mem_compliance_iff {F : Set N} {P : N → Set X} {x : X} {M : Set X} :
    x ∈ (compliance F P).choose M ↔ x ∈ M ∧ ∀ n ∈ F, x ∈ P n := by
  simp [compliance, violated, Set.eq_empty_iff_forall_notMem]

/-- Permission is independent of the other offers and passes to every
act at least as good. The permissible set may be empty. -/
def ByUpperSet (C : Guidance X) (R : Ranking X) : Prop :=
  ∃ Q : Set X, (∀ ⦃x y⦄, R.ge x y → y ∈ Q → x ∈ Q) ∧ ∀ M, C.choose M = M ∩ Q

/-- Removing alternatives preserves permission for an act left on the menu. -/
def Contracts (C : Guidance X) : Prop :=
  ∀ {M L : Set X} {x : X}, M ⊆ L → x ∈ M → x ∈ C.choose L → x ∈ C.choose M

/-- Permission on every menu in a nonempty family extends to their union. -/
def Expands (C : Guidance X) : Prop :=
  ∀ {A : Set (Set X)} {x : X}, A.Nonempty →
    (∀ M ∈ A, x ∈ C.choose M) → x ∈ C.choose (⋃₀ A)

/-- Reconstruct the rule by testing each pair, including the singleton when `x = y`. -/
theorem eq_pairwise {C : Guidance X} (hc : C.Contracts) (he : C.Expands) :
    C = pairwise (fun x y => x ∈ C.choose {x, y}) := by
  ext M x
  constructor
  · intro h
    have hx := C.subset M h
    exact ⟨hx, fun y hy => hc (Set.pair_subset hx hy) (Set.mem_insert _ _) h⟩
  · rintro ⟨hx, h⟩
    let A : Set (Set X) := {L | x ∈ C.choose L}
    have cover : M ⊆ ⋃₀ A := by
      intro y hy
      exact Set.mem_sUnion.mpr ⟨{x, y}, h y hy, by simp⟩
    exact hc cover hx (he ⟨{x, x}, h x hx⟩ fun _ hL => hL)

/-- Pairwise tests capture exactly contraction and arbitrary expansion. -/
theorem pairwise_iff (C : Guidance X) :
    (∃ passes, C = pairwise passes) ↔ C.Contracts ∧ C.Expands := by
  constructor
  · rintro ⟨p, rfl⟩
    constructor
    · intro M L x hML hx h
      exact ⟨hx, fun y hy => h.2 y (hML hy)⟩
    · intro A x hA h
      obtain ⟨M, hM⟩ := hA
      refine ⟨Set.mem_sUnion_of_mem (h M hM).1 hM, ?_⟩
      intro y hy
      obtain ⟨L, hL, hy⟩ := Set.mem_sUnion.mp hy
      exact (h L hL).2 y hy
  · exact fun ⟨hc, he⟩ => ⟨_, eq_pairwise hc he⟩

variable {C : Guidance X}

/-- Whether an act survives the presence of a single rival. The diagonal
records the choice on singleton menus. -/
def survives (C : Guidance X) (x y : X) : Prop := x ∈ C.choose {x, y}

theorem survives_pairwise {r : X → X → Prop} (hr : ∀ x, r x x) (x y : X) :
    (pairwise r).survives x y ↔ r x y := by
  simp [survives, pairwise, hr]

theorem mem_iff_survives (hc : C.Contracts) (he : C.Expands) (M : Set X) (x : X) :
    x ∈ C.choose M ↔ x ∈ M ∧ ∀ y ∈ M, C.survives x y := by
  conv_lhs => rw [eq_pairwise hc he]
  rfl

/-- Restricting the offers first can only add to the result of screening
the original choices for permission. -/
theorem screen_subset (hc : C.Contracts) (P M : Set X) :
    C.choose M ∩ P ⊆ C.choose (M ∩ P) :=
  fun _ h => hc Set.inter_subset_left ⟨C.subset M h.1, h.2⟩ h.1

/-- For a pairwise rule the order of screening and choice is immaterial
exactly when individually eligible, permitted acts survive every prohibited rival. -/
theorem screen_eq_restrict_iff (hc : C.Contracts) (he : C.Expands) (P : Set X) :
    (∀ M, C.choose M ∩ P = C.choose (M ∩ P)) ↔
      ∀ x ∈ P, x ∈ C.choose {x} → ∀ y ∉ P, C.survives x y := by
  constructor
  · intro h x hx eligible y hy
    have eq : ({x, y} : Set X) ∩ P = {x} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      grind
    have e := h {x, y}
    rw [eq] at e
    exact ((Set.ext_iff.mp e x).mpr eligible).1
  · intro h M
    apply Set.Subset.antisymm (screen_subset hc P M)
    intro x hx
    have hm := C.subset _ hx
    have eligible := hc (Set.singleton_subset_iff.mpr hm) (Set.mem_singleton x) hx
    refine ⟨(mem_iff_survives hc he M x).mpr ⟨hm.1, ?_⟩, hm.2⟩
    intro y hy
    by_cases hp : y ∈ P
    · exact (mem_iff_survives hc he _ _).mp hx |>.2 y ⟨hy, hp⟩
    · exact h x hm.2 eligible y hp

/-- A rival can disqualify an act only if the act could be chosen alone. -/
def disqualifiedBy (C : Guidance X) (x y : X) : Prop :=
  x ∈ C.choose {x} ∧ ¬ C.survives x y

/-- The permission sets for which the two orders agree are precisely the
sets closed under the implications from acts to their disqualifying rivals. -/
theorem screen_eq_restrict_iff_closed (hc : C.Contracts) (he : C.Expands) (P : Set X) :
    (∀ M, C.choose M ∩ P = C.choose (M ∩ P)) ↔
      ∀ x ∈ P, ∀ y, C.disqualifiedBy x y → y ∈ P := by
  rw [screen_eq_restrict_iff hc he]
  simp only [disqualifiedBy, and_imp]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦
    ⟨fun h y e ↦ not_imp_comm.mp (h e y), fun h e y ↦ not_imp_comm.mp (h y e)⟩

/-- Even without the pairwise assumptions, order never matters for any
permission set exactly when choice itself is a fixed constraint. -/
theorem screen_all_iff (C : Guidance X) :
    (∀ P M, C.choose M ∩ P = C.choose (M ∩ P)) ↔
      ∀ M, C.choose M = M ∩ C.choose Set.univ := by
  constructor
  · intro h M
    simpa only [Set.univ_inter, Set.inter_comm M] using (h M Set.univ).symm
  · intro h P M
    rw [h M, h (M ∩ P), Set.inter_right_comm]

/-- Compare the answers only when at least one permitted option is available. -/
def AgreesWhereFeasible (C : Guidance X) (P : Set X) (menus : Set (Set X)) : Prop :=
  ∀ M ∈ menus, (M ∩ P).Nonempty → C.choose M = M ∩ P

/-- For a choice rule satisfying contraction, one checks permitted acts on
the largest menu and excluded acts on the smallest relevant menus. -/
theorem agrees_iff_smallest {C : Guidance X} (hc : C.Contracts) (P : Set X)
    (menus : Set (Set X)) (top : Set.univ ∈ menus) (hull : X → X → Set X)
    (mem : ∀ x y, hull x y ∈ menus)
    (contains : ∀ x y, x ∈ hull x y ∧ y ∈ hull x y)
    (least : ∀ M ∈ menus, ∀ x ∈ M, ∀ y ∈ M, hull x y ⊆ M) :
    AgreesWhereFeasible C P menus ↔
      P ⊆ C.choose Set.univ ∧ ∀ x ∉ P, ∀ y ∈ P, x ∉ C.choose (hull x y) := by
  constructor
  · intro h
    constructor
    · intro y hy
      rw [h _ top ⟨y, Set.mem_univ _, hy⟩]
      exact ⟨Set.mem_univ _, hy⟩
    · intro x hx y hy
      rw [h _ (mem x y) ⟨y, (contains x y).2, hy⟩]
      exact fun hxy => hx hxy.2
  · rintro ⟨best, exclude⟩ M hm ⟨y, hmy, hy⟩
    ext x
    constructor
    · intro hx
      have hmx := C.subset M hx
      refine ⟨hmx, ?_⟩
      by_contra bad
      exact exclude x bad y hy (hc (least M hm x hmx y hmy) (contains x y).1 hx)
    · exact fun hx => hc (Set.subset_univ M) hx.1 (best hx.2)

/-- For unrestricted menus, the smallest menu containing two acts is their pair. -/
theorem agrees_iff_pairs (hc : C.Contracts) (P : Set X) :
    C.AgreesWhereFeasible P Set.univ ↔
      P ⊆ C.choose Set.univ ∧ ∀ x ∉ P, ∀ y ∈ P, ¬ C.survives x y :=
  agrees_iff_smallest hc P Set.univ (Set.mem_univ _) (fun x y => {x, y})
    (fun _ _ => Set.mem_univ _) (by simp) (fun _ _ _ hx _ hy => Set.pair_subset hx hy)

end Guidance

namespace Ranking

/-- Strict preference, including when the preorder leaves other pairs incomparable. -/
def Strict (R : Ranking X) (x y : X) : Prop := R.ge x y ∧ ¬ R.ge y x

theorem Strict.trans {R : Ranking X} {x y z : X} (h : R.Strict x y) (k : R.Strict y z) :
    R.Strict x z :=
  ⟨R.trans h.1 k.1, fun hzx => h.2 (R.trans k.1 hzx)⟩

/-- Add ties on the diagonal of a transitive relation. -/
def ofTransitive (r : X → X → Prop) [IsTrans X r] : Ranking X where
  ge := Relation.ReflGen r
  refl _ := .refl
  trans := IsTrans.trans _ _ _

theorem strict_ofTransitive {r : X → X → Prop} [IsTrans X r]
    (irr : ∀ x, ¬ r x x) (x y : X) :
    (ofTransitive r).Strict x y ↔ r x y := by
  simp only [Strict, ofTransitive, Relation.reflGen_iff]
  grind [isTrans_def]

/-- Acts at least as good as every act on the menu. -/
def greatest (R : Ranking X) : Guidance X :=
  Guidance.pairwise R.ge

/-- A rival at least as good as the chosen act must be tied with it. -/
def maximal (R : Ranking X) : Guidance X :=
  Guidance.pairwise fun x y => R.ge y x → R.ge x y

/-- Prefer acts whose sets of violated live standards are smaller under inclusion. -/
def violations (F : Set N) (P : N → Set X) : Ranking X where
  ge x y := violated F P x ⊆ violated F P y
  refl _ := Set.Subset.rfl
  trans := Set.Subset.trans

/-- Reversing inclusion of the satisfied sets gives exactly the same order. -/
theorem violations_ge_iff (F : Set N) (P : N → Set X) (x y : X) :
    (violations F P).ge x y ↔ {n ∈ F | y ∈ P n} ⊆ {n ∈ F | x ∈ P n} := by
  simp only [violations, violated, Set.subset_def, Set.mem_ofPred_eq]
  grind

/-- One standard per act represents every preorder, including incomparabilities. -/
theorem violations_principal (R : Ranking X) :
    violations Set.univ (fun z => {x | R.ge x z}) = R := by
  ext x y
  rw [violations_ge_iff]
  exact ⟨fun h ↦ (h (a := y) ⟨Set.mem_univ _, R.refl y⟩).2,
    fun hxy _ hz ↦ ⟨hz.1, R.trans hxy hz.2⟩⟩

/-- Minimizing violations agrees with full compliance on every feasible menu. -/
theorem maximal_violations_eq_compliance (F : Set N) (P : N → Set X) (M : Set X)
    (feasible : ((Guidance.compliance F P).choose M).Nonempty) :
    (violations F P).maximal.choose M = (Guidance.compliance F P).choose M := by
  obtain ⟨z, hz, he⟩ := feasible
  have best : ∀ y, (violations F P).ge z y := fun _ ↦ he.subset.trans (Set.empty_subset _)
  ext x
  simp only [maximal, Guidance.pairwise, violations, Guidance.compliance, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ Set.subset_empty_iff.mp ((h z hz (best x)).trans he.subset),
     fun hx _ _ _ ↦ hx.subset.trans (Set.empty_subset _)⟩

end Ranking

namespace Guidance

variable {C : Guidance X}

/-- On pairwise guidance accepting every singleton, greatest-element
representation is equivalent to transitivity of survival against one rival. -/
theorem greatest_iff (hc : C.Contracts) (he : C.Expands) (hs : ∀ x, C.survives x x) :
    (∃ R : Ranking X, R.greatest = C) ↔
      ∀ x y z, C.survives x y → C.survives y z → C.survives x z := by
  constructor
  · rintro ⟨R, h⟩ x y z
    rw [← h]
    simp only [Ranking.greatest, survives_pairwise (r := R.ge) R.refl]
    exact R.trans
  · intro ht
    exact ⟨⟨_, hs, fun {x y z} => ht x y z⟩, (eq_pairwise hc he).symm⟩

theorem not_survives_maximal (R : Ranking X) (x y : X) :
    ¬ R.maximal.survives x y ↔ R.ge y x ∧ ¬ R.ge x y := by
  rw [Ranking.maximal, survives_pairwise (fun _ => id)]
  exact not_imp

/-- For maximal-element choice it is failure of survival that must be
transitive. Its converse is the strict part of the representing ranking. -/
theorem maximal_iff (hc : C.Contracts) (he : C.Expands) (hs : ∀ x, C.survives x x) :
    (∃ R : Ranking X, R.maximal = C) ↔
      ∀ x y z, ¬ C.survives x y → ¬ C.survives y z → ¬ C.survives x z := by
  constructor
  · rintro ⟨R, h⟩ x y z
    rw [← h, not_survives_maximal, not_survives_maximal, not_survives_maximal]
    exact fun hyx hzy ↦ Ranking.Strict.trans hzy hyx
  · intro tr
    let r := fun x y ↦ ¬ C.survives y x
    have : IsTrans X r := ⟨fun _ _ _ h k ↦ tr _ _ _ k h⟩
    have irr (x) : ¬ r x x := fun h ↦ h (hs x)
    let R := Ranking.ofTransitive r
    have comp (x y) : (R.ge y x → R.ge x y) ↔ C.survives x y := by
      rw [← not_iff_not, not_imp]
      exact Ranking.strict_ofTransitive irr y x
    exact ⟨R, (congrArg pairwise (funext fun x ↦ funext fun y ↦ propext (comp x y))).trans
      (eq_pairwise hc he).symm⟩

end Guidance
end Normative
