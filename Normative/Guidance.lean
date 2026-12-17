module

public import Mathlib.Data.Set.Lattice.Bounded

/-! Value and choice on a single actor's menus, with no finiteness assumption. -/

@[expose] public section

namespace Normative

/-- A menu may have no permissible option. -/
@[ext] structure Guidance (X : Type*) where
  choose : Set X → Set X
  subset : ∀ M, choose M ⊆ M

/-- A preorder with `ge x y` read as “x is at least as good as y”. -/
@[ext] structure Ranking (X : Type*) where
  ge : X → X → Prop
  refl (x : X) : ge x x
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
  apply Guidance.ext
  funext M
  apply Set.ext
  intro x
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

end Guidance

namespace Ranking

def greatest (R : Ranking X) : Guidance X :=
  Guidance.pairwise R.ge

/-- A rival at least as good as the chosen act must be tied with it. -/
def maximal (R : Ranking X) : Guidance X :=
  Guidance.pairwise fun x y => R.ge y x → R.ge x y

def violations (F : Set N) (P : N → Set X) : Ranking X where
  ge x y := violated F P x ⊆ violated F P y
  refl _ := Set.Subset.rfl
  trans := Set.Subset.trans

/-- Reversing inclusion of the satisfied sets gives exactly the same order. -/
theorem violations_ge_iff (F : Set N) (P : N → Set X) (x y : X) :
    (violations F P).ge x y ↔ {n ∈ F | y ∈ P n} ⊆ {n ∈ F | x ∈ P n} := by
  constructor
  · rintro h n ⟨hn, hy⟩
    exact ⟨hn, Classical.byContradiction fun hx ↦ (h (a := n) ⟨hn, hx⟩).2 hy⟩
  · rintro h n ⟨hn, hx⟩
    exact ⟨hn, fun hy ↦ hx (h (a := n) ⟨hn, hy⟩).2⟩

/-- One standard per act represents every preorder, including incomparabilities. -/
theorem violations_principal (R : Ranking X) :
    violations Set.univ (fun z => {x | R.ge x z}) = R := by
  apply Ranking.ext
  funext x y
  apply propext
  rw [violations_ge_iff]
  exact ⟨fun h ↦ (h (a := y) ⟨Set.mem_univ _, R.refl y⟩).2,
    fun hxy _ hz ↦ ⟨hz.1, R.trans hxy hz.2⟩⟩

/-- Minimizing violations agrees with full compliance on every feasible menu. -/
theorem maximal_violations_eq_compliance (F : Set N) (P : N → Set X) (M : Set X)
    (feasible : ((Guidance.compliance F P).choose M).Nonempty) :
    (violations F P).maximal.choose M = (Guidance.compliance F P).choose M := by
  obtain ⟨z, hz, he⟩ := feasible
  have best {x : X} (hx : violated F P x = ∅) (y : X) : (violations F P).ge x y := by
    change violated F P x ⊆ violated F P y
    rw [hx]
    exact Set.empty_subset _
  apply Set.ext
  intro x
  constructor
  · rintro ⟨hx, h⟩
    have hsub : violated F P x ⊆ violated F P z := h z hz (best he x)
    rw [he] at hsub
    exact ⟨hx, Set.subset_empty_iff.mp hsub⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y _ _ => best h y⟩

end Ranking
end Normative
