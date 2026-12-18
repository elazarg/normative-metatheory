module

public import Normative.System
public import Normative.Channel

/-!
# Compliance and alignment

An act complies when it belongs to the target's answer. A rule refines
another if this holds for every choice the rule leaves open. Availability
is a separate requirement. Rankings run from better to worse.
-/

@[expose] public section

namespace Normative

variable {X S I : Type*}

namespace Guidance

/-- Every act permitted by the source is permitted by the target on the same menu. -/
def Refines (C D : Guidance X) : Prop := ∀ M, C.choose M ⊆ D.choose M

variable {C D F : Guidance X}

theorem refines_refl (C : Guidance X) : C.Refines C := fun _ => Set.Subset.rfl

theorem Refines.trans (h : C.Refines D) (k : D.Refines F) : C.Refines F :=
  fun M => (h M).trans (k M)

theorem Refines.antisymm (h : C.Refines D) (k : D.Refines C) : C = D :=
  Guidance.ext (funext fun M => Set.Subset.antisymm (h M) (k M))

/-- When the target leaves a compliant option, the source must leave one too. -/
def PreservesAvailability (C D : Guidance X) : Prop :=
  ∀ M, (D.choose M).Nonempty → (C.choose M).Nonempty

/-- Menu-independent permissions can be compared one act at a time. -/
theorem refines_iff_singletons {P Q : Set X} (hc : ∀ M, C.choose M = M ∩ P)
    (hd : ∀ M, D.choose M = M ∩ Q) :
    C.Refines D ↔ ∀ x, x ∈ C.choose {x} → x ∈ D.choose {x} := by
  refine ⟨fun h x hx ↦ h {x} hx, ?_⟩
  simp only [Refines, hc, hd, Set.mem_inter_iff, Set.mem_singleton_iff, true_and]
  exact fun h _ ↦ Set.inter_subset_inter_right _ (fun x ↦ h x)

/-- For fixed permission sets, checking availability on singletons already
prevents a refinement from removing any permitted act. -/
theorem refines_available_iff {P Q : Set X} (hc : ∀ M, C.choose M = M ∩ P)
    (hd : ∀ M, D.choose M = M ∩ Q) :
    C.Refines D ∧ C.PreservesAvailability D ↔ C = D := by
  constructor
  · rintro ⟨h, ha⟩
    apply h.antisymm
    rw [refines_iff_singletons hd hc]
    intro x hx
    obtain ⟨y, hy⟩ := ha _ ⟨x, hx⟩
    obtain rfl := Set.mem_singleton_iff.mp (C.subset _ hy)
    exact hy
  · rintro rfl
    exact ⟨refines_refl _, fun _ => id⟩

/-- A violation can be witnessed on at most two acts if the source
contracts and the target can be recovered from its pair choices. -/
theorem refines_iff_pairs (hc : C.Contracts) (hd : D.Contracts) (he : D.Expands) :
    C.Refines D ↔ ∀ x y, C.survives x y → D.survives x y := by
  refine ⟨fun h x y hx => h {x, y} hx, ?_⟩
  intro h M x hx
  have hm := C.subset M hx
  refine (mem_iff_survives hd he M x).mpr ⟨hm, fun y hy => h x y ?_⟩
  exact hc (Set.pair_subset hm hy) (Set.mem_insert _ _) hx

/-- If every act passes its own test, refinement is pointwise implication
of the two tests. The target need not accept every singleton. -/
theorem pairwise_refines_iff {r t : X → X → Prop} (hr : ∀ x, r x x) :
    (pairwise r).Refines (pairwise t) ↔ ∀ x y, r x y → t x y :=
  ⟨fun h x y hxy ↦ (h _ ((survives_pairwise hr x y).mpr hxy)).2 y (by simp),
   fun h _ x hx ↦ ⟨hx.1, fun y hy ↦ h x y (hx.2 y hy)⟩⟩

end Guidance

namespace Ranking

/-- The source preserves every strict preference expressed by the target. -/
def Respects (R T : Ranking X) : Prop := ∀ x y, T.Strict x y → R.Strict x y

/-- For maximal choice, extra strict comparisons can only remove acts. -/
theorem maximal_refines_iff (R T : Ranking X) :
    R.maximal.Refines T.maximal ↔ R.Respects T := by
  rw [maximal, maximal, Guidance.pairwise_refines_iff (fun _ ↦ id)]
  rw [Respects, forall_comm]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [← not_imp_not, not_imp, not_imp]; rfl

/-- For greatest choice the required inclusion of weak comparisons
goes in the other direction. -/
theorem greatest_refines_iff (R T : Ranking X) :
    R.greatest.Refines T.greatest ↔ ∀ x y, R.ge x y → T.ge x y :=
  Guidance.pairwise_refines_iff R.refl

/-- On finite nonempty menus maximal choice cannot pass inclusion by silence. -/
theorem maximal_nonempty (R : Ranking X) {M : Set X} (hf : M.Finite) (hm : M.Nonempty) :
    (R.maximal.choose M).Nonempty := by
  rw [← R.violations_principal]
  obtain ⟨x, hx, hmin⟩ :=
    hf.exists_minimalFor (violated Set.univ (fun z => {y | R.ge y z})) M hm
  exact ⟨x, hx, fun _ hy h => hmin hy h⟩

/-- A proxy improvement never strictly worsens the target. -/
def NoReversal (R T : Ranking X) : Prop := ∀ x y, R.Strict x y → ¬ T.Strict y x

theorem Respects.noReversal {R T : Ranking X} (h : R.Respects T) : R.NoReversal T :=
  fun x y hr ht => hr.2 (h y x ht).1

/-- To get refinement, also rule out indecision on target-strict pairs. -/
theorem respects_iff (R T : Ranking X) :
    R.Respects T ↔ R.NoReversal T ∧
      ∀ x y, T.Strict x y → R.Strict x y ∨ R.Strict y x := by
  refine ⟨fun h => ⟨h.noReversal, fun x y ht => .inl (h x y ht)⟩, ?_⟩
  rintro ⟨hn, hc⟩ x y ht
  exact (hc x y ht).resolve_right fun hr => hn y x hr ht

end Ranking

/-- A decision actually taken. The actor determines the type of the menu and act. -/
structure Decision (S : Type*) {A : Type*} (Act : A → Type*) where
  /-- The situation in which the decision was made. -/
  situation : S
  /-- The person making the decision. -/
  actor : A
  /-- The options presented to the actor. -/
  menu : Set (Act actor)
  /-- The option selected. -/
  act : Act actor
  /-- The selected option was available on this menu. -/
  offered : act ∈ menu

namespace System

variable {A E E' N N' : Type*} {Act : A → Type*}

/-- The act complies with the guidance in its situation, whatever the motive. -/
def Complies (k : System S E N Act) (d : Decision S Act) : Prop :=
  d.act ∈ (k.guidance d.situation d.actor).choose d.menu

/-- Sustained compliance at the decisions in scope. The index can range
over stages of a finite or infinite history. -/
def Adheres (k : System S E N Act) {J : Type*} (h : J → Decision S Act) : Prop :=
  ∀ j, k.Complies (h j)

/-- The same decisions can be governed by different standards and powers. -/
def GuidanceAligned (k : System S E N Act) (l : System S E' N' Act) : Prop :=
  ∀ s a, (k.guidance s a).Refines (l.guidance s a)

theorem GuidanceAligned.adheres {k : System S E N Act} {l : System S E' N' Act}
    (ha : k.GuidanceAligned l) {J : Type*} {h : J → Decision S Act} (hk : k.Adheres h) :
    l.Adheres h :=
  fun j => ha _ _ _ (hk j)

/-- The converse uses unrestricted decision records. A restricted set of
histories may omit the very decision witnessing a failure of alignment. -/
theorem guidanceAligned_iff_complies (k : System S E N Act) (l : System S E' N' Act) :
    k.GuidanceAligned l ↔ ∀ d, k.Complies d → l.Complies d := by
  refine ⟨fun ha d h => ha _ _ _ h, ?_⟩
  intro h s a M x hx
  exact h ⟨s, a, M, x, (k.guidance s a).subset M hx⟩ hx

/-- At every common decision, compliance with k entails compliance with l
precisely when k preserves l's strict comparisons, under maximal choice. -/
theorem guidanceAligned_iff {k : System S E N Act} {l : System S E' N' Act}
    (hk : ∀ s a, k.guidance s a = (k.value s a).maximal)
    (hl : ∀ s a, l.guidance s a = (l.value s a).maximal) :
    k.GuidanceAligned l ↔ ∀ s a, (k.value s a).Respects (l.value s a) := by
  simp only [GuidanceAligned, hk, hl, Ranking.maximal_refines_iff]

end System

namespace Channel

/-- When a compliant policy exists, inclusion of feasible policies tests
exactly inclusion of the common responses at each report. -/
theorem policy_inclusion_iff (K : Channel S I) (L T : S → Set X) (hw : K.Works L) :
    (∀ π, K.Succeeds L π → K.Succeeds T π) ↔
      ∀ i x, (∀ s ∈ K.cell i, x ∈ L s) → ∀ s ∈ K.cell i, x ∈ T s := by
  constructor
  · intro h i x hx
    obtain ⟨π, rfl, hπ⟩ := (K.some_response_iff L i x).mpr ⟨hw, hx⟩
    exact h π hπ i
  · exact fun h π hπ i => h i (π i) (hπ i)

end Channel
end Normative
