module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-! Chapter 3, at a fixed record. A release profile lists the acts that can
remove a claim. A test releases by any chosen set of acts, then asks whether
the available units cover the surviving demand under exclusive credit. -/

@[expose] public section

namespace Normative.Release

open Finset

variable {E M C D : Type*}

/-- Sum the coefficients indexed by subsets of the argument. -/
def cumulative [AddCommMonoid M] (f : Finset E → M) (S : Finset E) : M :=
  ∑ L ∈ S.powerset, f L

/-- Equal sums on all lower intervals force equal coefficients. Only
cancellation is needed, so the result applies to natural demands directly. -/
theorem cumulative_injective [AddCancelCommMonoid M] :
    Function.Injective (cumulative (E := E) (M := M)) := by
  classical
  intro f g h
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hs : ∑ L ∈ S.ssubsets, f L = ∑ L ∈ S.ssubsets, g L :=
      sum_congr rfl fun L hL => ih L (mem_ssubsets.mp hL)
    apply add_left_cancel (a := ∑ L ∈ S.ssubsets, f L)
    calc
      _ = cumulative f S := sum_erase_add _ f (mem_powerset_self S)
      _ = cumulative g S := congrFun h S
      _ = _ := by rw [hs]; exact (sum_erase_add _ g (mem_powerset_self S)).symm

/-- Claims may share a release profile and need not have the same demand. -/
structure Account (C E : Type*) where
  /-- Claims present before any releases. -/
  live : Finset C
  /-- Acts that release each claim. -/
  profile : C → Finset E
  /-- Number of units consumed by each claim. -/
  demand : C → ℕ

variable [DecidableEq E] (a : Account C E) (b : Account D E)

/-- Total demand with release profile exactly L. -/
def grouped (L : Finset E) : ℕ :=
  ∑ c ∈ a.live with a.profile c = L, a.demand c

/-- Units needed after exercising W. -/
def remaining (W : Finset E) : ℕ :=
  ∑ c ∈ a.live with Disjoint (a.profile c) W, a.demand c

/-- Each outstanding unit of demand gets its own delivery unit. All units
are eligible, and unused units need no assignment. -/
abbrev Allocation (W : Finset E) (budget : ℕ) :=
  (Σ c : ↥(a.live.filter fun c ↦ Disjoint (a.profile c) W), Fin (a.demand c)) ↪ Fin budget

theorem allocation_iff (W : Finset E) (budget : ℕ) :
    Nonempty (Allocation a W budget) ↔ remaining a W ≤ budget := by
  rw [Allocation, Function.Embedding.nonempty_iff_card_le, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_coe_sort, remaining]

/-- Any finite set covering the live profiles suffices as the universe of releases. -/
theorem remaining_eq_sdiff {U : Finset E} (hu : a.live.biUnion a.profile ⊆ U) (W : Finset E) :
    remaining a W = cumulative (grouped a) (U \ W) := by
  unfold cumulative grouped remaining
  rw [sum_fiberwise_eq_sum_filter]
  refine congrArg (fun s ↦ ∑ c ∈ s, a.demand c) (filter_congr fun c hc ↦ ?_)
  have sub := (subset_biUnion_of_mem a.profile hc).trans hu
  rw [mem_powerset]
  exact (le_sdiff.trans (and_iff_right sub)).symm

theorem remaining_eq [Fintype E] (W : Finset E) :
    remaining a W = cumulative (grouped a) Wᶜ := by
  rw [compl_eq_univ_sdiff]
  exact remaining_eq_sdiff a (subset_univ _) W

/-- The two accounts may use different claim identities and the type of acts may be infinite. -/
theorem remaining_eq_iff : remaining a = remaining b ↔ grouped a = grouped b := by
  let U := a.live.biUnion a.profile ∪ b.live.biUnion b.profile
  have ha : a.live.biUnion a.profile ⊆ U := subset_union_left
  have hb : b.live.biUnion b.profile ⊆ U := subset_union_right
  constructor
  · intro h
    apply cumulative_injective
    funext S
    have hS := congrFun h ((U ∪ S) \ S)
    rwa [remaining_eq_sdiff a (ha.trans subset_union_left),
      remaining_eq_sdiff b (hb.trans subset_union_left),
      Finset.sdiff_sdiff_self_left, inter_eq_right.mpr subset_union_right] at hS
  · intro h
    funext W
    rw [remaining_eq_sdiff a ha, remaining_eq_sdiff b hb, h]

theorem observations_iff :
    (∀ W n, remaining a W ≤ n ↔ remaining b W ≤ n) ↔ grouped a = grouped b := by
  rw [← remaining_eq_iff]
  exact ⟨fun h ↦ funext fun W ↦ eq_of_forall_ge_iff (h W), fun h W n ↦ by rw [h]⟩

/-- Each live claim consumes one unit. -/
def units (profile : C → Finset E) (live : Finset C) : Account C E :=
  ⟨live, profile, fun _ => 1⟩

/-- For known profiles and unit demands, all live stocks are identifiable
exactly when every pair of distinct claims can be separated by a release. -/
theorem units_injective_iff (profile : C → Finset E) :
    Function.Injective (fun live => remaining (units profile live)) ↔
      Function.Injective profile := by
  classical
  constructor
  · intro h c d he
    have hs : ({c} : Finset C) = {d} := by
      apply h
      funext W
      dsimp only [remaining, units]
      rw [sum_filter, sum_filter, sum_singleton, sum_singleton]
      simp [he]
    simpa using hs
  · intro h s t hs
    have hg := (remaining_eq_iff (units profile s) (units profile t)).mp hs
    ext c
    have hc := congrFun hg (profile c)
    have hp := congrArg (fun n => 0 < n) hc
    simpa [grouped, units, card_pos, Finset.Nonempty, h.eq_iff] using hp

end Normative.Release
