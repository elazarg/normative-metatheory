module

public import Normative.MoralView

/-! Moral force requires both practice at the particular history and
endorsement shared across all histories giving the same view. -/

@[expose] public section

namespace Normative.History
open Set

variable {N E A I Y : Type*} {X : A → Type*}
  {k : System (List E) E N X} {D : Set N} {J : Set E}
  {u : List E → I} {v : List E → Y} {P : List E → Set N}

/-- Endorsement propagates through a backward implication only when
the duty is practiced at the later history. -/
inductive Endorsed (D : Set N) (J : Set E) (k : System (List E) E N X)
    (u : List E → I) (P : List E → Set N) : I → N → Prop where
  | live {w n} : n ∈ k.force w → n ∈ D → Endorsed D J k u P (u w) n
  | back {w e n} : n ∈ D → e ∈ J → e :: w ∈ k.recognized w e →
      n ∉ k.force (e :: w) → n ∈ P (e :: w) →
      Endorsed D J k u P (u (e :: w)) n → Endorsed D J k u P (u w) n

def Compatible (D : Set N) (J : Set E) (k : System (List E) E N X)
    (u : List E → I) (P : List E → Set N) (a : I → Set N) : Prop :=
  ∃ m, Impact D J k m ∧ ∀ w, m.force w = P w ∩ a (u w)

def leastEndorsement (D : Set N) (J : Set E) (k : System (List E) E N X)
    (u : List E → I) (P : List E → Set N) : I → Set N :=
  fun i ↦ {n | Endorsed D J k u P i n}

theorem endorsement_le (frame : k.possible = tree) {a : I → Set N}
    (ok : Compatible D J k u P a) : leastEndorsement D J k u P ≤ a := by
  obtain ⟨m, impact, eq⟩ := ok
  have h := ((impact_iff_supports frame impact.1).mp impact).2
  intro i n hn
  change Endorsed D J k u P i n at hn
  induction hn with
  | @live w n mem hd =>
    have yes := h.live w (show n ∈ k.force w ∩ D from ⟨mem, hd⟩)
    rw [eq] at yes
    exact yes.2
  | @back w e n hd hj hr absent practiced _ ih =>
    have yes := h.back w e n hd hj hr absent (by rw [eq]; exact ⟨practiced, ih⟩)
    rw [eq] at yes
    exact yes.2

theorem compatible_of_supports (frame : k.possible = tree) {a : I → Set N}
    (h : Pedigree D J k ∧ Supports D J k (fun w ↦ P w ∩ a (u w))) :
    Compatible D J k u P a := by
  let m : System (List E) E N X :=
    { toDynamics := Dynamics.mark tree (fun _ _ _ ↦ True)
      force := fun w ↦ P w ∩ a (u w)
      conduct := k.conduct
      inertia := fun _ _ _ h ↦ (h.2 trivial).elim }
  have mf : m.possible = tree := Dynamics.possible_mark _ _
  exact ⟨m, (impact_iff_supports frame mf).mpr h, fun _ ↦ rfl⟩

/-- Check the least endorsement against all four local constraints.
An implication to a history without practice can never be satisfied
when its premise holds, regardless of endorsement there. -/
theorem practice_impact_iff (frame : k.possible = tree) (D : Set N) (J : Set E)
    (u : List E → I) (P : List E → Set N) :
    (∃ a, Compatible D J k u P a) ↔ Pedigree D J k ∧
      Supports D J k (fun w ↦ P w ∩ leastEndorsement D J k u P (u w)) := by
  constructor
  · rintro ⟨a, ok⟩
    have le := endorsement_le frame ok
    obtain ⟨m, impact, eq⟩ := ok
    obtain ⟨ped, h⟩ := (impact_iff_supports frame impact.1).mp impact
    have sub (w) : P w ∩ leastEndorsement D J k u P (u w) ⊆ m.force w := by
      rw [eq]
      exact inter_subset_inter_right _ (le _)
    refine ⟨ped, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro w n hn
      have yes := h.live w hn
      rw [eq] at yes
      exact ⟨yes.1, Endorsed.live hn.1 hn.2⟩
    · exact fun w e n hd hn old r ↦ h.prior w e n hd hn old (sub _ r)
    · exact fun w e n hd old gone r ↦ h.ends w e n hd old gone (sub _ r)
    · intro w e n hd hj hr absent r
      have yes := h.back w e n hd hj hr absent (sub _ r)
      rw [eq] at yes
      exact ⟨yes.1, Endorsed.back hd hj hr absent r.1 r.2⟩
  · intro h
    exact ⟨_, compatible_of_supports frame h⟩

theorem least_compatible (frame : k.possible = tree) (h : ∃ a, Compatible D J k u P a) :
    IsLeast {a | Compatible D J k u P a} (leastEndorsement D J k u P) := by
  exact ⟨compatible_of_supports frame ((practice_impact_iff frame D J u P).mp h),
    fun _ ha ↦ endorsement_le frame ha⟩

theorem refine_practice (refine : Function.FactorsThrough u v)
    (h : ∃ a, Compatible D J k u P a) : ∃ a, Compatible D J k v P a := by
  obtain ⟨a, m, impact, eq⟩ := h
  have share := (hidden_attitude_iff u P m.force).mp ⟨a, eq⟩
  obtain ⟨b, hb⟩ := (hidden_attitude_iff v P m.force).mpr
    ⟨share.1, fun s t he ↦ share.2 s t (refine he)⟩
  exact ⟨b, m, impact, hb⟩

end Normative.History
