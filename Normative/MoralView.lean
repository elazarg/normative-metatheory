module

public import Normative.Origins

/-!
# Moral impact with restricted inputs

Fix the legal history, including recognition. A moral assessment can
depend only on the indicated view. Legal presence forces moral presence.
When a designated act counts yet leaves a legal duty absent, moral
presence afterwards implies moral presence before the act.
-/

@[expose] public section

namespace Normative.History

open Set

variable {N E A I : Type*} {X : A → Type*}
  {k : System (List E) E N X} {D : Set N} {J : Set E}

/-- Least closure on (view, duty) pairs. Different occurrences of the
same view share all their conclusions. -/
inductive Required (D : Set N) (J : Set E) (k : System (List E) E N X)
    (u : List E → I) : I → N → Prop where
  /-- A live duty requires moral support at the corresponding view. -/
  | live {w n} : n ∈ k.force w → n ∈ D → Required D J k u (u w) n
  /-- Propagate required support to the view before a qualifying event. -/
  | back {w e n} : n ∈ D → e ∈ J → e :: w ∈ k.recognized w e →
      n ∉ k.force (e :: w) → Required D J k u (u (e :: w)) n → Required D J k u (u w) n

theorem impact_view_iff (frame : k.possible = tree) (D : Set N) (J : Set E) (u : List E → I) :
    (∃ m, Impact D J k m ∧ Function.FactorsThrough m.force u) ↔
      Pedigree D J k ∧
      (∀ w e n, n ∈ D → n ∈ k.force (e :: w) → n ∉ k.force w → ¬ Required D J k u (u w) n) ∧
      (∀ w e n, n ∈ D → n ∈ k.force w → n ∉ k.force (e :: w) →
        ¬ Required D J k u (u (e :: w)) n) := by
  constructor
  · rintro ⟨m, hm, view⟩
    obtain ⟨ped, h⟩ := (impact_iff_supports frame hm.1).mp hm
    have bound {i n} (r : Required D J k u i n) : ∀ w, u w = i → n ∈ m.force w := by
      induction r with
      | live hn hd =>
        intro t he
        rw [view he]
        exact h.live _ ⟨hn, hd⟩
      | back hd hj hr absent _ ih =>
        intro t he
        rw [view he]
        exact h.back _ _ _ hd hj hr absent (ih _ rfl)
    exact ⟨ped, fun w e n hd hn old r => h.prior w e n hd hn old (bound r _ rfl),
      fun w e n hd old gone r => h.ends w e n hd old gone (bound r _ rfl)⟩
  · rintro ⟨ped, prior, ends⟩
    let M := fun w ↦ {n | Required D J k u (u w) n}
    have support : Supports D J k M :=
      ⟨fun _ _ h ↦ .live h.1 h.2, prior, ends, fun _ _ _ hd hj hr hn h ↦ .back hd hj hr hn h⟩
    obtain ⟨m, hm, eq⟩ := (exists_impact_force_iff frame M).mpr ⟨ped, support⟩
    refine ⟨m, hm, ?_⟩
    rw [eq]
    exact fun _ _ he ↦ by simp only [M, he]

end Normative.History
