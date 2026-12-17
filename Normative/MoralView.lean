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
  {k m : System (List E) E N X} {D : Set N} {J : Set E}

/-- The local constraints imposed on a candidate table of moral duties. -/
structure Supports (D : Set N) (J : Set E) (k : System (List E) E N X)
    (M : List E → Set N) : Prop where
  live : ∀ w, k.force w ∩ D ⊆ M w
  prior : ∀ w e n, n ∈ D → n ∈ k.force (e :: w) → n ∉ k.force w → n ∉ M w
  ends : ∀ w e n, n ∈ D → n ∈ k.force w → n ∉ k.force (e :: w) → n ∉ M (e :: w)
  back : ∀ w e n, n ∈ D → e ∈ J → e :: w ∈ k.recognized w e →
    n ∉ k.force (e :: w) → n ∈ M (e :: w) → n ∈ M w

theorem impact_iff_supports (frame : k.possible = tree) (mf : m.possible = tree) :
    Impact D J k m ↔ Pedigree D J k ∧ Supports D J k m.force := by
  constructor
  · intro h
    have step (w e n) (hd : n ∈ D) : n ∈ k.force (e :: w) ↔
        n ∈ m.force (e :: w) ∧ (n ∈ k.force w ∨
        (e ∈ J ∧ e :: w ∈ k.recognized w e ∧ n ∉ m.force w)) := by
      have eq (u) := Set.ext_iff.mp (h.2 u) n
      simp only [mem_inter_iff, hd, and_true] at eq
      rw [eq, eq w]
      rfl
    refine ⟨h.pedigree, h.bound, ?_, ?_, ?_⟩
    · intro w e n hd hn old
      exact (((step w e n hd).mp hn).2.resolve_left old).2.2
    · intro w e n hd old gone hn
      exact gone ((step w e n hd).mpr ⟨hn, .inl old⟩)
    · intro w e n hd hj hr absent hn
      by_contra fresh
      exact absent ((step w e n hd).mpr ⟨hn, .inr ⟨hj, hr, fresh⟩⟩)
  · rintro ⟨⟨root, adds⟩, h⟩
    refine ⟨mf, fun w => ?_⟩
    induction w with
    | nil => simp [root, produced]
    | cons e w ih =>
      ext n
      by_cases hd : n ∈ D
      · have eq := Set.ext_iff.mp ih n
        simp only [mem_inter_iff, hd, and_true] at eq ⊢
        simp only [produced, mem_ofPred_eq, ← eq]
        constructor
        · intro hn
          refine ⟨h.live _ ⟨hn, hd⟩, ?_⟩
          by_cases old : n ∈ k.force w
          · exact .inl old
          have edge : e :: w ∈ k.possible w e := by rw [frame]; exact rfl
          exact .inr ⟨adds w e n hd hn old,
            k.recognized_of_change edge (fun he => old (he ▸ hn)), h.prior w e n hd hn old⟩
        · rintro ⟨hn, old | ⟨hj, hr, fresh⟩⟩
          · by_contra gone
            exact h.ends w e n hd old gone hn
          · by_contra absent
            exact fresh (h.back w e n hd hj hr absent hn)
      · simp [hd]

/-- Least closure on (view, duty) pairs. Different occurrences of the
same view share all their conclusions. -/
inductive Required (D : Set N) (J : Set E) (k : System (List E) E N X)
    (u : List E → I) : I → N → Prop where
  | live {w n} : n ∈ k.force w → n ∈ D → Required D J k u (u w) n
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
    let m : System (List E) E N X :=
      { toDynamics := Dynamics.mark tree (fun _ _ _ => True)
        force := fun w => {n | Required D J k u (u w) n}
        conduct := k.conduct
        inertia := fun _ _ _ h => (h.2 trivial).elim }
    have mf : m.possible = tree := Dynamics.possible_mark _ _
    refine ⟨m, (impact_iff_supports frame mf).mpr ⟨ped, ?_⟩, ?_⟩
    · exact ⟨fun _ _ h => .live h.1 h.2, prior, ends,
        fun _ _ _ hd hj hr absent hn => .back hd hj hr absent hn⟩
    · intro s t he
      simp only [m, he]

end Normative.History
