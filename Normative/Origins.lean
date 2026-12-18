module

public import Normative.System

/-! Chapter 1. Source restrictions and the projection of moral impact.
In a history list the newest event comes first. -/

@[expose] public section

namespace Normative
open Function Set

variable {S N I E A : Type*}

/-- The intersection of the moral bounds at situations with equal sources. -/
def permittedBySources (u : S → I) (M : S → Set N) (s : S) : Set N :=
  {n | ∀ t, u t = u s → n ∈ M t}

theorem greatest_source_bound (u : S → I) (M : S → Set N) :
    IsGreatest {L : S → Set N | FactorsThrough L u ∧ L ≤ M} (permittedBySources u M) := by
  refine ⟨⟨?_, fun s _ h ↦ h s rfl⟩, ?_⟩
  · intro s t he
    simp only [permittedBySources, he]
  · rintro L ⟨h, le⟩ s n hn t e
    exact le t (h e ▸ hn)

/-- A practice can be subject to a hidden test of acceptance on a given
view exactly when force respects practice and endorsement carries across
equal views wherever the standard is practiced. -/
theorem hidden_attitude_iff (u : S → I) (P V : S → Set N) :
    (∃ J : I → Set N, ∀ s, V s = P s ∩ J (u s)) ↔
      V ≤ P ∧ ∀ s t, u s = u t → V s ∩ P t ⊆ V t := by
  constructor
  · rintro ⟨J,h⟩
    constructor
    · intro s
      rw [h]
      exact inter_subset_left
    · intro s t e
      rw [h, h, e]
      exact fun _ a ↦ ⟨a.2, a.1.2⟩
  · rintro ⟨bound, share⟩
    refine ⟨fun i ↦ {n | ∃ s, u s = i ∧ n ∈ V s}, fun t ↦ ?_⟩
    ext n
    exact ⟨fun hn ↦ ⟨bound t hn, t, rfl, hn⟩,
      fun ⟨hp, s, e, hn⟩ ↦ share s t e ⟨hn, hp⟩⟩

namespace History

variable {X : A → Type*}

/-- The full tree. Restricting the alphabet to actual occurrences is a
substantive choice of frame. -/
def tree : Frame (List E) E := fun w e ↦ {e :: w}

/-- A designated, recognized act seeds a new moral duty. An old seed lasts
only while that same duty remains morally live. -/
def produced (k : System (List E) E N X) (J : Set E) (M : List E → Set N) :
    List E → Set N
  | [] => ∅
  | e :: w => {n | n ∈ M (e :: w) ∧
      (n ∈ produced k J M w ∨ (e ∈ J ∧ e :: w ∈ k.recognized w e ∧ n ∉ M w))}

/-- Compare only the indicated duties. A founding power can lie outside D. -/
def Impact (D : Set N) (J : Set E) (k m : System (List E) E N X) : Prop :=
  m.possible = tree ∧ ∀ w, k.force w ∩ D = produced k J m.force w ∩ D

/-- No duty in scope is present at the root, and each new one arises through an event in `J`. -/
def Pedigree (D : Set N) (J : Set E) (k : System (List E) E N X) : Prop :=
  k.force [] ∩ D = ∅ ∧ ∀ w e n, n ∈ D → n ∈ k.force (e :: w) → n ∉ k.force w → e ∈ J

variable {D : Set N} {J : Set E} {k m : System (List E) E N X}

theorem Impact.bound (h : Impact D J k m) (w : List E) : k.force w ∩ D ⊆ m.force w := by
  rw [h.2 w]
  cases w with
  | nil => exact fun _ hn ↦ False.elim hn.1
  | cons => exact fun _ hn ↦ hn.1.1

/-- At the next step a moral duty either continues an existing institutional
duty or originates in a recognized event. -/
theorem Impact.mem_cons_iff (h : Impact D J k m) (w : List E) (e : E) {n : N} (hd : n ∈ D) :
    n ∈ k.force (e :: w) ↔ n ∈ m.force (e :: w) ∧
      (n ∈ k.force w ∨ (e ∈ J ∧ e :: w ∈ k.recognized w e ∧ n ∉ m.force w)) := by
  have eq (u) := Set.ext_iff.mp (h.2 u) n
  simp only [mem_inter_iff, hd, and_true] at eq
  rw [eq, eq w]
  rfl

theorem Impact.pedigree (h : Impact D J k m) : Pedigree D J k := by
  refine ⟨by rw [h.2]; simp [produced], ?_⟩
  intro w e n hd hn fresh
  exact (((h.mem_cons_iff w e hd).mp hn).2.resolve_left fresh).1

/-- The local constraints imposed on a candidate table of moral duties. -/
structure Supports (D : Set N) (J : Set E) (k : System (List E) E N X)
    (M : List E → Set N) : Prop where
  /-- Every live institutional duty in scope is morally binding. -/
  live : ∀ w, k.force w ∩ D ⊆ M w
  /-- A newly imposed duty was absent from the preceding moral stock. -/
  prior : ∀ w e n, n ∈ D → n ∈ k.force (e :: w) → n ∉ k.force w → n ∉ M w
  /-- A duty that lapses must also leave the moral stock. -/
  ends : ∀ w e n, n ∈ D → n ∈ k.force w → n ∉ k.force (e :: w) → n ∉ M (e :: w)
  /-- A later moral duty absent from the institution must already have held. -/
  back : ∀ w e n, n ∈ D → e ∈ J → e :: w ∈ k.recognized w e →
    n ∉ k.force (e :: w) → n ∈ M (e :: w) → n ∈ M w

theorem impact_iff_supports {k m : System (List E) E N X} {D : Set N} {J : Set E}
    (frame : k.possible = tree) (mf : m.possible = tree) :
    Impact D J k m ↔ Pedigree D J k ∧ Supports D J k m.force := by
  constructor
  · intro h
    refine ⟨h.pedigree, h.bound, ?_, ?_, ?_⟩
    · intro w e n hd hn old
      exact (((h.mem_cons_iff w e hd).mp hn).2.resolve_left old).2.2
    · intro w e n hd old gone hn
      exact gone ((h.mem_cons_iff w e hd).mpr ⟨hn, .inl old⟩)
    · intro w e n hd hj hr absent hn
      by_contra fresh
      exact absent ((h.mem_cons_iff w e hd).mpr ⟨hn, .inr ⟨hj, hr, fresh⟩⟩)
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

/-- A prescribed table of moral duties can be realized exactly when it
satisfies the local constraints and the institutional duties have a pedigree. -/
theorem exists_impact_force_iff (frame : k.possible = tree) (M : List E → Set N) :
    (∃ m, Impact D J k m ∧ m.force = M) ↔ Pedigree D J k ∧ Supports D J k M := by
  constructor
  · rintro ⟨m, h, rfl⟩
    exact (impact_iff_supports frame h.1).mp h
  · intro h
    let m : System (List E) E N X :=
      { toDynamics := Dynamics.mark tree (fun _ _ _ ↦ True)
        force := M
        conduct := k.conduct
        inertia := fun _ _ _ h ↦ (h.2 trivial).elim }
    have mf : m.possible = tree := Dynamics.possible_mark _ _
    exact ⟨m, (impact_iff_supports frame mf).mpr h, rfl⟩

/-- Forgetting an unrestricted moral system leaves precisely a test on origins. -/
theorem hidden_impact_iff (frame : k.possible = tree) (D : Set N) (J : Set E) :
    (∃ m, Impact D J k m) ↔ Pedigree D J k := by
  refine ⟨fun ⟨_,h⟩ ↦ h.pedigree, ?_⟩
  intro ped
  have support : Supports D J k (fun w ↦ k.force w ∩ D) :=
    ⟨fun _ ↦ Subset.rfl, fun _ _ _ _ _ old h ↦ old h.1,
      fun _ _ _ _ _ gone h ↦ gone h.1, fun _ _ _ _ _ _ absent h ↦ (absent h.1).elim⟩
  obtain ⟨m, hm, _⟩ := (exists_impact_force_iff frame _).mpr ⟨ped, support⟩
  exact ⟨m, hm⟩

/-- If recognition always requires a live grant, applying impact even to
founding grants makes every recognized act impossible. -/
theorem Impact.no_bootstrap (h : Impact univ J k m)
    (needs : ∀ w e t, t ∈ k.recognized w e → (k.force w).Nonempty) :
    ∀ w e, k.recognized w e = ∅ := by
  have empty : ∀ w, k.force w = ∅ := by
    intro w
    induction w with
    | nil => simpa using h.pedigree.1
    | cons e w ih =>
      apply Set.eq_empty_of_forall_notMem
      intro n hn
      rcases ((h.mem_cons_iff w e (mem_univ n)).mp hn).2 with old | seed
      · exact ih.subset old
      · exact (needs w e _ seed.2.1).ne_empty ih
  exact fun w e ↦ Set.eq_empty_of_forall_notMem fun t ht ↦ (needs w e t ht).ne_empty (empty w)

end History
end Normative
