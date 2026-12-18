module

public import Normative.System

/-! One way to generate a system. The same stock supplies reasons,
mandatory constraints and grants of power. What restrictions survive
if the stock and all its meanings are hidden? For partial observations
under fixed meanings see `Normative.Explanation`. -/

@[expose] public section

namespace Normative
open Set

variable {A : Type*}

/-- Fix the meaning and mandatory status of every candidate standard,
the grants that would authorize each step, and any stock implications. -/
structure Scheme (S E N : Type*) (X : A → Type*) where
  /-- Possible occurrences before testing their recognition. -/
  frame : Frame S E
  /-- Acts satisfying each standard at a given situation for a given actor. -/
  meets : S → ∀ a, N → Set (X a)
  /-- Standards whose violations preclude permission when live. -/
  mandatory : S → Set N
  /-- Standards that individually authorize the occurrence when live. -/
  grants : S → E → S → Set N
  /-- Implications between live standards, possibly across situations. -/
  requires : S → N → S → N → Prop := fun _ _ _ _ ↦ False

variable {S E N : Type*} {X : A → Type*}

namespace Scheme

variable (c : Scheme S E N X)

/-- The force map respects every stock implication. -/
def closed (V : S → Set N) : Prop :=
  ∀ s n t m, c.requires s n t m → n ∈ V s → m ∈ V t

/-- All live standards enter the ranking, the mandatory ones constrain
permission, and any one live grant can authorize a possible occurrence. -/
def kind : Kind S N X S (Set N) where
  stocks := {V | c.closed V}
  respond := fun (s, F) a ↦
    (Ranking.violations F (c.meets s a),
     Guidance.compliance (F ∩ c.mandatory s) (c.meets s a))
  gate := fun (G, F) ↦ (F ∩ G).Nonempty

/-- Systems satisfying the scheme on its specified frame. -/
def models := c.kind.models c.frame id c.grants

theorem byUpperSet {c : Scheme S E N X} {k : System S E N X}
    (hk : k ∈ c.models) (s : S) (a : A) :
    (k.conduct s a).2.ByUpperSet (k.conduct s a).1 := by
  rw [hk.2.1]
  refine ⟨{x | ∀ n ∈ k.force s ∩ c.mandatory s, x ∈ c.meets s a n}, ?_, ?_⟩
  · intro x y hxy hy n hn
    have sub := (Ranking.violations_ge_iff (k.force s) (c.meets s a) x y).mp hxy
    exact (sub (a := n) ⟨hn.1, hy n hn⟩).2
  · exact fun _ ↦ Set.ext fun _ ↦ Guidance.mem_compliance_iff

universe u v

/-- One standard per actor and act, and one grant. The whole stock
can stay in force because contents, mandatory status and eligibility
for the grant may depend on the situation. -/
theorem realize_constant {A : Type u} {X : A → Type v} (D : Dynamics S E) (p : S → Conduct X)
    (h : ∀ s a, (p s a).2.ByUpperSet (p s a).1) :
    ∃ (c : Scheme S E (Option (Σ a, X a)) X) (k : System S E (Option (Σ a, X a)) X),
      k ∈ c.models ∧ k.toDynamics = D ∧ k.conduct = p ∧ k.force = fun _ ↦ univ := by
  let Q := fun s a ↦ (h s a).choose
  -- An act x violates the standard indexed by (a,z) exactly when z ≥ x.
  -- The additional grant has no conduct requirements.
  let c : Scheme S E (Option (Σ a, X a)) X :=
    { frame := D.possible
      meets := fun s a n ↦ {x | ∀ z, n = some ⟨a, z⟩ → ¬ (p s a).1.ge z x}
      mandatory := fun s ↦ {n | n.elim False fun i ↦ i.2 ∉ Q s i.1}
      grants := fun s e t ↦ {n | n = none ∧ t ∈ D.recognized s e} }
  let k : System S E (Option (Σ a, X a)) X := ⟨D, fun _ ↦ univ, p, fun _ _ _ _ ↦ rfl⟩
  refine ⟨c, k, ⟨fun _ _ _ _ _ _ ↦ mem_univ _, ?_, ?_⟩, rfl, rfl, rfl⟩
  · funext s a
    apply Prod.ext
    · apply Ranking.ext
      funext x y
      apply propext
      change (p s a).1.ge x y ↔ (Ranking.violations univ (c.meets s a)).ge x y
      rw [Ranking.violations_ge_iff]
      constructor
      · rintro hxy n ⟨hn, hy⟩
        exact ⟨hn, fun z eq hz ↦ hy z eq ((p s a).1.trans hz hxy)⟩
      · intro sub
        by_contra hxy
        have hy : y ∈ c.meets s a (some ⟨a, x⟩) := by simp [c, hxy]
        exact (sub (a := some ⟨a, x⟩) ⟨mem_univ _, hy⟩).2 x rfl ((p s a).1.refl x)
    · apply Guidance.ext
      funext M
      change (p s a).2.choose M =
        (Guidance.compliance (univ ∩ c.mandatory s) (c.meets s a)).choose M
      rw [(h s a).choose_spec.2]
      ext x
      rw [Guidance.mem_compliance_iff, mem_inter_iff]
      apply and_congr_right
      intro _
      constructor
      · rintro hx n hn z rfl hzx
        exact (show z ∉ Q s a from hn.2) ((h s a).choose_spec.1 hzx hx)
      · intro hx
        by_contra out
        exact hx (some ⟨a, x⟩) ⟨mem_univ _, out⟩ x rfl ((p s a).1.refl x)
  · have gate (s e t) : (univ ∩ c.grants s e t).Nonempty ↔ t ∈ D.recognized s e := by
      simp [c, Set.Nonempty]
    change D = Dynamics.mark D.possible (fun s e t ↦ (univ ∩ c.grants s e t).Nonempty)
    apply Dynamics.ext
    · funext s e
      ext t
      simp only [Dynamics.mark, mem_ofPred_eq, gate]
      exact ⟨fun ht ↦ ⟨Or.inl ht, ht⟩, And.right⟩
    · funext s e
      rw [D.rejected_eq]
      ext t
      simp only [Dynamics.mark, mem_ofPred_eq, gate, mem_sdiff]

/-- Hide force and allow the standards, their contents and the grant lists
to be chosen freely. The only restriction on conduct is local, and every
split of the possible steps is attainable, even with constant force. -/
theorem free_iff {A : Type u} {X : A → Type v} (D : Dynamics S E) (p : S → Conduct X) :
    (∃ (N : Type (max u v)) (c : Scheme S E N X) (k : System S E N X),
      k ∈ c.models ∧ k.toDynamics = D ∧ k.conduct = p) ↔
    ∀ s a, (p s a).2.ByUpperSet (p s a).1 := by
  constructor
  · rintro ⟨_, _, k, hk, _, rfl⟩
    exact byUpperSet hk
  · intro h
    obtain ⟨c, k, hk, hd, hp, _⟩ := realize_constant D p h
    exact ⟨_, c, k, hk, hd, hp⟩

end Scheme
end Normative
