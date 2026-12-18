module

public import Normative.Dynamics
public import Normative.Guidance

/-! The four observations and a test for a common rule of generation.
Actors may have different action types. Force can include powers. -/

@[expose] public section

namespace Normative
open Function Set

variable {S E N A I J : Type*}

/-- The two observations at a decision, for every actor. -/
abbrev Conduct (X : A → Type*) := ∀ a, Ranking (X a) × Guidance (X a)

/-- A common description of force, value, guidance and recognition.
Rejection preserves force. The link from force to conduct is left open
so that two theories can give different answers on the same stock. -/
@[ext] structure System (S E N : Type*) (X : A → Type*) extends Dynamics S E where
  /-- Standards in force at each situation. -/
  force : S → Set N
  /-- The rankings and guidance supplied to each actor. -/
  conduct : S → Conduct X
  /-- Rejected occurrences leave the stock unchanged. -/
  inertia : toDynamics.Inertial force

/-- A kind fixes the allowed force maps and two common rules. Each rule
can inspect only its specified input and the incoming stock. For a concrete
choice of both rules see `Scheme.kind` in `Normative.Scheme`. -/
structure Kind (S N : Type*) (X : A → Type*) (I J : Type*) where
  /-- Admissible assignments of stocks to situations. -/
  stocks : Set (S → Set N)
  /-- Determine conduct from the local input and stock. -/
  respond : I × Set N → Conduct X
  /-- Test recognition from the occurrence input and the incoming stock. -/
  gate : J × Set N → Prop

/-- Only actual edges in the frame are inputs to a recognition test. -/
structure Occurrence (U : Frame S E) where
  /-- Situation before the event. -/
  source : S
  /-- The event attempted. -/
  event : E
  /-- Situation after the event. -/
  target : S
  /-- This transition belongs to the frame. -/
  possible : target ∈ U source event

variable {X : A → Type*}

namespace System

/-- The actor's ranking at the specified situation. -/
def value (k : System S E N X) (s : S) (a : A) := (k.conduct s a).1
/-- The actor's choice rule at the specified situation. -/
def guidance (k : System S E N X) (s : S) (a : A) := (k.conduct s a).2

theorem recognized_of_change (k : System S E N X) {s t : S} {e : E}
    (step : t ∈ k.possible s e) (change : k.force t ≠ k.force s) : t ∈ k.recognized s e :=
  step.resolve_right fun h ↦ change (k.inertia h)

variable {H : Type*} {p : H → S} {k : System H E N X} {l : System S E N X}

/-- A summary that retains the same standards, actors, acts and labels. -/
structure Projects (p : H → S) (k : System H E N X) (l : System S E N X) : Prop where
  /-- The projection preserves and lifts both recognized and rejected steps. -/
  steps : Dynamics.Preserves p k.toDynamics l.toDynamics
  /-- Representatives and their images agree on the live standards. -/
  force_eq (h : H) : k.force h = l.force (p h)
  /-- Representatives and their images agree on every actor's ranking and guidance. -/
  conduct_eq (h : H) : k.conduct h = l.conduct (p h)

theorem Projects.current (h : Projects p k l) :
    Realizes p (fun x ↦ (k.force x, k.conduct x)) id (fun y ↦ (l.force y, l.conduct y)) :=
  ⟨h.steps.onto, fun x ↦ Prod.ext (h.force_eq x) (h.conduct_eq x)⟩

/-- An exact quotient requires agreement now and compatibility of possible
steps. Inertia on the quotient follows from the lifting of rejections. -/
theorem projects_iff (k : System H E N X) (p : H → S) (hp : Surjective p) :
    (∃! l, Projects p k l) ↔ FactorsThrough k.force p ∧
      FactorsThrough k.conduct p ∧ k.toDynamics.Compatible p := by
  constructor
  · rintro ⟨l,h,_⟩
    refine ⟨?_, ?_, h.steps.compatible⟩
    · intro x y he
      simp only [h.force_eq, he]
    · intro x y he
      simp only [h.conduct_eq, he]
  · rintro ⟨hf,hc,hs⟩
    obtain ⟨D,steps,unique⟩ := (Dynamics.existsUnique_iff _ _ hp).mpr hs
    obtain ⟨r,hr⟩ := hp.hasRightInverse
    have force (x) : k.force x = (k.force ∘ r) (p x) := hf (hr _).symm
    have conduct (x) : k.conduct x = (k.conduct ∘ r) (p x) := hc (hr _).symm
    let l : System S E N X :=
      ⟨D, k.force ∘ r, k.conduct ∘ r, steps.inertia (d := id) force k.inertia⟩
    refine ⟨l, ⟨steps, force, conduct⟩, ?_⟩
    intro other h
    have eq : other.toDynamics = l.toDynamics := unique _ h.steps
    apply System.ext
    · exact congrArg Dynamics.recognized eq
    · exact congrArg Dynamics.rejected eq
    · funext s
      obtain ⟨x,rfl⟩ := hp s
      exact (h.force_eq x).symm.trans (force x)
    · funext s
      obtain ⟨x,rfl⟩ := hp s
      exact (h.conduct_eq x).symm.trans (conduct x)

end System

namespace Kind

variable (U : Frame S E) (d : S → I) (b : S → E → S → J)

/-- Candidate stocks are subject to inertia because the result must be a system. -/
def models (K : Kind S N X I J) : Set (System S E N X) :=
  {k | k.force ∈ K.stocks ∧
    k.conduct = (fun s ↦ K.respond (d s, k.force s)) ∧
    k.toDynamics = Dynamics.mark U (fun s e t ↦ K.gate (b s e t, k.force s))}

theorem force_injective (K : Kind S N X I J) :
    Set.InjOn System.force (K.models U d b) := by
  rintro k ⟨_, hc, hg⟩ l ⟨_, hc', hg'⟩ he
  apply System.ext
  · rw [hg, hg', he]
  · rw [hg, hg', he]
  · exact he
  · rw [hc, hc', he]

/-- At fixed inputs, the free choice is exactly a candidate force map
that stays constant on the edges its own gate rejects. -/
theorem force_bijective (K : Kind S N X I J) :
    Set.BijOn System.force (K.models U d b)
      {V ∈ K.stocks | (Dynamics.mark U (fun s e t ↦ K.gate (b s e t, V s))).Inertial V} := by
  refine ⟨?_, force_injective U d b K, ?_⟩
  · intro k hk
    exact ⟨hk.1, hk.2.2 ▸ k.inertia⟩
  · rintro V ⟨hv, hi⟩
    exact ⟨⟨_, V, fun s ↦ K.respond (d s, V s), hi⟩, ⟨hv, rfl, rfl⟩, rfl⟩

/-- Test both rules across the whole family, ignoring impossible events. -/
theorem generated_iff (P : Set (System S E N X)) :
    (∃ K : Kind S N X I J, K.models U d b = P) ↔
    (∀ k ∈ P, k.possible = U) ∧
    FactorsThrough (fun z : P × S ↦ z.1.val.conduct z.2)
      (fun z ↦ (d z.2, z.1.val.force z.2)) ∧
    FactorsThrough
      (fun z : P × Occurrence U ↦
        z.2.target ∈ z.1.val.recognized z.2.source z.2.event)
      (fun z ↦ (b z.2.source z.2.event z.2.target, z.1.val.force z.2.source)) := by
  constructor
  · rintro ⟨K,rfl⟩
    refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
    · rw [hk.2.2, Dynamics.possible_mark]
    · rintro ⟨⟨k,hk⟩,s⟩ ⟨⟨l,hl⟩,t⟩ h
      exact (congrFun hk.2.1 s).trans ((congrArg K.respond h).trans (congrFun hl.2.1 t).symm)
    · rintro ⟨⟨k,hk⟩,⟨s,e,t,ht⟩⟩ ⟨⟨l,hl⟩,⟨r,f,u,hu⟩⟩ h
      change (t ∈ k.recognized s e) = (u ∈ l.recognized r f)
      rw [hk.2.2, hl.2.2]
      simpa only [Dynamics.mark, mem_ofPred_eq, ht, hu, true_and] using congrArg K.gate h
  · rintro ⟨frame, hc, hg⟩
    let _ : Nonempty (Conduct X) :=
      ⟨fun _ ↦ ⟨⟨fun _ _ ↦ True, fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
        ⟨id, fun _ ↦ Set.Subset.rfl⟩⟩⟩
    obtain ⟨respond, h₁⟩ := (factorsThrough_iff _).mp hc
    obtain ⟨gate, h₂⟩ := (factorsThrough_iff _).mp hg
    let K : Kind S N X I J := ⟨System.force '' P, respond, gate⟩
    have sub : P ⊆ K.models U d b := by
      intro k hk
      refine ⟨mem_image_of_mem _ hk, funext fun s ↦ congrFun h₁ (⟨k,hk⟩, s), ?_⟩
      have hr : k.recognized =
          (Dynamics.mark U fun s e t ↦ K.gate (b s e t, k.force s)).recognized := by
        funext s e
        ext t
        have step (ht : t ∈ U s e) :
            (t ∈ k.recognized s e) = K.gate (b s e t, k.force s) :=
          congrFun h₂ (⟨k,hk⟩, ⟨s,e,t,ht⟩)
        constructor
        · intro h
          have ht : t ∈ U s e := frame k hk ▸ (show t ∈ k.possible s e from Or.inl h)
          exact ⟨ht, (step ht).mp h⟩
        · exact fun h ↦ (step h.1).mpr h.2
      apply Dynamics.ext hr
      funext s e
      rw [Dynamics.rejected_eq, Dynamics.rejected_eq, hr, frame k hk, Dynamics.possible_mark]
    refine ⟨K, Set.Subset.antisymm ?_ sub⟩
    intro k hk
    obtain ⟨l,hl,he⟩ := hk.1
    exact force_injective U d b K (sub hl) hk he ▸ hl

end Kind
end Normative
