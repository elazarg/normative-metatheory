module

public import Normative.Channel
public import Normative.Causality
public import Normative.Guidance

/-!
# Prevention and responsibility for a missed inquiry

The first choice determines the report, the acts still available and
their consequences. The rules for assessing a failure are separate from
the description of these opportunities.
-/

@[expose] public section

namespace Normative

/-- A procedure may take time or otherwise change the conditions of action. -/
structure Procedure (S I X O : Type*) where
  /-- The reports available to the decision maker. -/
  signal : Channel S I
  /-- Physically available acts in each situation. -/
  available : S → Set X
  /-- The result of acting after the procedure. -/
  outcome : S → X → O

namespace Procedure

variable {S I J X O : Type*}

/-- Available acts that achieve the goal in a given situation. -/
def safe (p : Procedure S I X O) (G : Set O) (s : S) : Set X :=
  {x | x ∈ p.available s ∧ p.outcome s x ∈ G}

/-- A physically available alternative to a failed act in this particular case. -/
def Avoidable (p : Procedure S I X O) (G : Set O) (s : S) (x : X) : Prop :=
  x ∈ p.available s ∧ ∃ y ∈ p.available s, Causal.ButFor p.outcome G s x y

/-- Responses that succeed throughout A. -/
def common (p : Procedure S I X O) (G : Set O) (A : Set S) : Set X :=
  {x | ∀ s ∈ A, x ∈ p.safe G s}

/-- M is a common restriction on the final menu, imposed before the report. -/
def Secures (p : Procedure S I X O) (G : Set O) (M : Set X) : Prop :=
  p.signal.Works fun s => p.safe G s ∩ M

theorem secures_iff (p : Procedure S I X O) (G : Set O) (M : Set X) :
    p.Secures G M ↔ ∀ A ∈ p.signal.cells, ∃ x ∈ M, x ∈ p.common G A := by
  constructor
  · intro h A hA
    obtain ⟨x, hx⟩ := h A hA
    obtain ⟨_, ⟨s, hs⟩, rfl⟩ := hA
    exact ⟨x, (hx s hs).2, fun t ht => (hx t ht).1⟩
  · intro h A hA
    obtain ⟨x, hm, hx⟩ := h A hA
    exact ⟨x, fun s hs => ⟨hx s hs, hm⟩⟩

/-- Removing a distinction between reports can matter only through the
responses it costs. The comparison also allows different physical effects. -/
theorem substitutes_iff (p : Procedure S I X O) (q : Procedure S J X O) (G : Set O) :
    (∀ M, p.Secures G M → q.Secures G M) ↔
      ∀ B ∈ q.signal.cells, ∃ A ∈ p.signal.cells, p.common G A ⊆ q.common G B := by
  constructor
  · intro h B hB
    by_contra hn
    have hp : p.Secures G (q.common G B)ᶜ := by
      refine (secures_iff ..).mpr fun A hA => ?_
      obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp (fun hs => hn ⟨A, hA, hs⟩)
      exact ⟨x, hnx, hx⟩
    obtain ⟨_, hnx, hx⟩ := (secures_iff ..).mp (h _ hp) B hB
    exact hnx hx
  · intro h M hp
    refine (secures_iff ..).mpr fun B hB => ?_
    obtain ⟨A, hA, hle⟩ := h B hB
    obtain ⟨x, hm, hx⟩ := (secures_iff ..).mp hp A hA
    exact ⟨x, hm, hle hx⟩

theorem substitute_of_refines {p : Procedure S I X O} {q : Procedure S J X O} {G : Set O}
    (hr : q.signal.Refines p.signal) (hs : ∀ s, p.safe G s ⊆ q.safe G s) :
    ∀ M, p.Secures G M → q.Secures G M := by
  refine (substitutes_iff ..).mpr fun B hB => ?_
  obtain ⟨A, hA, hBA⟩ := hr B hB
  exact ⟨A, hA, fun _ hx s hb => hs s (hx s (hBA hb))⟩

/-- Even a perfect report cannot compensate for a case with no safe act. -/
theorem Secures.pointwise {p : Procedure S I X O} {G : Set O} {M : Set X}
    (h : p.Secures G M) (s : S) : ∃ x ∈ M, x ∈ p.safe G s := by
  obtain ⟨A, hA, hs⟩ := p.signal.covers s
  obtain ⟨x, hm, hx⟩ := (secures_iff ..).mp h A hA
  exact ⟨x, hm, hx s hs⟩

end Procedure

namespace Responsibility

variable {S I X Q O : Type*}

/-- One stringent rule for tracing a failure to an earlier choice.
The actual report leaves no sure response. The first choice was forbidden
and some permitted procedure would have guaranteed the goal. -/
def MissedInquiry (p : Q → Procedure S I X O) (g : Guidance Q) (menu : Set Q)
    (G : Set O) (s : S) (q : Q) (i : I) (x : X) : Prop :=
  q ∈ menu ∧ q ∉ g.choose menu ∧
  s ∈ (p q).signal.cell i ∧ x ∈ (p q).available s ∧ (p q).outcome s x ∉ G ∧
  ¬ ((p q).common G ((p q).signal.cell i)).Nonempty ∧
  ∃ r ∈ g.choose menu, (p r).Secures G Set.univ

/-- If inquiry affects information alone, a traced failure could have
been prevented in the actual case by a different final act. -/
theorem MissedInquiry.avoidable {p : Q → Procedure S I X O} {g : Guidance Q}
    {menu : Set Q} {G : Set O} {s : S} {q : Q} {i : I} {x : X}
    (h : MissedInquiry p g menu G s q i x)
    (preserve : ∀ r ∈ g.choose menu, (p r).safe G s ⊆ (p q).safe G s) :
    (p q).Avoidable G s x := by
  obtain ⟨_, _, _, hx, hbad, _, r, hr, hsec⟩ := h
  obtain ⟨y, _, hy⟩ := hsec.pointwise s
  have hsafe := preserve r hr hy
  exact ⟨hx, y, hsafe.1, hbad, hsafe.2⟩

/-- If a successful alternative only changes the information, it separates
possibilities that the actual report leaves together. -/
theorem MissedInquiry.separates {p : Q → Procedure S I X O} {g : Guidance Q}
    {menu : Set Q} {G : Set O} {s : S} {q : Q} {i : I} {x : X}
    (h : MissedInquiry p g menu G s q i x) {r : Q}
    (hsec : (p r).Secures G Set.univ)
    (preserve : ∀ t, (p r).safe G t ⊆ (p q).safe G t) :
    ¬ Policy.Together (p r).signal.cells ((p q).signal.cell i) := by
  obtain ⟨_, _, _, _, _, hnone, _⟩ := h
  rintro ⟨A, hA, hle⟩
  obtain ⟨y, _, hy⟩ := (Procedure.secures_iff ..).mp hsec A hA
  exact hnone ⟨y, fun t ht => preserve t (hy t (hle ht))⟩

end Responsibility
end Normative
