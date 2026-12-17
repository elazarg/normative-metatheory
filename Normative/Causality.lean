module

public import Mathlib.Data.Set.Basic

/-!
# Outcomes under interventions

In a response table Y s x, changing x while holding s fixed is an
intervention. The interpretation of the background s is part of the model.
-/

@[expose] public section

namespace Normative.Causal

variable {S X O : Type*}

/-- The goal fails under a and succeeds under b in the same circumstances. -/
def ButFor (Y : S → X → O) (G : Set O) (s : S) (a b : X) : Prop :=
  Y s a ∉ G ∧ Y s b ∈ G

/-- Possible outcomes under one intervention. -/
def outcomes (Y : S → X → O) (a : X) : Set O := Set.range (fun s => Y s a)

/-- The two responses of a single case. -/
def paired (Y : S → X → O) (a b : X) (u v : O) : Prop :=
  ∃ s, Y s a = u ∧ Y s b = v

/-- Both projections are exact. There are no probabilities or multiplicities. -/
def Coupling (P Q : Set O) (R : O → O → Prop) : Prop :=
  (∀ u, u ∈ P ↔ ∃ v, R u v) ∧ (∀ v, v ∈ Q ↔ ∃ u, R u v)

theorem coupling_paired (Y : S → X → O) (a b : X) :
    Coupling (outcomes Y a) (outcomes Y b) (paired Y a b) := by
  constructor
  · exact fun _ => ⟨fun ⟨s, hs⟩ => ⟨_, s, hs, rfl⟩, fun ⟨_, s, hs, _⟩ => ⟨s, hs⟩⟩
  · exact fun _ => ⟨fun ⟨s, hs⟩ => ⟨_, s, rfl, hs⟩, fun ⟨_, s, _, hs⟩ => ⟨s, hs⟩⟩

theorem exists_butFor_iff (Y : S → X → O) (G : Set O) (a b : X) :
    (∃ s, ButFor Y G s a b) ↔ ∃ u v, paired Y a b u v ∧ u ∉ G ∧ v ∈ G := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨_, _, ⟨s, rfl, rfl⟩, h⟩
  · rintro ⟨_, _, ⟨s, rfl, rfl⟩, h⟩
    exact ⟨s, h⟩

/-- With only the two ranges fixed, every pair in the rectangle is possible. -/
theorem possible_iff {P Q : Set O} (H : O → O → Prop) :
    (∃ R, Coupling P Q R ∧ ∃ u v, R u v ∧ H u v) ↔
      ∃ u ∈ P, ∃ v ∈ Q, H u v := by
  constructor
  · rintro ⟨R, h, u, v, hr, hh⟩
    exact ⟨u, (h.1 u).mpr ⟨v, hr⟩, v, (h.2 v).mpr ⟨u, hr⟩, hh⟩
  · rintro ⟨u, hu, v, hv, hh⟩
    refine ⟨fun a b => a ∈ P ∧ b ∈ Q, ⟨?_, ?_⟩, u, v, ⟨hu, hv⟩, hh⟩
    · exact fun a => ⟨fun ha => ⟨v, ha, hv⟩, fun ⟨_, ha, _⟩ => ha⟩
    · exact fun b => ⟨fun hb => ⟨u, hu, hb⟩, fun ⟨_, _, hb⟩ => hb⟩

/-- Every coupling has a pair satisfying H exactly when an entire row or
column satisfies H. Otherwise all the pairs avoiding H form a coupling. -/
theorem forced_iff {P Q : Set O} (H : O → O → Prop) :
    (∀ R, Coupling P Q R → ∃ u v, R u v ∧ H u v) ↔
      (∃ u ∈ P, ∀ v ∈ Q, H u v) ∨ (∃ v ∈ Q, ∀ u ∈ P, H u v) := by
  classical
  constructor
  · intro h
    by_contra hn
    have row : ∀ u ∈ P, ∃ v ∈ Q, ¬ H u v := by
      intro u hu
      by_contra h'
      exact hn (.inl ⟨u, hu, fun v hv => Classical.byContradiction fun hh => h' ⟨v, hv, hh⟩⟩)
    have col : ∀ v ∈ Q, ∃ u ∈ P, ¬ H u v := by
      intro v hv
      by_contra h'
      exact hn (.inr ⟨v, hv, fun u hu => Classical.byContradiction fun hh => h' ⟨u, hu, hh⟩⟩)
    have hc : Coupling P Q (fun u v => u ∈ P ∧ v ∈ Q ∧ ¬ H u v) := by
      constructor
      · refine fun u => ⟨fun hu => ?_, fun ⟨_, hu, _⟩ => hu⟩
        obtain ⟨v, hv, hh⟩ := row u hu
        exact ⟨v, hu, hv, hh⟩
      · refine fun v => ⟨fun hv => ?_, fun ⟨_, _, hv, _⟩ => hv⟩
        obtain ⟨u, hu, hh⟩ := col v hv
        exact ⟨u, hu, hv, hh⟩
    obtain ⟨_, _, ⟨_, _, nh⟩, hh⟩ := h _ hc
    exact nh hh
  · rintro (⟨u, hu, h⟩ | ⟨v, hv, h⟩) R hc
    · obtain ⟨v, hr⟩ := (hc.1 u).mp hu
      exact ⟨u, v, hr, h v ((hc.2 v).mpr ⟨u, hr⟩)⟩
    · obtain ⟨u, hr⟩ := (hc.2 v).mp hv
      exact ⟨u, v, hr, h u ((hc.1 u).mpr ⟨v, hr⟩)⟩

end Normative.Causal
