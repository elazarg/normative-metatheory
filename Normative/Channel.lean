module

public import Normative.Policy

/-!
# Information available for action

A channel lists the reports possible in each situation. A task specifies
the acceptable acts. Success requires a response to every possible report.
-/

@[expose] public section

namespace Normative

/-- Silence, if possible, is a report in its own right. -/
@[ext] structure Channel (S I : Type*) where
  /-- Reports that may be issued in a given situation. -/
  outputs : S → Set I
  /-- Every situation produces at least one possible report. -/
  total : ∀ s, (outputs s).Nonempty

namespace Channel

variable {S I J X : Type*}

/-- Situations consistent with one report. -/
def cell (K : Channel S I) (i : I) : Set S := {s | i ∈ K.outputs s}

/-- The nonempty cells of the channel, with duplicate cells identified. -/
def cells (K : Channel S I) : Set (Set S) :=
  {A | ∃ i, (K.cell i).Nonempty ∧ A = K.cell i}

theorem covers (K : Channel S I) (s : S) : ∃ A ∈ K.cells, s ∈ A := by
  obtain ⟨i, hi⟩ := K.total s
  exact ⟨K.cell i, ⟨i, ⟨s, hi⟩, rfl⟩, hi⟩

/-- Each possible report admits a response acceptable throughout its cell. -/
def Works (K : Channel S I) (L : S → Set X) : Prop := Policy.OnReports K.cells L

theorem works_iff (K : Channel S I) (L : S → Set X) :
    K.Works L ↔ ∀ i, (K.cell i).Nonempty → ∃ x, ∀ s ∈ K.cell i, x ∈ L s := by
  constructor
  · exact fun h i hi => h _ ⟨i, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi

/-- Performance of a particular response rule, including every possible reply. -/
def Succeeds (K : Channel S I) (L : S → Set X) (π : I → X) : Prop :=
  ∀ i, ∀ s ∈ K.cell i, π i ∈ L s

/-- One response has been observed. An alternative channel can reuse
that report, in which case the observed choice must still work there. -/
theorem some_response_iff (K : Channel S I) (L : S → Set X) (i₀ : I) (x₀ : X) :
    (∃ π : I → X, π i₀ = x₀ ∧ K.Succeeds L π) ↔
      K.Works L ∧ ∀ s ∈ K.cell i₀, x₀ ∈ L s := by
  classical
  constructor
  · rintro ⟨π, rfl, hπ⟩
    exact ⟨(works_iff ..).mpr (fun i _ => ⟨π i, hπ i⟩), hπ i₀⟩
  · rintro ⟨hw, h₀⟩
    have h (i : I) : ∃ x, ∀ s ∈ K.cell i, x ∈ L s := by
      by_cases hi : (K.cell i).Nonempty
      · exact (works_iff ..).mp hw i hi
      · exact ⟨x₀, fun s hs => (hi ⟨s, hs⟩).elim⟩
    choose π hπ using h
    refine ⟨Function.update π i₀ x₀, Function.update_self .., fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · simpa [hi] using h₀
    · simpa [hi] using hπ i

/-- Every rule consistent with the observation succeeds exactly when all
still possible responses are acceptable, report by report. -/
theorem every_response_iff (K : Channel S I) (L : S → Set X) (i₀ : I) (x₀ : X) :
    (∀ π : I → X, π i₀ = x₀ → K.Succeeds L π) ↔
      ∀ i x, (i = i₀ → x = x₀) → ∀ s ∈ K.cell i, x ∈ L s := by
  classical
  constructor
  · intro h i x hx
    have h₀ : (if i₀ = i then x else x₀) = x₀ := by
      split
      · exact hx (by symm; assumption)
      · rfl
    simpa using h (fun j => if j = i then x else x₀) h₀ i
  · exact fun h π hπ i => h i (π i) (fun hi => hi.symm ▸ hπ)

/-- A deterministic observation, including the identity and constant views. -/
def read (v : S → I) : Channel S I where
  outputs s := {v s}
  total _ := Set.singleton_nonempty _

theorem works_read (v : S → I) (L : S → Set X) :
    (read v).Works L ↔ Policy.Feasible v L Set.univ Set.univ := by
  simp [works_iff, read, cell, Policy.feasible_iff, Set.Nonempty, Set.mem_range, eq_comm]

theorem works_id (L : S → Set X) :
    (read (id : S → S)).Works L ↔ ∀ s, (L s).Nonempty := by
  simp [works_read, Policy.exists_policy_iff]

theorem works_const (s₀ : S) (L : S → Set X) :
    (read (fun _ : S => ())).Works L ↔ ∃ x, ∀ s, x ∈ L s := by
  have : Nonempty S := ⟨s₀⟩
  simp [works_iff, read, cell]

/-- Each new report narrows the possibilities of some old report. -/
def Refines (K : Channel S I) (D : Channel S J) : Prop :=
  ∀ A ∈ K.cells, ∃ B ∈ D.cells, A ⊆ B

theorem Refines.transfer {K : Channel S I} {D : Channel S J}
    (h : K.Refines D) {L : S → Set X} (hD : D.Works L) : K.Works L := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := h A hA
  obtain ⟨x, hx⟩ := hD B hB
  exact ⟨x, fun s hs => hx s (hAB hs)⟩

/-- To test all tasks it suffices to ask for a possible old report. -/
theorem refines_iff (K : Channel S I) (D : Channel S J) :
    K.Refines D ↔ ∀ L : S → Set J, D.Works L → K.Works L := by
  refine ⟨fun h _ => h.transfer, ?_⟩
  intro h A hA
  have echo : D.Works D.outputs := (works_iff ..).mpr fun j _ => ⟨j, fun _ hs => hs⟩
  obtain ⟨j, hj⟩ := h D.outputs echo A hA
  obtain ⟨_, ⟨s, hs⟩, rfl⟩ := hA
  exact ⟨D.cell j, ⟨j, ⟨s, hj s hs⟩, rfl⟩, fun t ht => hj t ht⟩

/-- The second stage sees only the first report. -/
def seq (K : Channel S I) (D : Channel I J) : Channel S J where
  outputs s := {j | ∃ i ∈ K.outputs s, j ∈ D.outputs i}
  total s := by
    obtain ⟨i, hi⟩ := K.total s
    obtain ⟨j, hj⟩ := D.total i
    exact ⟨j, i, hi, hj⟩

/-- Relaying or storing the report alone cannot improve guaranteed performance. -/
theorem refines_seq (K : Channel S I) (D : Channel I J) : K.Refines (K.seq D) := by
  rintro _ ⟨i, ⟨s, hs⟩, rfl⟩
  obtain ⟨j, hj⟩ := D.total i
  exact ⟨_, ⟨j, ⟨s, i, hs, hj⟩, rfl⟩, fun _ ht => ⟨i, ht, hj⟩⟩

/-- The present observer also has a cue from the history, such as a clock
reading or a notice of a change since the earlier observation. -/
def withCue (K : Channel S I) (c : S → J) : Channel S (I × J) where
  outputs s := {z | z.1 ∈ K.outputs s ∧ z.2 = c s}
  total s := by
    obtain ⟨i, hi⟩ := K.total s
    exact ⟨(i, c s), hi, rfl⟩

/-- Recovery of a fact requires agreement on every pair of histories
that can give a common report. -/
theorem refines_read_iff (K : Channel S I) (a : S → X) :
    K.Refines (read a) ↔
    ∀ s t i, i ∈ K.outputs s → i ∈ K.outputs t → a s = a t := by
  constructor
  · intro h s t i hs ht
    obtain ⟨_, ⟨x, _, rfl⟩, hle⟩ := h _ ⟨i, ⟨s, hs⟩, rfl⟩
    exact (show x = a s from hle hs).symm.trans (hle ht)
  · rintro h _ ⟨i, ⟨s, hs⟩, rfl⟩
    exact ⟨_, ⟨a s, ⟨s, rfl⟩, rfl⟩, fun t ht => h s t i hs ht⟩

/-- An earlier self observes v. Memory or a note transmits a possibly
unreliable report through D. A later self combines it with c to recover a.
For recall take a = v. A current fact may differ from the earlier one. -/
theorem retrieval_iff {C : Type*} (v : S → I) (D : Channel I J) (c : S → C) (a : S → X) :
    (((read v).seq D).withCue c).Refines (read a) ↔
    ∀ s t, c s = c t → ∀ j, j ∈ D.outputs (v s) → j ∈ D.outputs (v t) → a s = a t := by
  rw [refines_read_iff]
  simp only [withCue, seq, read, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.forall, exists_eq_left]
  exact ⟨fun h s t e j hs ht ↦ h s t j _ ⟨hs, rfl⟩ ⟨ht, e⟩,
    fun h s t j _ hs ht ↦ h s t (hs.2.symm.trans ht.2) j hs.1 ht.1⟩

end Channel
end Normative
