module

public import Normative.Responsibility

/-! A bus, two gates and a check that can be required, optional or too late. -/

@[expose] public section

namespace Normative.Dispatch

open Responsibility

/-- Both gates are reachable. The bus succeeds exactly at the team's gate. -/
def dispatch (K : Channel Bool (Option Bool)) : Procedure Bool (Option Bool) Bool Bool where
  signal := K
  available _ := Set.univ
  outcome s x := x == s

/-- Dispatch without asking which gate the team is at. -/
def skip := dispatch (Channel.read (fun _ => none))
/-- Ask for the gate and use the reply. -/
def radio := dispatch (Channel.read some)

/-- The dispatcher heard the reply in the morning and has lost it by noon. -/
def forgotten :=
  dispatch (radio.signal.seq (Channel.read (fun _ => none)))

/-- The final decision problem alone cannot tell forgetting from never asking. -/
theorem forgotten_eq_skip : forgotten = skip := by
  unfold forgotten skip
  congr 1
  ext s i
  simp [radio, dispatch, Channel.seq, Channel.read]

/-- A team can change gates. The dispatcher remembers the morning gate
and sees a notice saying whether the team moved. Both pieces are needed. -/
theorem change_of_gate :
    let early := fun h : Bool × Bool => h.1
    let now := fun h : Bool × Bool => h.2
    let moved := fun h : Bool × Bool => h.1 != h.2
    let memory := (Channel.read early).seq (Channel.read id)
    (memory.withCue moved).Refines (Channel.read now) ∧
    ¬ memory.Refines (Channel.read now) ∧
    ¬ (Channel.read moved).Refines (Channel.read now) := by
  dsimp only
  refine ⟨(Channel.retrieval_iff ..).mpr ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ he j hj hk
    change j = a at hj
    change j = c at hk
    have hac := hj.symm.trans hk
    subst c
    cases a <;> cases b <;> cases d <;> simp_all
  · intro h
    exact Bool.false_ne_true ((Channel.refines_read_iff ..).mp h
      (false, false) (false, true) false ⟨false, rfl, rfl⟩ ⟨false, rfl, rfl⟩)
  · intro h
    exact Bool.false_ne_true ((Channel.refines_read_iff ..).mp h
      (false, false) (true, true) false rfl rfl)

/-- The report is accurate if delivered, but either gate can give silence. -/
def unreliable := dispatch {
  outputs := fun s => {some s, none}
  total := fun _ => ⟨none, by simp⟩ }

/-- A correct report received after the deadline. -/
def late := { radio with outcome := fun _ _ => false }

/-- Require the dispatcher to check the gate. -/
def requireCheck : Guidance Bool :=
  Guidance.compliance {()} (fun _ => {true})

theorem no_common_gate : ¬ (skip.common {true} (skip.signal.cell none)).Nonempty := by
  rintro ⟨x, hx⟩
  have h := (hx (!x) rfl).2
  cases x <;> simp [skip, dispatch] at h

theorem timely : radio.Secures {true} Set.univ := by
  simp [Procedure.Secures, radio, dispatch, Channel.works_read, Policy.feasible_iff, Procedure.safe]

theorem silence : ¬ unreliable.Secures {true} Set.univ := by
  intro h
  have possible (s : Bool) : s ∈ unreliable.signal.cell none := by
    simp [Channel.cell, unreliable, dispatch]
  obtain ⟨x, hx⟩ := (Channel.works_iff ..).mp h none ⟨false, possible false⟩
  exact no_common_gate ⟨x, fun s _ => (hx s (possible s)).1⟩

theorem late_fails : late.signal = radio.signal ∧ ¬ late.Secures {true} Set.univ := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨x, _, hx⟩ := h.pointwise false
  exact Bool.false_ne_true hx.2

/-- With these facts fixed, the assessment turns exactly on the rule and
the effectiveness of the available check. True means checking. -/
theorem trace_iff (check : Procedure Bool (Option Bool) Bool Bool) (g : Guidance Bool) :
    MissedInquiry (fun q => if q then check else skip) g Set.univ {true}
      true false none false ↔
    false ∉ g.choose Set.univ ∧ true ∈ g.choose Set.univ ∧ check.Secures {true} Set.univ := by
  constructor
  · rintro ⟨_, hskip, _, _, _, _, q, hq, hsec⟩
    cases q
    · exact (hskip hq).elim
    · exact ⟨hskip, hq, hsec⟩
  · rintro ⟨hskip, hcheck, hsec⟩
    exact ⟨Set.mem_univ _, hskip, rfl, Set.mem_univ _, Bool.false_ne_true,
      no_common_gate, true, hcheck, hsec⟩

theorem missed :
    MissedInquiry (fun q => if q then radio else skip) requireCheck Set.univ {true}
      true false none false := by
  rw [trace_iff]
  refine ⟨?_, ?_, timely⟩ <;> simp [requireCheck, Guidance.mem_compliance_iff]

/-- The code requires calling. Keeping a written record is optional. -/
inductive Morning
  /-- Skip the call. -/
  | omit
  /-- Call without keeping a record. -/
  | call
  /-- Call and write down the reply. -/
  | log

/-- The dispatch procedure available after the morning decision. -/
def noon : Morning → Procedure Bool (Option Bool) Bool Bool
  | .omit => skip
  | .call => forgotten
  | .log => radio

/-- Either form of calling satisfies the morning requirement. -/
def mustCall : Guidance Morning :=
  Guidance.compliance {()} (fun _ => {Morning.call, Morning.log})

/-- Even the full noon decision problem fails to identify the assessment.
The earlier choice can differ while the code and actual dispatch stay fixed. -/
theorem trace_not_identified :
    ¬ Function.FactorsThrough (fun q =>
      MissedInquiry noon mustCall Set.univ {true} true q none false) noon := by
  intro h
  have equal : noon .omit = noon .call := forgotten_eq_skip.symm
  have omitted : MissedInquiry noon mustCall Set.univ {true} true .omit none false := by
    refine ⟨Set.mem_univ _, ?_, rfl, Set.mem_univ _, Bool.false_ne_true,
      no_common_gate, .log, ?_, timely⟩ <;> simp [mustCall, Guidance.mem_compliance_iff]
  have called := (h equal).mp omitted
  exact called.2.1 (by simp [mustCall, Guidance.mem_compliance_iff])

/-- With the same observed dispatch on silence, following the radio and
ignoring it give opposite predictions about a check at the actual gate. -/
theorem response_unknown :
    (∃ π : Option Bool → Bool, π none = false ∧
      radio.signal.Succeeds (radio.safe {true}) π) ∧
    (∃ π : Option Bool → Bool, π none = false ∧
      π (some true) ∉ radio.safe {true} true) := by
  refine ⟨⟨fun i => i.getD false, rfl, ?_⟩, ⟨fun _ => false, rfl, ?_⟩⟩
  · intro i s hi
    change i = some s at hi
    subst i
    simp [Procedure.safe, radio, dispatch]
  · exact fun h => Bool.false_ne_true h.2

/-- Each intervention has exactly the same range in the two models.
Only the gate model admits a rescue by switching destinations. -/
theorem same_ranges :
    (∀ x, Causal.outcomes skip.outcome x = Causal.outcomes (fun s _ => s) x) ∧
    Causal.ButFor skip.outcome {true} true false true ∧
    ¬ ∃ s, Causal.ButFor (fun s _ => s) {true} s false true := by
  refine ⟨?_, ⟨Bool.false_ne_true, rfl⟩, fun ⟨_, h, h'⟩ => h h'⟩
  intro x
  ext y
  constructor
  · exact fun _ => ⟨y, rfl⟩
  · intro _
    exact ⟨if y then x else !x, by cases x <;> cases y <;> rfl⟩

end Normative.Dispatch
