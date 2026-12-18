module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Obligations over time

Use the same finite-evidence argument for one execution and for a family
of executions. The observation map specifies which records can be seen.
-/

@[expose] public section

namespace Normative.Records

variable {H I : Type*} (E : H → Set I)

/-- All records possible in a class of cases. -/
def seen (T : Set H) : Set I := {i | ∃ h ∈ T, i ∈ E h}

/-- Every record from the case still has an explanation in T. -/
def hull (T : Set H) : Set H := {h | E h ⊆ seen E T}

/-- Each violation can be established by a single available record. -/
def Safety (P : Set H) : Prop :=
  ∀ h ∉ P, ∃ i ∈ E h, i ∉ seen E P

/-- Every possible record admits some compliant explanation. -/
def Liveness (P : Set H) : Prop :=
  ∀ h, E h ⊆ seen E P

/-- There are both compliant and noncompliant explanations. -/
def Pending (P : Set H) (i : I) : Prop := i ∈ seen E P ∧ i ∈ seen E Pᶜ

/-- Pooling the records from a family is left adjoint to collecting every
history whose records lie in a given set. Their composite is the hull. -/
theorem gc_seen : GaloisConnection (seen E) (fun R ↦ {h | E h ⊆ R}) :=
  fun _ _ ↦ ⟨fun sub h ht _ hi ↦ sub ⟨h, ht, hi⟩, fun sub _ ⟨_, ht, hi⟩ ↦ sub ht hi⟩

theorem seen_mono : Monotone (seen E) := (gc_seen E).monotone_l

theorem hull_mono : Monotone (hull E) := (gc_seen E).monotone_u_comp_l

theorem subset_hull (T : Set H) : T ⊆ hull E T := (gc_seen E).le_u_l T

@[simp] theorem seen_hull (T : Set H) : seen E (hull E T) = seen E T :=
  (gc_seen E).l_u_l_eq_l T

@[simp] theorem hull_hull (T : Set H) : hull E (hull E T) = hull E T :=
  (gc_seen E).u_l_u_eq_u (seen E T)

theorem safety_iff (P : Set H) : Safety E P ↔ hull E P ⊆ P := by
  simp only [Safety, ← Set.not_subset, not_imp_not]
  rfl

theorem safety_hull (T : Set H) : Safety E (hull E T) := by
  rw [safety_iff, hull_hull]

/-- The canonical safety and liveness decomposition. -/
theorem decompose (P : Set H) :
    Safety E (hull E P) ∧ Liveness E (P ∪ (hull E P)ᶜ) ∧
    P = hull E P ∩ (P ∪ (hull E P)ᶜ) := by
  refine ⟨safety_hull E P, ?_, ?_⟩
  · intro h i hi
    by_cases hh : h ∈ hull E P
    · obtain ⟨k, hk, hki⟩ := hh hi
      exact ⟨k, .inl hk, hki⟩
    · exact ⟨h, .inr hh, hi⟩
  · exact Set.Subset.antisymm (fun _ h => ⟨subset_hull E P h, .inl h⟩)
      fun _ h => h.2.resolve_right (fun hn => hn h.1)

/-- Exactly the universal safety guarantees are determined by possible records. -/
theorem seen_subset_iff (T U : Set H) :
    seen E T ⊆ seen E U ↔ ∀ P, Safety E P → U ⊆ P → T ⊆ P := by
  constructor
  · intro h P hp hup
    exact ((gc_seen E _ _).mp (h.trans (seen_mono E hup))).trans ((safety_iff E P).mp hp)
  · exact fun h ↦ (gc_seen E _ _).mpr (h _ (safety_hull E U) (subset_hull E U))

/-- The largest family with the observed records is the decisive test
for a universal guarantee, even if the goal is outside safety. -/
theorem robust_iff (T P : Set H) :
    (∀ U, seen E U = seen E T → U ⊆ P) ↔ hull E T ⊆ P :=
  ⟨fun h ↦ h _ (seen_hull E T), fun h _ he ↦ ((gc_seen E _ _).mp he.le).trans h⟩

/-- A single-history requirement is safety precisely when universal
compliance can always be read from the family's possible records. -/
theorem safety_iff_preserved (P : Set H) :
    Safety E P ↔ ∀ T U, seen E T = seen E U → T ⊆ P → U ⊆ P := by
  constructor
  · exact fun hs T U he => (seen_subset_iff E U T).mp he.ge P hs
  · intro h
    exact (safety_iff E P).mpr (h P _ (seen_hull E P).symm Set.Subset.rfl)

end Normative.Records

namespace Normative.Temporal

open Records

variable {A : Type*}

/-- An infinite sequence of observations indexed from zero. -/
abbrev Trace (A : Type*) := ℕ → A
/-- A finite observation together with its length. -/
abbrev Prefix (A : Type*) := Σ n : ℕ, Fin n → A

/-- The first `n` entries of a trace. -/
def take (t : Trace A) (n : ℕ) : Prefix A := ⟨n, fun j => t j.val⟩

/-- All finite prefixes of the trace, including the empty prefix. -/
def prefixes (t : Trace A) : Set (Prefix A) := Set.range (take t)

theorem agrees {t u : Trace A} {n : ℕ} (h : take t n ∈ prefixes u)
    (j : ℕ) (hj : j < n) : t j = u j := by
  obtain ⟨m, he⟩ := h
  have hmn : m = n := congrArg Sigma.fst he
  subst m
  have hfun : (fun k : Fin n => u k.val) = fun k => t k.val := by
    simpa [take] using he
  exact (congrFun hfun ⟨j, hj⟩).symm

/-- Position zero is the first opportunity to pay. By d allows d steps. -/
def byDeadline (d : ℕ) : Set (Trace Bool) := {t | ∃ j < d, t j = true}

/-- Traces with at least one payment, with no fixed deadline. -/
def eventuallyPaid : Set (Trace Bool) := {t | ∃ j, t j = true}

/-- The trace on which payment never occurs. -/
def unpaid : Trace Bool := fun _ => false

theorem deadline_safety (d : ℕ) : Safety prefixes (byDeadline d) := by
  intro t ht
  refine ⟨take t d, Set.mem_range_self d, ?_⟩
  rintro ⟨u, ⟨j, hj, hu⟩, hi⟩
  exact ht ⟨j, hj, (agrees hi j hj).trans hu⟩

/-- Extend a record by making the next step a payment. -/
theorem pay_next (t : Trace Bool) (n : ℕ) :
    take t n ∈ seen prefixes (byDeadline (n+1)) := by
  let u : Trace Bool := fun j => if j < n then t j else true
  refine ⟨u, ⟨n, Nat.lt_succ_self _, by simp [u]⟩, n, ?_⟩
  unfold take
  exact congrArg (Sigma.mk n) (funext fun i => ite_eq_left i.isLt)

theorem payment_live : Liveness prefixes eventuallyPaid := by
  rintro t _ ⟨n, rfl⟩
  obtain ⟨u, ⟨j, _, hu⟩, hi⟩ := pay_next t n
  exact ⟨u, ⟨j, hu⟩, hi⟩

/-- The first d entries settle a d-step deadline, in either direction. -/
theorem deadline_decided (t : Trace Bool) (d : ℕ) :
    ¬ Pending prefixes (byDeadline d) (take t d) := by
  rintro ⟨⟨u, ⟨j, hj, hu⟩, he⟩, ⟨v, hv, he'⟩⟩
  exact hv ⟨j, hj, (agrees he' j hj).symm.trans ((agrees he j hj).trans hu)⟩

/-- On the same record, an open-ended duty is pending exactly when
payment has not occurred in the first d steps. -/
theorem payment_pending_iff (t : Trace Bool) (d : ℕ) :
    Pending prefixes eventuallyPaid (take t d) ↔ t ∉ byDeadline d := by
  constructor
  · rintro ⟨_, u, hu, he⟩ ⟨j, hj, hj'⟩
    exact hu ⟨j, (agrees he j hj).symm.trans hj'⟩
  · intro h
    refine ⟨payment_live t (Set.mem_range_self d),
      unpaid, fun ⟨_, he⟩ => Bool.false_ne_true he, d, ?_⟩
    symm
    unfold take
    refine congrArg (Sigma.mk d) (funext fun j => ?_)
    exact Bool.eq_false_iff.mpr fun he => h ⟨j, j.isLt, he⟩

theorem unpaid_pending (n : ℕ) : Pending prefixes eventuallyPaid (take unpaid n) :=
  ⟨payment_live unpaid (Set.mem_range_self n),
   unpaid, fun ⟨_, h⟩ => Bool.false_ne_true h, Set.mem_range_self n⟩

theorem payment_not_safety : ¬ Safety prefixes eventuallyPaid := by
  intro hs
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hs unpaid (fun ⟨_, he⟩ => Bool.false_ne_true he)
  exact hn (unpaid_pending n).1

/-- A date announced at the outset accompanies each finite payment record. -/
def datedRecords (h : ℕ × Trace Bool) : Set (ℕ × Prefix Bool) :=
  {i | i.1 = h.1 ∧ i.2 ∈ prefixes h.2}

/-- A payment occurs within the announced number of steps. -/
def onTime : Set (ℕ × Trace Bool) := {h | h.2 ∈ byDeadline h.1}

/-- A varying, observable deadline gives a safety property. -/
theorem onTime_safety : Safety datedRecords onTime := by
  rintro ⟨d, t⟩ ht
  obtain ⟨i, hi, hn⟩ := deadline_safety d t ht
  refine ⟨(d, i), ⟨rfl, hi⟩, ?_⟩
  rintro ⟨⟨e, u⟩, hu, he, hui⟩
  change d = e at he
  subst e
  exact hn ⟨u, hu, hui⟩

/-- Hiding the date separately in each case leaves eventual payment. -/
theorem hide_date : Prod.snd '' onTime = eventuallyPaid := by
  ext t
  constructor
  · rintro ⟨⟨_, u⟩, ⟨j, _, hj⟩, rfl⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨(j+1, t), ⟨j, Nat.lt_succ_self _, hj⟩, rfl⟩

/-- For a single duty observed only through payment bits, all completions
of the observed behavior pay eventually iff one finite deadline covers it. -/
theorem robust_payment_iff (T : Set (Trace Bool)) :
    (∀ U, seen prefixes U = seen prefixes T → U ⊆ eventuallyPaid) ↔
      ∃ d, T ⊆ byDeadline d := by
  rw [robust_iff]
  constructor
  · intro h
    have hn : unpaid ∉ hull prefixes T :=
      fun hu => (h hu).elim fun _ he => Bool.false_ne_true he
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.not_subset.mp hn
    refine ⟨n, fun t ht => ?_⟩
    by_contra hbad
    apply hn
    refine ⟨t, ht, n, ?_⟩
    unfold take
    refine congrArg (Sigma.mk n) (funext fun i => ?_)
    exact Bool.eq_false_iff.mpr fun he => hbad ⟨i, i.isLt, he⟩
  · rintro ⟨d, hd⟩
    have sub := (seen_subset_iff prefixes (hull prefixes T) T).mp
      (seen_hull prefixes T).le _ (deadline_safety d) hd
    exact fun _ ht => (sub ht).elim fun j hj => ⟨j, hj.2⟩

end Normative.Temporal
