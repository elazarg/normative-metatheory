module

public import Normative.Temporal
public import Normative.Policy
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Requirements on families of executions

Observing a system gives a finite set of records, each from some possible
execution. No observation certifies that the sample is exhaustive.
-/

@[expose] public section

namespace Normative.Hyperproperty

open Records Temporal

variable {H I : Type*}

/-- Lift a requirement on a single execution to all possible executions. -/
def lift (P : Set H) : Set (Set H) := {T | T ⊆ P}

/-- Exactly the requirements that can be checked one execution at a time. -/
theorem lift_iff (D : Set (Set H)) :
    (∃ P, D = lift P) ↔ ∀ T, T ∈ D ↔ ∀ t ∈ T, ({t} : Set H) ∈ D := by
  constructor
  · rintro ⟨P, rfl⟩ T
    simp [lift, Set.subset_def]
  · intro h
    refine ⟨{t : H | ({t} : Set H) ∈ D}, Set.ext fun T => ?_⟩
    simpa only [lift, Set.mem_ofPred_eq, Set.subset_def] using h T

/-- Finite sets of observations drawn from the executions in `T`. -/
def samples (E : H → Set I) (T : Set H) : Set (Set I) :=
  {F | F.Finite ∧ F ⊆ seen E T}

theorem lift_safety_iff (E : H → Set I) (P : Set H) :
    Safety (samples E) (lift P) ↔ Safety E P := by
  constructor
  · intro hs t ht
    obtain ⟨F, ⟨hf, hF⟩, hn⟩ := hs {t} (fun h => ht (h rfl))
    obtain ⟨i, hi, hbad⟩ := Set.not_subset.mp
      (show ¬ F ⊆ seen E P from fun h => hn ⟨P, Set.Subset.rfl, hf, h⟩)
    obtain ⟨_, rfl, hti⟩ := hF hi
    exact ⟨i, hti, hbad⟩
  · intro hs T ht
    obtain ⟨t, hT, hp⟩ := Set.not_subset.mp ht
    obtain ⟨i, hi, hn⟩ := hs t hp
    refine ⟨{i}, ⟨Set.finite_singleton _, Set.singleton_subset_iff.mpr ⟨t, hT, hi⟩⟩, ?_⟩
    rintro ⟨U, hu, _, hf⟩
    exact hn (seen_mono E hu (hf (Set.mem_singleton i)))

theorem lift_liveness_iff (E : H → Set I) (P : Set H) :
    Liveness (samples E) (lift P) ↔ Liveness E P := by
  constructor
  · intro hl t i hi
    obtain ⟨U, hu, _, hF⟩ := hl {t} (show {i} ∈ samples E {t} from
      ⟨Set.finite_singleton _, Set.singleton_subset_iff.mpr ⟨t, rfl, hi⟩⟩)
    exact seen_mono E hu (hF (Set.mem_singleton i))
  · intro hl T F hF
    refine ⟨P, Set.Subset.rfl, hF.1, fun _ hi => ?_⟩
    obtain ⟨t, _, ht⟩ := hF.2 hi
    exact hl t ht

/-- The bound is chosen once for the entire family. -/
def boundedPayment : Set (Set (Trace Bool)) := {T | ∃ d, T ⊆ byDeadline d}

/-- Even though no finite sample can refute a common bound, the entire
collection of possible finite records determines whether one exists. -/
theorem bounded_preserved {T U : Set (Trace Bool)} (he : seen prefixes T = seen prefixes U) :
    T ∈ boundedPayment ↔ U ∈ boundedPayment := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (safety_iff_preserved ..).mp (deadline_safety d) T U he hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, (safety_iff_preserved ..).mp (deadline_safety d) U T he.symm hd⟩

/-- A finite collection of payment records always fits a common deadline. -/
theorem bounded_live : Liveness (samples prefixes) boundedPayment := by
  intro T F hF
  obtain ⟨d, hd⟩ := (hF.1.image Sigma.fst).bddAbove
  refine ⟨byDeadline (d+1), ⟨_, Set.Subset.rfl⟩, hF.1, fun i hi => ?_⟩
  obtain ⟨t, _, n, rfl⟩ := hF.2 hi
  have hn : n ≤ d := hd (Set.mem_image_of_mem Sigma.fst hi)
  obtain ⟨u, ⟨j, hj, hu⟩, hi'⟩ := pay_next t n
  exact ⟨u, ⟨j, Nat.lt_of_lt_of_le hj (Nat.succ_le_succ hn), hu⟩, hi'⟩

/-- Every paying trace has its own bound, but all such traces together
admit the unpaid trace as an observationally indistinguishable addition. -/
theorem bounded_not_lift : ¬ ∃ P, boundedPayment = lift P := by
  intro h
  have hall : eventuallyPaid ∈ boundedPayment := by
    refine ((lift_iff _).mp h eventuallyPaid).mpr ?_
    rintro t ⟨j, hj⟩
    exact ⟨j+1, Set.singleton_subset_iff.mpr ⟨j, Nat.lt_succ_self _, hj⟩⟩
  have hh := (robust_payment_iff eventuallyPaid).mpr hall
  have bad := hh (hull prefixes eventuallyPaid) (seen_hull ..)
    (show unpaid ∈ hull prefixes eventuallyPaid from payment_live unpaid)
  exact bad.elim fun _ he => Bool.false_ne_true he

/-- Restrict a refutation to at most k finite records. -/
def atMost (E : H → Set I) (k : ℕ) (T : Set H) : Set (Set I) :=
  {F ∈ samples E T | F.ncard ≤ k}

section Policy

variable {A J X : Type*}

/-- One response per observed label must work in all executions carrying it. -/
def uniform (v : H → J) (L : H → Set X) : Set (Set H) :=
  {T | Policy.Feasible v L T Set.univ}

/-- A failed uniform policy with m possible responses has a refutation
by at most m records, if an auditor can certify the actor's label and
the failure of a given response together. -/
theorem uniform_safety [Finite X] [Nonempty X] (E : H → Set I) (v : H → J) (L : H → Set X)
    (cert : ∀ t x, x ∉ L t → ∃ i ∈ E t, ∀ u, i ∈ E u → v u = v t ∧ x ∉ L u) :
    Safety (atMost E (Nat.card X)) (uniform v L) := by
  intro T hT
  change ¬ Policy.Feasible v L T Set.univ at hT
  rw [Policy.feasible_iff] at hT
  push Not at hT
  obtain ⟨i, _, h⟩ := hT
  choose w hw he hn using fun x => h x (Set.mem_univ _)
  choose f hf hc using fun x => cert (w x) x (hn x)
  have fin := Set.finite_univ (α := X)
  refine ⟨f '' Set.univ, ⟨⟨fin.image _, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨w x, hw x, hf x⟩
  · exact (Set.ncard_image_le fin).trans (Set.ncard_univ X).le
  · rintro ⟨U, hu, ⟨_, hF⟩, _⟩
    have obs (x : X) : ∃ u ∈ U, v u = i ∧ x ∉ L u := by
      obtain ⟨u, hU, hi⟩ := hF (Set.mem_image_of_mem f (Set.mem_univ x))
      exact ⟨u, hU, (hc x u hi).1.trans (he x), (hc x u hi).2⟩
    obtain ⟨u, hU, heq, _⟩ := obs (Classical.arbitrary X)
    obtain ⟨x, _, hx⟩ := (Policy.feasible_iff ..).mp hu i ⟨u, hU, heq⟩
    obtain ⟨t, ht, heq', hn'⟩ := obs x
    exact hn' (hx t ht heq')

/-- In the decision table model the first entry contains the full case.
The actor sees only v, while an auditor sees the entry itself. -/
theorem table_safety [Finite X] [Nonempty X] (v : A → J) (L : A → Set X) :
    Safety (atMost prefixes (Nat.card X))
      (uniform (fun t : Trace A => v (t 0)) (fun t => L (t 0))) := by
  refine uniform_safety _ _ _ fun t x hx => ⟨take t 1, Set.mem_range_self _, ?_⟩
  intro u hi
  have he := agrees hi 0 (Nat.zero_lt_succ _)
  exact ⟨congrArg v he.symm, he ▸ hx⟩

end Policy
end Normative.Hyperproperty
