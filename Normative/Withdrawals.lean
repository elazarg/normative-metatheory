module

public import Normative.Release

/-! Chapter 3. Each item in a claim's nonempty ground set suffices alone.
Invert the release observations once for profiles, then use the same
theorem on the complementary experiment of losing every ground. -/

@[expose] public section

namespace Normative.Release
open Finset

/-- The underlying account is the one on the full record. -/
structure File (C I E : Type*) extends Account C E where
  grounds : C → Finset I
  supported : ∀ c ∈ live, (grounds c).Nonempty

namespace File
variable {C D I E : Type*} [DecidableEq I] [DecidableEq E]
  (a : File C I E) (b : File D I E)

def admitted (B : Finset I) : Account C E :=
  { a.toAccount with live := a.live.filter fun c ↦ ¬ Disjoint (a.grounds c) B }

/-- Within one release profile, regard admitting an item as removing
a claim from the stock of unsupported claims. -/
def missing (L : Finset E) : Account C I :=
  ⟨a.live.filter (fun c ↦ a.profile c = L), a.grounds, a.demand⟩

theorem partition (L : Finset E) (B : Finset I) :
    grouped (a.admitted B) L + remaining (a.missing L) B = grouped a.toAccount L := by
  change (∑ c ∈ (a.live.filter fun c ↦ ¬ Disjoint (a.grounds c) B)
      with a.profile c = L, a.demand c) +
    (∑ c ∈ (a.live.filter fun c ↦ a.profile c = L)
      with Disjoint (a.grounds c) B, a.demand c) = _
  rw [filter_comm, add_comm, sum_filter_add_sum_filter_not]
  rfl

variable [Fintype I] [Fintype E]

omit [DecidableEq E] [Fintype E] in
theorem full : a.admitted univ = a.toAccount := by
  have live : ∀ c ∈ a.live, ¬ Disjoint (a.grounds c) univ := by
    intro c hc
    obtain ⟨i, hi⟩ := a.supported c hc
    exact fun h ↦ disjoint_left.mp h hi (mem_univ _)
  simp [admitted, filter_true_of_mem live]

/-- All item and release tests determine precisely the total demand for
each *pair* of a release profile and a ground set. -/
theorem observations_iff :
    (∀ B W n, remaining (a.admitted B) W ≤ n ↔ remaining (b.admitted B) W ≤ n) ↔
      ∀ L, grouped (a.missing L) = grouped (b.missing L) := by
  simp_rw [Release.observations_iff, ← remaining_eq_iff (a.missing _) (b.missing _)]
  constructor
  · intro h L
    have all := h univ
    rw [full, full] at all
    funext B
    apply Nat.add_left_cancel (n := grouped (a.admitted B) L)
    rw [partition, h B, partition, all]
  · intro h B
    funext L
    have total : grouped a.toAccount L = grouped b.toAccount L := by
      simpa [remaining, missing, grouped] using congrFun (h L) ∅
    apply Nat.add_right_cancel (m := remaining (a.missing L) B)
    rw [partition, h L, partition, total]

end File
end Normative.Release
