module

public import Normative.Authority

/-!
# What can reveal that an attempt counted?

The recorded output is any fixed function of the stock. For the permanent
grant test we require a monotone readout, for example the set of live
duties. Lists have the newest event at the head.
-/

@[expose] public section

namespace Normative.Charter

open Set

variable {E N Y : Type*} (c : Charter E N) {B L : Set N} {g : N} {w v : List E}

theorem stock_append (B : Set N) (v w : List E) :
    c.stock B (v ++ w) = c.stock (c.stock B w) v := by
  induction v with
  | nil => rfl
  | cons e v ih => rw [List.cons_append, stock, stock, ih]

theorem authorized_append (B : Set N) (v w : List E) :
    c.authorized B (v ++ w) ↔ c.authorized B w ∧ c.authorized (c.stock B w) v := by
  induction v with
  | nil => simp [authorized]
  | cons e v ih => rw [List.cons_append, authorized, authorized, ih,
      stock_append, and_assoc]

/-- Rejection leaves every continuation unchanged. This uses the fixed
inputs of a charter, in addition to inertia. -/
theorem enabled_of_future_change (read : Set N → Y) {e : E}
    (h : read (c.stock B (v ++ e :: w)) ≠ read (c.stock B (v ++ w))) :
    c.enabled e (c.stock B w) := by
  by_contra hn
  rw [stock_append, c.stock_append B v w, stock, update, ite_eq_right hn] at h
  exact h rfl

/-- Monotonicity applies along a fully authorized word. On attempted
words the larger stock could enable an extra, destructive transition. -/
theorem authorized_mono (h : c.authorized B w) (sub : B ⊆ L) :
    c.authorized L w ∧ c.stock B w ⊆ c.stock L w := by
  induction w with
  | nil => exact ⟨trivial, sub⟩
  | cons e w ih =>
    obtain ⟨prior, le⟩ := ih h.1
    have en : c.enabled e (c.stock L w) := by
      obtain ⟨n, hn, hg⟩ := h.2
      exact ⟨n, le hn, hg⟩
    refine ⟨⟨prior, en⟩, ?_⟩
    rw [stock, stock, update, ite_eq_left h.2, update, ite_eq_left en]
    rintro n ⟨k, hk, hn⟩
    exact ⟨k, le hk, hn⟩

/-- A permanent token transmits itself through every authorized event. -/
def Permanent (g : N) : Prop := ∀ e, g ∈ c.sends e g

theorem persists (pg : c.Permanent g) (hg : g ∈ B) (w : List E) :
    g ∈ c.stock B w := by
  induction w with
  | nil => exact hg
  | cons e w ih =>
    rw [stock, update]
    split
    · exact ⟨g, ih, pg e⟩
    · exact ih

/-- The suffix is authorized even when some earlier attempts failed. -/
theorem permanent_suffix (pg : c.Permanent g) (hg : g ∈ B)
    (hv : c.authorized {g} v) (w : List E) :
    c.authorized (c.stock B w) v ∧ c.stock {g} v ⊆ c.stock B (v ++ w) := by
  rw [stock_append]
  exact c.authorized_mono hv (singleton_subset_iff.mpr (c.persists pg hg w))

/-- Generate words using only the observed table at the permanent basis.
Concatenation of two authorized words uses persistence of the founder. -/
inductive Forced (a : List E → Y) : List E → Prop where
  /-- The empty word is always authorized. -/
  | empty : Forced a []
  /-- Concatenate two words forced at the permanent basis. -/
  | concat {w v : List E} : Forced a w → Forced a v → Forced a (v ++ w)
  /-- A detectable change forces authorization of the newest event. -/
  | change {w v : List E} {e : E} : Forced a w → a (v ++ e :: w) ≠ a (v ++ w) → Forced a (e :: w)

theorem forced_authorized (read : Set N → Y) (pg : c.Permanent g)
    (h : Forced (read ∘ c.stock {g}) w) : c.authorized {g} w := by
  induction h with
  | empty => trivial
  | concat _ _ hw hv =>
    exact (c.authorized_append ..).mpr ⟨hw, (c.permanent_suffix pg (mem_singleton g) hv _).1⟩
  | change _ h hw => exact ⟨hw, c.enabled_of_future_change read h⟩

/-- Any missing output along such a suffix refutes the whole explanation. -/
theorem forced_bound [Preorder Y] {read : Set N → Y} (hm : Monotone read)
    (pg : c.Permanent g) (hg : g ∈ B) (h : Forced (read ∘ c.stock {g}) v) (w : List E) :
    read (c.stock {g} v) ≤ read (c.stock B (v ++ w)) :=
  hm (c.permanent_suffix pg hg (c.forced_authorized read pg h) w).2

end Normative.Charter
