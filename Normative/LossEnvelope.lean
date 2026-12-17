module

public import Normative.Recovery
public import Mathlib.Order.Lattice.Nat

/-! Partial and interval observations of losses into one record.
The shortest paths propagate each upper bound to every other record.
One explanation attains all the resulting upper bounds together. -/

@[expose] public section

namespace Normative.Recovery
open Finset

variable {P C : Type*} [Preorder P] {f : P → ℕ} {x y z : P} {m n : ℕ}

theorem Path.append (a : Path f x y m) (b : Path f y z n) : Path f x z (m + n) := by
  induction a with
  | refl => rwa [Nat.zero_add]
  | up h _ ih => exact .up h (ih b)
  | down h _ ih => rw [Nat.add_assoc]; exact .down h (ih b)

variable [OrderBot P]

theorem distance_triangle (f : P → ℕ) (x y z : P) :
    distance f x z ≤ distance f x y + distance f y z :=
  ((shortest f x y).append (shortest f y z)).bound

theorem Explains.loss_le_add [DecidableEq C] {A : P → Finset C} (ha : Explains f A)
    (x q y : P) :
    #(A x \ A y) ≤ distance f x q + #(A q \ A y) := by
  have sub : A x \ A y ⊆ (A x \ A q) ∪ (A q \ A y) := by
    simp only [subset_iff, mem_sdiff, mem_union]
    grind
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (ha.bounds x q).2 _))

/-- At x we may go directly to y, or pay the charge to q and then
use the supplied upper bound u q. -/
noncomputable def lossEnvelope (f : P → ℕ) (y : P) (u : P → ℕ) (x : P) : ℕ :=
  sInf {n | n = distance f x y ∨ ∃ q, n = distance f x q + u q}

variable {u : P → ℕ}

theorem le_lossEnvelope_iff :
    n ≤ lossEnvelope f y u x ↔
      n ≤ distance f x y ∧ ∀ q, n ≤ distance f x q + u q := by
  unfold lossEnvelope
  constructor
  · intro h
    exact ⟨h.trans (Nat.sInf_le (.inl rfl)),
      fun q ↦ h.trans (Nat.sInf_le (.inr ⟨q, rfl⟩))⟩
  · rintro ⟨direct, via⟩
    exact (Nat.sInf_mem (s := {k | k = distance f x y ∨ ∃ q, k = distance f x q + u q})
      ⟨_, .inl rfl⟩).elim (fun eq ↦ eq.symm ▸ direct) (fun ⟨q, eq⟩ ↦ eq.symm ▸ via q)

theorem Explains.loss_le_envelope [DecidableEq C] {A : P → Finset C} (ha : Explains f A)
    (cap : ∀ q, #(A q \ A y) ≤ u q) (x : P) : #(A x \ A y) ≤ lossEnvelope f y u x :=
  le_lossEnvelope_iff.mpr ⟨(ha.bounds x y).2,
    fun q ↦ (ha.loss_le_add x q y).trans (Nat.add_le_add_left (cap q) _)⟩

theorem lossEnvelope_le (f u : P → ℕ) (y x : P) : lossEnvelope f y u x ≤ u x := by
  have h := (le_lossEnvelope_iff.mp (le_refl (lossEnvelope f y u x))).2 x
  have z := (Path.refl (f := f) x).bound
  omega

theorem lossEnvelope_triangle (f u : P → ℕ) (y x q : P) :
    lossEnvelope f y u x ≤ distance f x q + lossEnvelope f y u q := by
  rw [Nat.add_comm, ← Nat.sub_le_iff_le_add, le_lossEnvelope_iff]
  obtain ⟨direct, via⟩ := le_lossEnvelope_iff.mp (le_refl (lossEnvelope f y u x))
  constructor
  · have := distance_triangle f x q y
    omega
  · intro p
    have := distance_triangle f x q p
    specialize via p
    omega

/-- The ordinary counting bounds are the only requirements on the caps.
Every propagated cap can be attained in the same explanation. -/
theorem realize_lossEnvelope (hf : Monotone f) (cap : ∀ p, f p - f y ≤ u p) :
    ∃ A : P → Finset (ℕ ⊕ ℕ), Explains f A ∧
      ∀ p, #(A p \ A y) = lossEnvelope f y u p := by
  let g := lossEnvelope f y u
  have direct (p) : g p ≤ distance f p y := (le_lossEnvelope_iff.mp (le_refl (g p))).1
  have bound (p) : g p ≤ f p := (direct p).trans (distance_le_count ..)
  have steps (p q : P) (le : p ≤ q) : g p ≤ g q ∧ f p - g p ≤ f q - g q := by
    have up : g p ≤ distance f p q + g q := lossEnvelope_triangle ..
    have down : g q ≤ distance f q p + g p := lossEnvelope_triangle ..
    have := hf le
    have hu := (Path.up le (Path.refl (f := f) q)).bound
    have hd := (Path.down le (Path.refl (f := f) p)).bound
    omega
  have initial : Explains f (fun p ↦ range (f p)) := ⟨range_mono.comp hf, fun _ ↦ card_range _⟩
  have low (p q) := (initial.bounds p q).1.trans (initial.bounds p q).2
  have fits (p) : f p - f y ≤ g p := by
    refine le_lossEnvelope_iff.mpr ⟨low p y, fun q ↦ ?_⟩
    have := low p q
    have := cap q
    omega
  obtain ⟨A, ha, loss⟩ := realize_split bound steps
  have zero := Nat.eq_zero_of_le_zero ((direct y).trans (Path.refl y).bound)
  exact ⟨A, ha, fun p ↦ loss p y zero (fits p)⟩

/-- A common target turns interval feasibility into individual and
pairwise tests. An unmeasured entry may use the interval [0, f p]. -/
theorem loss_intervals_iff (hf : Monotone f) (y : P) (l u : P → ℕ) :
    (∃ A : P → Finset (ℕ ⊕ ℕ), Explains f A ∧
      ∀ p, l p ≤ #(A p \ A y) ∧ #(A p \ A y) ≤ u p) ↔
    ∀ p, f p - f y ≤ u p ∧ l p ≤ distance f p y ∧
      ∀ q, l p ≤ distance f p q + u q := by
  constructor
  · rintro ⟨A, ha, ok⟩ p
    exact ⟨(ha.bounds p y).1.trans (ok p).2, le_lossEnvelope_iff.mp
      ((ok p).1.trans (ha.loss_le_envelope (fun q ↦ (ok q).2) p))⟩
  · intro h
    obtain ⟨A, ha, losses⟩ := realize_lossEnvelope hf (fun p ↦ (h p).1)
    exact ⟨A, ha, fun p ↦ by
      rw [losses]
      exact ⟨le_lossEnvelope_iff.mpr (h p).2, lossEnvelope_le ..⟩⟩

end Normative.Recovery
