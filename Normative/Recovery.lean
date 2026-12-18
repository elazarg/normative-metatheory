module

public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Find

/-! Chapter 3. How many of the claims present at one record can be
absent at another? Records are ordered by inclusion, but any preorder
with a least element suffices. Each claim in the chosen profile costs one unit. -/

@[expose] public section

namespace Normative.Recovery

open Finset

variable {P C : Type*} [Preorder P] {f : P → ℕ} {x y : P} {n : ℕ}

/-- A path may move either way along a comparison. Charge only downward steps. -/
inductive Path (f : P → ℕ) : P → P → ℕ → Prop where
  /-- Staying at a record costs nothing. -/
  | refl (p : P) : Path f p p 0
  /-- An upward step adds no charge. -/
  | up {p q y n} : p ≤ q → Path f q y n → Path f p y n
  /-- A downward step costs the decrease in the observed count. -/
  | down {p q y n} : p ≤ q → Path f p y n → Path f q y (f q - f p + n)

/-- An explanation uses one set of claim identities across all records. -/
def Explains (f : P → ℕ) (A : P → Finset C) : Prop :=
  Monotone A ∧ ∀ p, (A p).card = f p

theorem Path.loss_le [DecidableEq C] {A : P → Finset C} (path : Path f x y n)
    (hA : Explains f A) : (A x \ A y).card ≤ n := by
  induction path with
  | refl => simp
  | up h _ ih => exact (card_le_card (sdiff_subset_sdiff_left _ (hA.1 h))).trans ih
  | @down p q z k h _ ih =>
    have hi : (A z ∩ A p).card ≤ (A z ∩ A q).card :=
      card_le_card (inter_subset_inter_left (hA.1 h))
    rw [card_sdiff, hA.2] at ih ⊢
    omega

theorem explains_range (hf : Monotone f) : Explains f (fun p ↦ range (f p)) :=
  ⟨range_mono.comp hf, fun _ ↦ card_range _⟩

variable [OrderBot P]

theorem path_exists (f : P → ℕ) (x y : P) : ∃ k, Path f x y k :=
  ⟨_, .down (bot_le : ⊥ ≤ x) (.up bot_le (.refl y))⟩

/-- Least charge from x to y. Direction matters. -/
noncomputable def distance (f : P → ℕ) (x y : P) : ℕ := by
  classical
  exact Nat.find (path_exists f x y)

theorem shortest (f : P → ℕ) (x y : P) : Path f x y (distance f x y) := by
  classical
  exact Nat.find_spec (path_exists f x y)

theorem Path.bound (path : Path f x y n) : distance f x y ≤ n := by
  classical
  exact Nat.find_min' (path_exists f x y) path

@[simp] theorem distance_self (f : P → ℕ) (x : P) : distance f x x = 0 :=
  Nat.eq_zero_of_le_zero (Path.refl x).bound

theorem distance_le_count (f : P → ℕ) (x y : P) : distance f x y ≤ f x := by
  have path : Path f x y (f x - f ⊥ + 0) := .down bot_le (.up bot_le (.refl y))
  exact path.bound.trans (Nat.sub_le _ _)

theorem Explains.bounds [DecidableEq C] {A : P → Finset C} (hA : Explains f A) (x y : P) :
    f x - f y ≤ (A x \ A y).card ∧ (A x \ A y).card ≤ distance f x y := by
  refine ⟨?_, (shortest f x y).loss_le hA⟩
  rw [← hA.2, ← hA.2]
  exact le_card_sdiff _ _

theorem sub_le_distance (hf : Monotone f) (x y : P) : f x - f y ≤ distance f x y :=
  let h := (explains_range hf).bounds x y
  h.1.trans h.2

omit [OrderBot P] in
/-- Number two disjoint groups separately. If the first is absent at y
and the second fits there, exactly the first group is lost from x. -/
theorem realize_split {g : P → ℕ} (g_le : ∀ p, g p ≤ f p)
    (steps : ∀ p q : P, p ≤ q → g p ≤ g q ∧ f p - g p ≤ f q - g q) :
    ∃ A : P → Finset (ℕ ⊕ ℕ), Explains f A ∧
      ∀ x y, g y = 0 → f x - f y ≤ g x → (A x \ A y).card = g x := by
  let h := fun p => f p - g p
  let A := fun p => (range (g p)).disjSum (range (h p))
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro p q hpq
    exact disjSum_mono (range_mono (steps p q hpq).1) (range_mono (steps p q hpq).2)
  · intro p
    simp only [A, card_disjSum, card_range]
    exact Nat.add_sub_of_le (g_le p)
  · intro x y gy lo
    have hh : h x ≤ h y := by
      simp only [h, gy, Nat.sub_zero]
      omega
    have loss : A x \ A y = (range (g x)).disjSum (∅ : Finset ℕ) := by
      ext (i | i)
      · simp [A, gy]
      · simpa [A] using (show i < h x → i < h y from fun hi ↦ hi.trans_le hh)
    rw [loss, card_disjSum, card_range, card_empty, Nat.add_zero]

/-- Every loss between the counting bound and the least path charge occurs.
The two summands label two disjoint groups of claims, each numbered by
order of appearance. Restricting the labels to those used at a greatest
record, when present, gives a finite universe of the observed size. -/
theorem sharp_bounds (hf : Monotone f) (x y : P) (t : ℕ) :
    (∃ A : P → Finset (ℕ ⊕ ℕ), Explains f A ∧ (A x \ A y).card = t) ↔
      f x - f y ≤ t ∧ t ≤ distance f x y := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact hA.bounds x y
  rintro ⟨hlo, hhi⟩
  let g := fun p => min t (distance f p y)
  let h := fun p => f p - g p
  have g_le (p) : g p ≤ f p := (min_le_right _ _).trans (distance_le_count f p y)
  have steps (p q : P) (hpq : p ≤ q) : g p ≤ g q ∧ h p ≤ h q := by
    have up := (Path.up hpq (shortest f q y)).bound
    have down := (Path.down hpq (shortest f p y)).bound
    have inc := hf hpq
    dsimp [h, g]
    omega
  obtain ⟨A, hA, loss⟩ := realize_split g_le steps
  have gx : g x = t := min_eq_left hhi
  have gy : g y = 0 := by simp [g]
  exact ⟨A, hA, (loss x y gy (gx.symm ▸ hlo)).trans gx⟩

/-- One explanation realizes the worst possible loss for the specified pair. -/
theorem exists_loss_eq_distance (hf : Monotone f) (x y : P) :
    ∃ A : P → Finset (ℕ ⊕ ℕ), Explains f A ∧ #(A x \ A y) = distance f x y :=
  (sharp_bounds hf x y _).mpr ⟨sub_le_distance hf x y, le_rfl⟩

/-- The zero-cost comparisons are precisely the inclusions forced by the counts. -/
theorem forced_subset_iff (hf : Monotone f) (x y : P) :
    (∀ (C : Type) (A : P → Finset C), Explains f A → A x ⊆ A y) ↔ distance f x y = 0 := by
  constructor
  · intro h
    obtain ⟨A, hA, hcard⟩ := exists_loss_eq_distance hf x y
    rw [← hcard, sdiff_eq_empty_iff_subset.mpr (h _ A hA), card_empty]
  · intro hd C A hA
    classical
    simpa [hd, sdiff_eq_empty_iff_subset] using (hA.bounds x y).2

end Normative.Recovery
