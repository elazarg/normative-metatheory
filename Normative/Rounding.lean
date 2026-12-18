module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A finite obstruction bound for whole claims

Columns encode a single claim. The leading coordinate is accounted for
separately by the total n. Fractional weights may be taken over any
linearly ordered field, in particular the rationals or the reals.
-/

@[expose] public section

namespace Normative.Rounding
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {I X : Type} [Fintype X] {w : X → K} {n : ℕ} {b : I → ℤ}
  {legal : (I → ℤ) → Prop} {p : X → I → ℤ}

/-- A whole table is a sum of n legal patterns with repetition. -/
inductive Whole (legal : (I → ℤ) → Prop) : ℕ → (I → ℤ) → Prop where
  /-- The empty sum has zero total and zero counts. -/
  | zero : Whole legal 0 0
  /-- Adding a legal column increases the total by one. -/
  | add {n b a} : Whole legal n b → legal a → Whole legal (n + 1) (b + a)

/-- The weighted sum of a single coordinate equals the recorded integer. -/
def Count (w : X → K) (a : X → ℤ) (r : ℤ) : Prop := ∑ x, w x * a x = (r : K)

/-- A weighted family of legal columns reproducing the total and each observed count. -/
structure Mixture (legal : (I → ℤ) → Prop) (n : ℕ) (b : I → ℤ)
    (w : X → K) (p : X → I → ℤ) : Prop where
  /-- Each column is legal, including those of zero weight. -/
  allowed : ∀ x, legal (p x)
  /-- Weights cannot cancel by taking negative values. -/
  nonneg : ∀ x, 0 ≤ w x
  /-- The weights sum to the number of claims. -/
  total : ∑ x, w x = (n : K)
  /-- The columns reproduce each prescribed coordinate. -/
  counts : ∀ i, Count w (fun x ↦ p x i) (b i)

/-- Some finite mixture over `K` realizes the table. -/
def Fractional (K : Type) [Field K] [LinearOrder K]
    (legal : (I → ℤ) → Prop) (n : ℕ) (b : I → ℤ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (w : X → K) (p : X → I → ℤ), Mixture legal n b w p

/-- Every fractionally feasible table of total `n` admits a whole realization. -/
def Rounds (K : Type) [Field K] [LinearOrder K]
    (legal : (I → ℤ) → Prop) (n : ℕ) : Prop :=
  ∀ b, Fractional K legal n b → Whole legal n b

/-- An integer equal to zero or one. -/
def Bit (a : ℤ) := 0 ≤ a ∧ a ≤ 1
/-- All coordinates of all legal columns are bits. -/
def Binary (legal : (I → ℤ) → Prop) := ∀ a, legal a → ∀ i, Bit (a i)

namespace Count

variable {a c : X → ℤ} {r s : ℤ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sub (h : Count w a r) (g : Count w c s) :
    Count w (fun x ↦ a x - c x) (r - s) := by
  simp only [Count, Int.cast_sub, mul_sub, sum_sub_distrib] at *
  rw [h, g]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem one (h : ∑ x, w x = (n : K)) : Count w (fun _ ↦ 1) n := by simpa [Count]

/-- If the weighted total of a bit is integral, any positively weighted
pattern contributes at most that total, even if its weight is tiny. -/
theorem take (h : Count w a r) (bits : ∀ x, Bit (a x)) (hw : ∀ x, 0 ≤ w x)
    {u : X} (hu : 0 < w u) : a u ≤ r := by
  have nn (x) (_ : x ∈ univ) : 0 ≤ w x * (a x : K) :=
    mul_nonneg (hw x) (by exact_mod_cast (bits x).1)
  have pos : 0 ≤ (r : K) := by rw [← show _ = (r : K) from h]; exact sum_nonneg nn
  have nonneg : 0 ≤ r := by exact_mod_cast pos
  by_cases ha : a u = 0
  · omega
  have hp : 0 < a u := lt_of_le_of_ne (bits u).1 (Ne.symm ha)
  have hr : 0 < (r : K) := by
    rw [← show _ = (r : K) from h]
    exact sum_pos' nn ⟨u, mem_univ _, mul_pos hu (by exact_mod_cast hp)⟩
  have : 0 < r := by exact_mod_cast hr
  have := (bits u).2
  omega

theorem residual (h : Count w a r) (bits : ∀ x, Bit (a x)) (hw : ∀ x, 0 ≤ w x)
    (sum : ∑ x, w x = (n : K)) {u : X} (hu : 0 < w u) :
    0 ≤ r - a u ∧ r - a u ≤ (n : ℤ) - 1 := by
  have lo := h.take bits hw hu
  have hi := ((one sum).sub h).take (fun x ↦ by
    have := bits x
    unfold Bit at *
    omega) hw hu
  omega

end Count

theorem Mixture.positive (h : Mixture legal n b w p) (hn : 0 < n) : ∃ u, 0 < w u := by
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ x, w x ≠ 0 by rw [h.total]; exact_mod_cast hn.ne')
  exact ⟨u, (h.nonneg u).lt_of_ne hu.symm⟩

theorem zero_rounds : Rounds K legal 0 := by
  rintro b ⟨X, _, w, p, h⟩
  have eq := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ h.nonneg i)).mp
    (h.total.trans Nat.cast_zero)
  have hb : b = 0 := by
    funext i
    simpa [Count, fun x ↦ eq x (mem_univ x), eq_comm] using h.counts i
  rw [hb]
  exact .zero

theorem one_rounds (binary : Binary legal) : Rounds K legal 1 := by
  rintro b ⟨X, _, w, p, h⟩
  obtain ⟨u, hu⟩ := h.positive (by decide)
  have eq : b = 0 + p u := by
    rw [zero_add]
    funext i
    have := (h.counts i).residual (fun x ↦ binary _ (h.allowed x) i) h.nonneg h.total hu
    omega
  rw [eq]
  exact .add .zero (h.allowed _)

/-- Normalize, apply Carathéodory and scale back. -/
theorem Fractional.exists_affineIndependent (h : Fractional K legal n b) (hn : 0 < n) :
    ∃ (X : Type) (_ : Fintype X) (w : X → K) (p : X → I → ℤ),
      Mixture legal n b w p ∧ AffineIndependent K (fun x i ↦ (p x i : K)) := by
  obtain ⟨Y, _, v, a, h⟩ := h
  have pos : 0 < (n : K) := by exact_mod_cast hn
  let col := fun y i ↦ (a y i : K)
  have hull : (fun i ↦ (b i : K) / n) ∈ convexHull K (Set.range col) := by
    apply mem_convexHull_of_exists_fintype (fun y ↦ v y / n) col
    · exact fun y ↦ div_nonneg (h.nonneg _) pos.le
    · simp only [div_eq_mul_inv, ← sum_mul, h.total, mul_inv_cancel₀ pos.ne']
    · exact fun y ↦ Set.mem_range_self y
    · funext i
      rw [Finset.sum_apply (M := fun _ : I ↦ K)]
      simp only [Pi.smul_apply, smul_eq_mul, col, div_mul_eq_mul_div]
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [show ∑ y, v y * (a y i : K) = _ from h.counts i]
  obtain ⟨X, _, z, w, hz, ind, hw, sum, eq⟩ := eq_pos_convex_span_of_mem_convexHull hull
  choose f hf using fun x ↦ hz (Set.mem_range_self x)
  refine ⟨X, inferInstance, fun x ↦ w x * n, fun x ↦ a (f x), ?_, ?_⟩
  · refine ⟨fun _ ↦ h.allowed _, fun x ↦ mul_nonneg (hw x).le pos.le, ?_, ?_⟩
    · rw [← sum_mul, sum, one_mul]
    · intro i
      have he := congrFun eq i
      rw [Finset.sum_apply (M := fun _ : I ↦ K)] at he
      simp only [Pi.smul_apply, smul_eq_mul] at he
      apply (show (∑ x, w x * n * (a (f x) i : K)) = (∑ x, w x * z x i) * n from ?_).trans
      · rw [he, div_mul_cancel₀ _ pos.ne']
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [← hf x, mul_right_comm]
  · rwa [show (fun x i ↦ (a (f x) i : K)) = z from funext hf]

/-- A finite coordinate set bounds the number of columns needed. -/
theorem sparse [Fintype I] (h : Fractional K legal n b) (hn : 0 < n) :
    ∃ (X : Type) (_ : Fintype X) (w : X → K) (p : X → I → ℤ),
      Mixture legal n b w p ∧ AffineIndependent K (fun x i ↦ (p x i : K)) ∧
      Fintype.card X ≤ Fintype.card I + 1 := by
  obtain ⟨X, _, w, p, mix, ind⟩ := h.exists_affineIndependent hn
  exact ⟨X, inferInstance, w, p, mix, ind, ind.card_le_finrank_succ.trans
    (Nat.add_le_add_right ((Submodule.finrank_le _).trans (Module.finrank_pi K).le) _)⟩

/-- If no coefficient is large enough to remove, the complementary
weights have integral total one. Every positive column must then equal
the complementary table, contradicting distinctness. -/
theorem heavy (h : Mixture legal n b w p) (binary : Binary legal)
    (inj : Function.Injective p) (pos : 0 < n) (small : Fintype.card X ≤ n + 1) :
    ∃ u, 1 ≤ w u := by
  by_contra! light
  obtain ⟨u, _⟩ := h.positive pos
  have lt : (n : K) < Fintype.card X := by
    rw [← h.total]
    simpa using sum_lt_sum_of_nonempty (f := w) (g := fun _ ↦ (1 : K))
      (show (univ : Finset X).Nonempty from ⟨u, mem_univ _⟩) (fun x _ ↦ light x)
  have less : n < Fintype.card X := by exact_mod_cast lt
  let v := fun x ↦ 1 - w x
  have hv (x) : 0 < v x := sub_pos.mpr (light x)
  have sum : ∑ x, v x = ((1 : ℕ) : K) := by
    have card : Fintype.card X = n + 1 := by omega
    simp [v, sum_sub_distrib, h.total, card]
  have eq (i : I) (x : X) : p x i = (∑ y, p y i) - b i := by
    have count : Count v (fun y ↦ p y i) ((∑ y, p y i) - b i) := by
      simp only [Count, v, sub_mul, one_mul, sum_sub_distrib, Int.cast_sub, Int.cast_sum]
      rw [show ∑ y, w y * (p y i : K) = _ from h.counts i]
    have := count.residual (fun y ↦ binary _ (h.allowed y) i) (fun y ↦ (hv y).le) sum (hv x)
    omega
  have ss : Subsingleton X := ⟨fun x y ↦ inj (funext fun i ↦ (eq i x).trans (eq i y).symm)⟩
  have := Fintype.card_le_one_iff_subsingleton.mpr ss
  omega

theorem peel (h : Mixture legal (n + 1) b w p) {u : X} (hu : 1 ≤ w u) :
    Fractional K legal n (b - p u) := by
  classical
  let v := fun x ↦ w x - if x = u then 1 else 0
  refine ⟨X, inferInstance, v, p, h.allowed, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = u
    · simpa [v, hx] using sub_nonneg.mpr hu
    · simpa [v, hx] using h.nonneg x
  · simp [v, sum_sub_distrib, h.total]
  · intro i
    simp only [Count, v, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
      Pi.sub_apply, Int.cast_sub]
    rw [show ∑ y, w y * (p y i : K) = _ from h.counts i]
    simp

/-- It suffices to handle totals strictly below the number of coordinates
and the exceptional small totals zero, one and two. -/
theorem rounds_iff [Fintype I] (binary : Binary legal) (two : Rounds K legal 2) :
    (∀ n, Rounds K legal n) ↔ ∀ n, 3 ≤ n → n < Fintype.card I → Rounds K legal n := by
  refine ⟨fun h n _ _ ↦ h n, ?_⟩
  intro finite n
  induction n with
  | zero => exact zero_rounds
  | succ n ih =>
    by_cases lo : 3 ≤ n + 1
    · by_cases hi : n + 1 < Fintype.card I
      · exact finite (n + 1) lo hi
      intro b frac
      obtain ⟨X, _, w, p, h, inj, small⟩ := sparse frac (Nat.succ_pos n)
      obtain ⟨u, hu⟩ := heavy h binary (fun _ _ he ↦ inj.injective (by simp only [he]))
        (Nat.succ_pos n) (by omega)
      have all := Whole.add (ih _ (peel h hu)) (h.allowed u)
      rwa [sub_add_cancel] at all
    · rcases (show n + 1 = 1 ∨ n + 1 = 2 by omega) with e | e
      · rw [e]
        exact one_rounds binary
      · rw [e]
        exact two

/-- Affine independence also removes any distinction between real
and rational feasibility. Project onto the rational subspace. The
projection preserves all integral equations, so uniqueness forces each
projected weight to be the original nonnegative weight. -/
theorem rational_iff (hn : 0 < n) :
    Fractional K legal n b ↔ Fractional ℚ legal n b := by
  constructor
  · intro h
    obtain ⟨X, _, w, p, mix, ind⟩ := h.exists_affineIndependent hn
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ K)
      (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
    have fix (a : ℚ) : r (a : K) = a := LinearMap.congr_fun hr a
    have ints (z : ℤ) : r (z : K) = z := by simpa using fix z
    have total : ∑ x, r (w x) = (n : ℚ) := by
      rw [← map_sum, mix.total]
      simpa using fix n
    have counts (i : I) : ∑ x, r (w x) * (p x i : ℚ) = (b i : ℚ) := by
      have he := congrArg r (show ∑ x, w x * (p x i : K) = _ from mix.counts i)
      rw [map_sum, ints] at he
      refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) he
      rw [mul_comm, mul_comm (w x), ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
    let v := fun x ↦ (r (w x) : K)
    have total' : ∑ x, v x = ∑ x, w x := by
      rw [mix.total]
      dsimp [v]
      exact_mod_cast total
    have same : ∀ x, v x = w x := by
      intro x
      apply ind.eq_of_sum_eq_sum total' _ x (mem_univ _)
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
      rw [show ∑ x, w x * (p x i : K) = _ from mix.counts i]
      exact_mod_cast counts i
    exact ⟨X, inferInstance, fun x ↦ r (w x), p, mix.allowed, fun x ↦
      (Rat.cast_nonneg (K := K)).mp ((mix.nonneg x).trans (same x).ge), total, counts⟩
  · rintro ⟨X, _, w, p, mix⟩
    refine ⟨X, inferInstance, fun x ↦ (w x : K), p, mix.allowed, fun x ↦
      Rat.cast_nonneg.mpr (mix.nonneg x), ?_, ?_⟩
    · exact_mod_cast mix.total
    · intro i
      simp only [Count]
      exact_mod_cast (show ∑ x, w x * (p x i : ℚ) = (b i : ℚ) from mix.counts i)

section Ordered

variable {P E : Type} [Preorder P] (edge : E → P × P)

/-- One upper set and its directed losses. The two coordinates of an
edge specify source and target respectively. -/
def Pattern (a : P ⊕ E → ℤ) : Prop :=
  (∀ x, Bit (a (.inl x))) ∧ Monotone (fun x ↦ a (.inl x)) ∧
  ∀ e, a (.inr e) = if a (.inl (edge e).1) = 1 ∧ a (.inl (edge e).2) = 0 then 1 else 0

theorem binary_pattern : Binary (Pattern edge) := by
  rintro a ha (x | e)
  · exact ha.1 x
  · rw [ha.2.2 e]
    unfold Bit; split <;> decide

/-- The four cells of a two-record table are the loss and three
other binary differences. They force the loss bit in the residual. -/
private theorem corners {x y z : ℤ} (hx : Bit x) (hy : Bit y) :
    (z = if x = 1 ∧ y = 0 then 1 else 0) ↔
    Bit z ∧ Bit (x - z) ∧ Bit (1 - y - z) ∧ Bit (y - (x - z)) := by
  unfold Bit at *
  split <;> omega

/-- At total two one may take *any* positively weighted column as the
first claim. Every unary or two-record cell still has a legal count. -/
theorem second {b : P ⊕ E → ℤ} {p : X → P ⊕ E → ℤ}
    (h : Mixture (Pattern edge) 2 b w p) {u : X} (hu : 0 < w u) :
    Pattern edge (b - p u) := by
  have remain {a : X → ℤ} {z : ℤ} (count : Count w a z) (bits : ∀ x, Bit (a x)) :
      Bit (z - a u) := by
    have := count.residual bits h.nonneg h.total hu
    unfold Bit
    omega
  have bit (i) : Bit ((b - p u) i) :=
    remain (h.counts i) (fun x ↦ binary_pattern edge _ (h.allowed x) i)
  refine ⟨fun x ↦ bit _, ?_, ?_⟩
  · intro i j le
    have good := remain ((h.counts (.inl j)).sub (h.counts (.inl i))) (by
      intro x
      have ord : p x (.inl i) ≤ p x (.inl j) := (h.allowed x).2.1 le
      have lo := (h.allowed x).1 i
      have hi := (h.allowed x).1 j
      unfold Bit at *
      omega)
    simp only [Pi.sub_apply]
    unfold Bit at good
    omega
  · intro e
    let i : P ⊕ E := .inl (edge e).1
    let j : P ⊕ E := .inl (edge e).2
    let k : P ⊕ E := .inr e
    have cells (x) := (corners ((h.allowed x).1 (edge e).1)
      ((h.allowed x).1 (edge e).2)).mp ((h.allowed x).2.2 e)
    have c := (h.counts i).sub (h.counts k)
    have joint := remain c (fun x ↦ (cells x).2.1)
    have neither := remain (((Count.one h.total).sub (h.counts j)).sub (h.counts k))
      (fun x ↦ (cells x).2.2.1)
    have reverse := remain ((h.counts j).sub c) (fun x ↦ (cells x).2.2.2)
    apply (corners (bit i) (bit j)).mpr
    refine ⟨bit k, ?_⟩
    unfold Bit at joint neither reverse ⊢
    simp only [Pi.sub_apply, k] at joint neither reverse ⊢
    omega

theorem two_rounds : Rounds K (Pattern edge) 2 := by
  rintro b ⟨X, _, w, p, h⟩
  obtain ⟨u, hu⟩ := h.positive (by decide)
  have both := Whole.add (.add .zero (second edge h hu)) (h.allowed u)
  simpa using both

/-- The finite obstruction theorem. Repetitions, reversed pairs and
comparable pairs are allowed as well. -/
theorem ordered_iff [Fintype P] [Fintype E] :
    (∀ n, Rounds K (Pattern edge) n) ↔
      ∀ n, 3 ≤ n → n < Fintype.card P + Fintype.card E → Rounds K (Pattern edge) n := by
  simpa using rounds_iff (binary_pattern edge) (two_rounds (K := K) edge)

/-- Only the finite box of integer vectors in the note needs to be
tested, and rational feasibility suffices even over the reals. -/
theorem finite_test [Fintype P] [Fintype E] :
    (∀ n, Rounds K (Pattern edge) n) ↔
      ∀ n, 3 ≤ n → n < Fintype.card P + Fintype.card E →
        ∀ b, (∀ i, 0 ≤ b i ∧ b i ≤ (n : ℤ)) →
          Fractional ℚ (Pattern edge) n b → Whole (Pattern edge) n b := by
  rw [ordered_iff]
  constructor
  · intro rounds n lo hi b _ frac
    exact rounds n lo hi b ((rational_iff (K := K) (by omega)).mpr frac)
  · intro test n lo hi b frac
    refine test n lo hi b ?_ ((rational_iff (by omega)).mp frac)
    obtain ⟨X, _, w, p, mix⟩ := frac
    obtain ⟨u, hu⟩ := mix.positive (by omega)
    intro i
    have bits := fun x ↦ binary_pattern edge _ (mix.allowed x) i
    have := (mix.counts i).residual bits mix.nonneg mix.total hu
    have bit := bits u
    unfold Bit at bit
    omega

end Ordered
end Normative.Rounding
