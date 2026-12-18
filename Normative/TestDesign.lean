module

public import Normative.Trade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unique minimum collection of fixed evidence and release tests,
given an exact total. Each question returns the number still due. -/

@[expose] public section

namespace Normative.Release.Design
open Finset

/-- Signed multiplicities indexed by ground sets and release profiles. -/
abbrev Table (I E : Type) := Finset I → Finset E → ℤ
/-- For each release set, the family of evidence records to test. -/
abbrev Tests (I E : Type) := Finset E → Finset (Finset I)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {m : ℕ} {d : Tests I E}

/-- Sum of all entries, allowing cancellation. -/
def total (x : Table I E) := ∑ G, ∑ L, x G L
/-- Sum of absolute multiplicities. -/
def size (x : Table I E) := ∑ G, mass (x G)
/-- Remaining multiplicity for each ground set after the releases in `W`. -/
def surviving (x : Table I E) (W : Finset E) := fun G ↦ avoid (x G) W
/-- Total surviving demand supported by the admitted evidence. -/
def answer (x : Table I E) (W : Finset E) := hit (surviving x W)

/-- A nonnegative table of total `m` with no claims lacking grounds. -/
def Account (m : ℕ) (x : Table I E) : Prop :=
  (∀ G L, 0 ≤ x G L) ∧ x ∅ = 0 ∧ total x = m

/-- Agreement on the chosen tests determines an account of known total. -/
def Identifies (m : ℕ) (d : Tests I E) : Prop :=
  ∀ x y, Account m x → Account m y → (∀ W, ∀ B ∈ d W, answer x W B = answer y W B) → x = y

/-- The tests detect every nonzero difference of two admissible accounts. -/
def Detects (m : ℕ) (d : Tests I E) : Prop :=
  ∀ z, z ∅ = 0 → total z = 0 → size z ≤ 2 * m →
    (∀ W, ∀ B ∈ d W, answer z W B = 0) → z = 0

theorem answer_eq (x : Table I E) (W : Finset E) (B : Finset I) :
    answer x W B = ∑ G with ¬Disjoint G B, ∑ L with Disjoint L W, x G L := by
  simp only [answer, hit, surviving, avoid, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro G _
  by_cases h : Disjoint G B <;> simp [h]

omit [DecidableEq I] [DecidableEq E] in
private theorem total_sub (x y : Table I E) : total (x - y) = total x - total y := by
  simp [total, sum_sub_distrib]

private theorem answer_sub (x y : Table I E) (W B) :
    answer (x - y) W B = answer x W B - answer y W B := by
  simp [answer_eq, sum_sub_distrib]

/-- Every bounded, balanced trade is the difference of two actual
accounts. Put the common padding at one allowed pair. -/
theorem identifies_iff [Nonempty I] : Identifies m d ↔ Detects m d := by
  constructor
  · intro works z hz bal cap invisible
    let x : Table I E := fun G L ↦ max (z G L) 0
    let y : Table I E := fun G L ↦ max (-z G L) 0
    have sub : x - y = z := by
      funext G L
      simp only [Pi.sub_apply, x, y]
      omega
    have eq := total_sub x y
    rw [sub, bal] at eq
    have add : total x + total y = size z := by
      simp only [total, size, mass, ← sum_add_distrib]
      refine sum_congr rfl fun G _ ↦ sum_congr rfl fun L _ ↦ ?_
      dsimp [x, y]
      rw [abs_eq_max_neg]
      omega
    let pad : Table I E := fun G L ↦ if G = univ then
      (if L = ∅ then (m : ℤ) - total x else 0) else 0
    have hp : ∀ G L, 0 ≤ pad G L := by
      intro G L
      dsimp [pad]
      split_ifs <;> omega
    have hp0 : pad ∅ = 0 := by
      funext L
      simp [pad, (univ_nonempty (α := I)).ne_empty.symm]
    have sum (u : Table I E) : total (u + pad) = total u + ((m : ℤ) - total x) := by
      simp only [total, Pi.add_apply, sum_add_distrib]
      congr 1
      simp [pad, total]
    have ax : Account m (x + pad) := by
      refine ⟨fun G L ↦ add_nonneg (le_max_right _ _) (hp G L), ?_, by rw [sum]; omega⟩
      simp [hp0, show x ∅ = 0 by funext L; simp [x, hz]]
    have ay : Account m (y + pad) := by
      refine ⟨fun G L ↦ add_nonneg (le_max_right _ _) (hp G L), ?_, by rw [sum]; omega⟩
      simp [hp0, show y ∅ = 0 by funext L; simp [y, hz]]
    have same : x + pad - (y + pad) = z := by rw [add_sub_add_right_eq_sub, sub]
    rw [← same, sub_eq_zero]
    apply works _ _ ax ay
    intro W B hb
    rw [← sub_eq_zero, ← answer_sub, same, invisible W B hb]
  · intro test x y ax ay same
    rw [← sub_eq_zero]
    refine test _ (by simp [ax.2.1, ay.2.1]) (by rw [total_sub, ax.2.2, ay.2.2, sub_self]) ?_ ?_
    · calc
        size (x - y) ≤ total x + total y := by
          simp only [size, mass, total, Pi.sub_apply, ← sum_add_distrib]
          refine sum_le_sum fun G _ ↦ sum_le_sum fun L _ ↦ ?_
          have := ax.1 G L
          have := ay.1 G L
          rw [abs_eq_max_neg]
          omega
        _ = _ := by rw [ax.2.2, ay.2.2, two_mul]
    · intro W B hb
      rw [answer_sub, same W B hb, sub_self]

/-- Compare twice the supplied budget to avoid divisions and logarithms. -/
def small (m : ℕ) (W : Finset E) : Finset (Finset I) :=
  univ.filter fun B ↦ B ≠ ∅ ∧ B ≠ univ ∧ (2 : ℤ) ^ B.card * 2 ^ W.card ≤ 2 * m

/-- Is there an affordable trade missed by the small records? -/
def Extra (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) (W : Finset E) : Prop :=
  W ≠ ∅ ∧ ∃ T : Finset I, T ≠ ∅ ∧ T ∉ small m W ∧
    ((2 : ℤ) ^ T.card - 1) * 2 ^ W.card ≤ 2 * m

open scoped Classical in
/-- Use all small records and add the full record exactly when `Extra` holds. -/
noncomputable def optimal (m : ℕ) : Tests I E := fun W ↦
  if Extra I m W then insert univ (small m W) else small m W

omit [Fintype E] [DecidableEq E] in
@[simp] theorem mem_small {B : Finset I} {W : Finset E} :
    B ∈ small m W ↔ B ≠ ∅ ∧ B ≠ univ ∧ (2 : ℤ) ^ B.card * 2 ^ W.card ≤ 2 * m := by
  simp [small]

omit [Fintype E] [DecidableEq E] in
theorem small_subset (m : ℕ) (W : Finset E) : small m W ⊆ (optimal m W : Finset (Finset I)) := by
  unfold optimal
  split <;> simp

private theorem avoid_zero {A : Type} [Fintype A] [DecidableEq A] {f : Finset A → ℤ}
    (h : ∀ S, avoid f S = 0) : f = 0 := by
  apply avoid_injective
  funext S
  rw [h]
  simp [avoid]

private theorem least_hit {u : Finset I → ℤ} (hu : u ∅ = 0) (hne : u ≠ 0) :
    ∃ T, hit u T ≠ 0 ∧ ∀ S ⊂ T, avoid u S = ∑ G, u G := by
  have ex : (univ.filter fun T ↦ hit u T ≠ 0).Nonempty := by
    by_contra hn
    have zero (T) : hit u T = 0 := by
      by_contra h
      exact hn ⟨T, by simp [h]⟩
    apply hne
    apply avoid_zero
    intro S
    have h := zero S
    rw [hit, ← hit_univ hu, zero] at h
    omega
  obtain ⟨T, ht, min⟩ := exists_min_image _ card ex
  refine ⟨T, (mem_filter.mp ht).2, ?_⟩
  intro S hs
  by_contra ne
  exact (card_lt_card hs).not_ge (min S (mem_filter.mpr ⟨mem_univ _,
    sub_ne_zero.mpr (Ne.symm ne)⟩))

/-- Induct first on the release set. A least record disagreement in
that slice forces either a small test or a budgeted full-record test. -/
theorem optimal_detects (m : ℕ) : Detects m (optimal m : Tests I E) := by
  intro z support bal cap silent
  have slices (W : Finset E) : surviving z W = 0 := by
    induction W using Finset.strongInductionOn with
    | _ W ih =>
      let u := surviving z W
      have hu : u ∅ = 0 := by simp [u, surviving, support, avoid]
      have bound : mass u * 2 ^ W.card ≤ 2 * (m : ℤ) := by
        apply le_trans _ cap
        rw [mass, sum_mul]
        apply sum_le_sum
        intro G _
        rw [mul_comm]
        exact avoid_bound (fun S hs ↦ congrFun (ih S hs) G)
      by_contra ne
      obtain ⟨T, diff, prior⟩ := least_hit hu ne
      have ht : T ≠ ∅ := by rintro rfl; exact diff (hit_empty _)
      have miss : T ∉ small m W := fun h ↦ diff (silent W T (small_subset m W h))
      have lo : 1 ≤ |avoid u T - ∑ G, u G| :=
        Int.one_le_abs (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp diff)))
      have pos : 1 ≤ (2 : ℤ) ^ T.card := one_le_pow₀ (by decide)
      have gap := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr pos)
      have base := trade T u _ prior
      have scale (k : ℤ) (h : k ≤ mass u) : k * 2 ^ W.card ≤ 2 * (m : ℤ) :=
        (mul_le_mul_of_nonneg_right h (pow_nonneg (by decide) _)).trans bound
      have nz : ∑ G, u G ≠ 0 := by
        intro zero
        have hn : T ≠ univ := by rintro rfl; exact diff ((hit_univ hu).trans zero)
        apply miss
        apply mem_small.mpr
        refine ⟨ht, hn, scale _ ?_⟩
        rw [zero, sub_zero] at gap base lo
        linarith
      have hw : W ≠ ∅ := by
        rintro rfl
        apply nz
        simpa [u, surviving, total] using bal
      have extra : Extra I m W :=
        ⟨hw, T, ht, miss, scale _ (by linarith [abs_nonneg (avoid u T)])⟩
      apply nz
      rw [← hit_univ hu]
      exact silent W univ (by simp [optimal, extra])
  funext G
  exact avoid_zero (f := z G) fun W ↦ congrFun (slices W) G

/-- A product with the release trade isolates a whole slice. -/
def product (f : Finset I → ℤ) (W : Finset E) : Table I E :=
  fun G L ↦ f G * delta W L

omit [DecidableEq I] [Fintype I] in
theorem product_survives (f : Finset I → ℤ) (W V : Finset E) :
    surviving (product f W) V = if V = W then f else 0 := by
  funext G
  change (∑ L, if Disjoint L V then f G * delta W L else 0) = _
  simp_rw [← mul_ite_zero]
  rw [← mul_sum, ← avoid, avoid_delta]
  split <;> simp

private theorem detect_product (h : Detects m d) (f : Finset I → ℤ) (W : Finset E)
    (hf : f ∅ = 0) (balance : W ≠ ∅ ∨ ∑ G, f G = 0)
    (budget : mass f * 2 ^ W.card ≤ 2 * (m : ℤ)) (nz : ∃ T, hit f T ≠ 0) :
    ∃ B ∈ d W, hit f B ≠ 0 := by
  by_contra! miss
  have ans (V : Finset E) (B : Finset I) :
      answer (product f W) V B = if V = W then hit f B else 0 := by
    rw [answer, product_survives]
    split <;> simp [hit, avoid]
  have zero : product f W = 0 := by
    apply h
    · funext L
      simp [product, hf]
    · have eq : total (product f W) = ∑ G, surviving (product f W) ∅ G := by
        simp [surviving, total]
      rw [eq, product_survives]
      split
      · exact balance.resolve_left (by simp_all)
      · simp
    · unfold size
      have eq (G) : mass (product f W G) = |f G| * 2 ^ W.card := by
        rw [← mass_delta W]
        simp [mass, product, abs_mul, mul_sum]
      simp_rw [eq, ← sum_mul]
      exact budget
    · intro V B hb
      rw [ans]
      split
      · subst V
        exact miss B hb
      · rfl
  obtain ⟨T, ht⟩ := nz
  have a := ans W T
  simp [zero, answer, surviving, hit, avoid] at a
  exact ht a.symm

theorem mandatory (h : Detects m d) (W : Finset E) : small m W ⊆ d W := by
  intro T ht
  obtain ⟨ne, proper, budget⟩ := mem_small.mp ht
  have hf : delta T ∅ = 0 := by simp [delta, proper]
  have total0 : ∑ G, delta T G = 0 := by rw [← avoid_empty, avoid_delta, ite_eq_right (Ne.symm ne)]
  have calcHit (B) : hit (delta T) B = -(if B = T then 1 else 0) := by
    rw [hit, total0, avoid_delta, zero_sub]
  obtain ⟨B, hb, diff⟩ := detect_product h _ W hf (.inr total0)
    (by rwa [mass_delta]) ⟨T, by simp [calcHit]⟩
  by_cases eq : B = T
  · exact eq ▸ hb
  · simp [eq, calcHit] at diff

/-- Removing the empty ground set leaves all hits unchanged and
reduces the cost of the trade by exactly one. -/
theorem required_superset (h : Detects m d) {W : Finset E} (hw : W ≠ ∅)
    {T : Finset I} (ht : T ≠ ∅) (budget : ((2 : ℤ) ^ T.card - 1) * 2 ^ W.card ≤ 2 * m) :
    ∃ B ∈ d W, T ⊆ B := by
  let f := fun G ↦ cover T G - if G = ∅ then 1 else 0
  have changeHit (B) : hit f B = if T ⊆ B then -1 else 0 := by
    rw [← hit_cover (ne_empty_iff_nonempty.mp ht)]
    unfold hit avoid
    simp only [← sum_sub_distrib]
    apply sum_congr rfl
    intro G _
    by_cases hg : G = ∅ <;> simp [hg, f]
  have cost : mass f = 2 ^ T.card - 1 := by
    rw [← mass_cover T, eq_sub_iff_add_eq]
    have one : (1 : ℤ) = ∑ G : Finset I, if G = ∅ then (1 : ℤ) else 0 := by simp
    rw [mass, mass, one, ← sum_add_distrib]
    apply sum_congr rfl
    intro G _
    by_cases hg : G = ∅ <;> simp [f, hg, cover]
  obtain ⟨B, hb, diff⟩ := detect_product h f W (by simp [f, cover]) (.inl hw)
    (by rwa [cost]) ⟨T, by simp [changeHit]⟩
  exact ⟨B, hb, by by_contra hn; simp [changeHit, hn] at diff⟩

private theorem extra_record (h : Detects m d) {W : Finset E} (ex : Extra I m W) (i : I) :
    ∃ B ∈ d W, B ∉ small m W ∧ i ∈ B := by
  obtain ⟨hw, T, ht, miss, budget⟩ := ex
  have pos : 0 < T.card := card_pos.mpr (ne_empty_iff_nonempty.mp ht)
  obtain ⟨U, hi, _, he⟩ := exists_subsuperset_card_eq (subset_univ {i})
    (by simpa using pos : #{i} ≤ T.card) (show T.card ≤ #(@univ I _) by simpa using T.card_le_univ)
  have hui := singleton_subset_iff.mp hi
  obtain ⟨B, hb, sub⟩ := required_superset h hw (show U ≠ ∅ from ne_empty_iff_nonempty.mpr ⟨i, hui⟩)
    (by rwa [he])
  refine ⟨B, hb, ?_, sub hui⟩
  intro hs
  obtain ⟨_, proper, cheap⟩ := mem_small.mp hs
  have le : T.card ≤ B.card := he ▸ card_le_card sub
  have nt : T ≠ univ := by
    rintro rfl
    exact proper (eq_of_subset_of_card_le (subset_univ _) le)
  exact miss (mem_small.mpr ⟨ht, nt, (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) le) (pow_nonneg (by decide) _)).trans cheap⟩)

private theorem slice_minimum [Nonempty I] (h : Detects m d) (W : Finset E) :
    #(optimal m W : Finset (Finset I)) ≤ #(d W) ∧
    (#(optimal m W : Finset (Finset I)) = #(d W) → optimal m W = d W) := by
  have sub := mandatory h W
  unfold optimal
  split
  · rename_i ex
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨B, hb, miss, _⟩ := extra_record h ex i
    have inc := insert_subset hb sub
    have eq : #(insert univ (small m W : Finset (Finset I))) =
        #(insert B (small m W : Finset (Finset I))) := by
      rw [card_insert_of_notMem (by simp), card_insert_of_notMem miss]
    refine ⟨eq.le.trans (card_le_card inc), ?_⟩
    intro same
    have exactly := eq_of_subset_of_card_le inc (eq.symm.trans same).ge
    have all : B = univ := by
      apply eq_univ_of_forall
      intro j
      obtain ⟨C, hc, out, hj⟩ := extra_record h ex j
      rw [← exactly] at hc
      exact (mem_insert.mp hc).resolve_right out ▸ hj
    rwa [all] at exactly
  · exact ⟨card_le_card sub, fun he ↦ eq_of_subset_of_card_le sub he.ge⟩

/-- Total number of evidence and release pairs tested. -/
def cost (d : Tests I E) := ∑ W, (d W).card

/-- The prescribed design identifies all accounts, and every identifying
design of at most that cost is the same family of tests. -/
theorem unique_minimum [Nonempty I] (m : ℕ) :
    Identifies m (optimal m : Tests I E) ∧
    ∀ d : Tests I E, Identifies m d →
      cost (optimal m : Tests I E) ≤ cost d ∧
      (cost (optimal m : Tests I E) = cost d → optimal m = d) := by
  refine ⟨identifies_iff.mpr (optimal_detects m), ?_⟩
  intro d hd
  have h := slice_minimum (identifies_iff.mp hd)
  have le := fun W (_ : W ∈ (univ : Finset (Finset E))) ↦ (h W).1
  exact ⟨sum_le_sum le, fun eq ↦ funext fun W ↦
    (h W).2 ((sum_eq_sum_iff_of_le le).mp eq W (mem_univ W))⟩

omit [Fintype E] [DecidableEq E] in
/-- Translate the budget comparison to the logarithmic cutoff t.
The inequalities on t are equivalent to 2^(t-1) ≤ m < 2^t for m > 0. -/
theorem small_iff {B : Finset I} {W : Finset E} {t : ℕ}
    (lo : (2 : ℤ) ^ t ≤ 2 * m) (hi : 2 * (m : ℤ) < 2 ^ (t + 1)) :
    B ∈ small m W ↔ B ≠ ∅ ∧ B ≠ univ ∧ B.card + W.card ≤ t := by
  rw [mem_small, ← pow_add]
  have h (n : ℕ) : (2 : ℤ) ^ n ≤ 2 * m ↔ n ≤ t := by
    constructor
    · intro le
      exact Nat.le_of_lt_succ
        ((pow_lt_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp (le.trans_lt hi))
    · intro le
      exact (pow_le_pow_right₀ (by decide) le).trans lo
  rw [h]

omit [Fintype E] [DecidableEq E] in
theorem extra_iff [Nonempty I] {W : Finset E} {t : ℕ}
    (lo : (2 : ℤ) ^ t ≤ 2 * m) (hi : 2 * (m : ℤ) < 2 ^ (t + 1)) :
    Extra I m W ↔ W ≠ ∅ ∧ W.card ≤ t ∧
      ((2 : ℤ) ^ min (Fintype.card I) (t - W.card + 1) - 1) * 2 ^ W.card ≤ 2 * m := by
  let k := min (Fintype.card I) (t - W.card + 1)
  constructor
  · rintro ⟨hw, T, ne, miss, cheap⟩
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
    have two : (2 : ℤ) ≤ 2 ^ T.card := by
      simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) pos
    have wt : W.card ≤ t := by
      apply Nat.le_of_lt_succ
      apply (pow_lt_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp
      exact lt_of_le_of_lt (le_mul_of_one_le_left (pow_nonneg (by decide) _) (by omega))
        (cheap.trans_lt hi)
    have low : k ≤ T.card := by
      by_cases ht : T = univ
      · rw [ht, card_univ]
        exact min_le_left ..
      rw [small_iff lo hi] at miss
      have notsmall : ¬ T.card + W.card ≤ t := fun h ↦ miss ⟨ne, ht, h⟩
      unfold k
      omega
    exact ⟨hw, wt, (mul_le_mul_of_nonneg_right
      (sub_le_sub (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) low) le_rfl)
      (pow_nonneg (by decide) _)).trans cheap⟩
  · rintro ⟨hw, wt, cheap⟩
    have kp : 0 < k := lt_min (Fintype.card_pos) (Nat.succ_pos _)
    obtain ⟨T, _, _, hk⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset I))
      (by simp : #(∅ : Finset I) ≤ k) (by rw [card_univ]; exact min_le_left ..)
    refine ⟨hw, T, ne_empty_iff_nonempty.mpr (card_pos.mp (hk.symm ▸ kp)), ?_, by rwa [hk]⟩
    rw [small_iff lo hi]
    rintro ⟨_, proper, sm⟩
    have ne := mt (card_eq_iff_eq_univ T).mp proper
    unfold k at hk
    omega

end Normative.Release.Design
