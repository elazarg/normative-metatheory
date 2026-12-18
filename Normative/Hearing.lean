module

public import Normative.Evidence
public import Normative.Release
public import Normative.System

/-! One hearing on an identified docket. Each answer vector is an available
act. Both effects settle the issued vector on recognition. Only one of them
replaces the live claims by the awards. -/

@[expose] public section

namespace Normative.Hearing
open Set Evidence

variable {C I G P E : Type*}

/-- One finding per claim, with `none` for an open question. -/
abbrev Verdict (C : Type*) := C → Option Bool

/-- A docket entry recording a live duty or an issued finding. -/
inductive Token (C : Type*) where
  /-- A duty attached to the claim. -/
  | duty (c : C)
  /-- An issued answer, including a decision to leave the question open. -/
  | finding (c : C) (answer : Option Bool)

/-- Claims on which the verdict gives a positive finding. -/
def affirmed (x : Verdict C) : Set C := {c | x c = some true}

/-- A docket has no previous findings at the initial hearing. -/
def docket (live : Set C) (issued : Option (Verdict C)) : Set (Token C) :=
  {token | match token with
    | .duty c => c ∈ live
    | .finding c b => ∃ x, issued = some x ∧ x c = b}

/-- A ruling starts at none and ends at some x, including on rejection. -/
def hearing (C : Type*) : Frame (Option (Verdict C)) (Verdict C) :=
  fun s x ↦ {t | s = none ∧ t = some x}

variable (before : Set C) (required : Verdict C) (counts : Verdict C → Prop)
  (effect : Verdict C → Set C)

open scoped Classical in
/-- The scope is one judge choosing at the initial point. On terminal
points the conduct rule imposes no restrictions. -/
noncomputable def trial :
    System (Option (Verdict C)) (Verdict C) (Token C) (fun _ : Unit ↦ Verdict C) where
  toDynamics := Dynamics.mark (hearing C) (fun _ x _ ↦ counts x)
  force s := match s with
    | none => docket before none
    | some x => if counts x then docket (effect x) (some x) else docket before none
  conduct s _ :=
    let passes : Unit → Set (Verdict C) := fun _ ↦ {x | s = none → x = required}
    (Ranking.violations univ passes, Guidance.compliance univ passes)
  inertia := by
    rintro s x t ⟨⟨rfl, rfl⟩, no⟩
    exact ite_eq_right no

theorem permissible_iff (M : Set (Verdict C)) (x : Verdict C) :
    x ∈ ((trial before required counts effect).guidance none ()).choose M ↔
      x ∈ M ∧ x = required := by
  simp [System.guidance, trial, Guidance.compliance, violated, Set.ext_iff]

/-- Settlement tests the act actually issued, independently of its warrant. -/
theorem settles {x : Verdict C} (h : counts x) (c : C) (b : Option Bool) :
    Token.finding c b ∈ (trial before required counts effect).force (some x) ↔ x c = b := by
  simp [trial, h, docket]

/-- Declaratory and constitutive rulings with the same finding. -/
theorem effects_agree_iff {x : Verdict C} (h : counts x) :
    (trial before required counts (fun _ ↦ before)).force (some x) =
    (trial before required counts affirmed).force (some x) ↔ before = affirmed x := by
  simp only [trial, ite_eq_left h]
  exact ⟨fun he ↦ Set.ext fun c ↦ Set.ext_iff.mp he (.duty c), fun he ↦ he ▸ rfl⟩

variable [Preorder P] (issues : C → Issue I G P) (B : Set I)

/-- The verdict obtained by applying the evidence rule to each issue. -/
noncomputable def warranted : Verdict C := fun c ↦ warrant (issues c) B

/-- A positive record suffices for the release experiment only under the
specified effects, warrant and recognition hypotheses. -/
theorem live_iff_support {x : Verdict C}
    (positive : ∀ c, false ∉ raw (issues c) B)
    (follows : x = warranted issues B) (recognized : counts x) (c : C) :
    Token.duty c ∈ (trial before (warranted issues B) counts affirmed).force (some x) ↔
      true ∈ raw (issues c) B := by
  subst x
  simp only [trial, ite_eq_left recognized]
  exact warrant_positive_iff _ _ (positive c)

open scoped Classical in
/-- Only live duties enter the account. A recorded finding makes no independent demand. -/
noncomputable def account [Fintype C] (V : Set (Token C)) (profile : C → Finset E)
    (demand : C → ℕ) : Release.Account C E :=
  ⟨Finset.univ.filter (fun c ↦ Token.duty c ∈ V), profile, demand⟩

open scoped Classical in
theorem account_live [Fintype C] {x : Verdict C} (positive : ∀ c, false ∉ raw (issues c) B)
    (follows : x = warranted issues B) (recognized : counts x)
    (profile : C → Finset E) (demand : C → ℕ) :
    (account ((trial before (warranted issues B) counts affirmed).force (some x))
      profile demand).live = Finset.univ.filter (fun c ↦ true ∈ raw (issues c) B) := by
  ext c
  simp only [account, Finset.mem_filter, live_iff_support before counts issues B positive follows
    recognized]

/-- Start each test on an empty docket. The judge issues the warranted
answer, which counts and replaces the docket by the affirmative awards. -/
def awards : Set C :=
  {c | Token.duty c ∈
    (trial ∅ (warranted issues B) (fun _ ↦ True) affirmed).force (some (warranted issues B))}

theorem mem_awards (pos : ∀ c, false ∉ raw (issues c) univ) (c : C) :
    c ∈ awards issues B ↔ true ∈ raw (issues c) B :=
  live_iff_support ∅ (fun _ ↦ True) issues B
    (fun d hn ↦ pos d (raw_mono _ (subset_univ B) hn)) rfl trivial c

/-- On a finite family of tested records, monotonicity is exactly what
positive grounds require of an explanation. One issue per claim suffices
across all hearings. Each supporting record can itself be a ground. -/
theorem positive_iff {R : Type*} [Finite R] [Preorder R] (record : R → Set I)
    (order : ∀ x y, record x ⊆ record y ↔ x ≤ y) (A : R → Finset C) :
    Monotone A ↔ ∃ q : C → Issue I R ℕ, (∀ c, false ∉ raw (q c) univ) ∧
      ∀ x, (A x : Set C) = awards q (record x) := by
  constructor
  · intro h
    let q : C → Issue I R ℕ := fun c ↦
      ⟨{x | c ∈ A x}, toFinite _, record, fun _ ↦ true, fun _ ↦ 0⟩
    have pos (c) : false ∉ raw (q c) univ := by simp [raw, q]
    refine ⟨q, pos, fun x ↦ ?_⟩
    ext c
    rw [mem_awards q _ pos]
    exact ⟨fun hc ↦ ⟨x, ⟨hc, Set.Subset.rfl⟩, rfl⟩,
      fun ⟨y, hy, _⟩ ↦ h ((order y x).mp hy.2) hy.1⟩
  · rintro ⟨q, pos, h⟩ x y hxy c hc
    have test (z) : c ∈ A z ↔ true ∈ raw (q c) (record z) := by
      change c ∈ (A z : Set C) ↔ _
      rw [h, mem_awards _ _ pos]
    exact (test y).mpr (raw_mono _ ((order x y).mpr hxy) ((test x).mp hc))

end Normative.Hearing
