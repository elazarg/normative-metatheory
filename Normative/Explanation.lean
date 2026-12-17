module

public import Normative.System

/-! When can one stock of standards explain partial observations of all
four kinds? Recognition may itself be unobserved. The only restriction on
the effect of a recognized step here is the supplied stock implications. -/

@[expose] public section

namespace Normative

open Set

variable {A : Type*}

/-- At one situation. A negative comparison allows incomparability. -/
inductive Test (S E N : Type*) (X : A → Type*) where
  | live (n : N)
  | barred (a : A) (x : X a)
  | notAtLeast (a : A) (x y : X a)
  | counts (e : E) (t : S)

/-- Fix the meaning and mandatory status of every candidate standard,
the grants that would authorize each step, and any stock implications. -/
structure Scheme (S E N : Type*) (X : A → Type*) where
  frame : Frame S E
  meets : S → ∀ a, N → Set (X a)
  mandatory : S → Set N
  grants : S → E → S → Set N
  requires : S → N → S → N → Prop := fun _ _ _ _ ↦ False

variable {S E N : Type*} {X : A → Type*}

/-- Read a test from the system itself. Singleton menus suffice to
observe prohibition under the compliance rule used below. -/
def System.observed (k : System S E N X) (s : S) : Set (Test S E N X) :=
  {q | match q with
    | .live n => n ∈ k.force s
    | .barred a x => x ∉ (k.guidance s a).choose {x}
    | .notAtLeast a x y => ¬ (k.value s a).ge x y
    | .counts e t => t ∈ k.recognized s e}

namespace Scheme

variable (c : Scheme S E N X)

def closed (V : S → Set N) : Prop :=
  ∀ s n t m, c.requires s n t m → n ∈ V s → m ∈ V t

def kind : Kind S N X S (Set N) where
  stocks := {V | c.closed V}
  respond := fun (s, F) a ↦
    (Ranking.violations F (c.meets s a),
     Guidance.compliance (F ∩ c.mandatory s) (c.meets s a))
  gate := fun (G, F) ↦ (F ∩ G).Nonempty

def models := c.kind.models c.frame id c.grants

/-- A single live standard witnesses each positive test. -/
def witnesses (s : S) (n : N) : Test S E N X → Prop
  | .live m => n = m
  | .barred a x => n ∈ c.mandatory s ∧ x ∉ c.meets s a n
  | .notAtLeast a x y => x ∉ c.meets s a n ∧ y ∈ c.meets s a n
  | .counts e t => t ∈ c.frame s e ∧ n ∈ c.grants s e t

variable {c} {k : System S E N X}

theorem observed_iff (hk : k ∈ c.models) (s : S) (q : Test S E N X) :
    q ∈ k.observed s ↔ ∃ n ∈ k.force s, c.witnesses s n q := by
  cases q with
  | live n => simp [System.observed, witnesses]
  | barred a x =>
    change (x ∉ (k.guidance s a).choose {x}) ↔ _
    simp only [System.guidance, hk.2.1, kind, id, Guidance.compliance, mem_ofPred_eq,
      mem_singleton_iff, true_and, Set.ne_empty_iff_nonempty, violated, witnesses]
    exact ⟨fun ⟨n, ⟨hn, hm⟩, hx⟩ ↦ ⟨n, hn, hm, hx⟩,
      fun ⟨n, hn, hm, hx⟩ ↦ ⟨n, ⟨hn, hm⟩, hx⟩⟩
  | notAtLeast a x y =>
    change (¬ (k.value s a).ge x y) ↔ _
    simp only [System.value, hk.2.1, kind, id, Ranking.violations, Set.not_subset,
      violated, mem_ofPred_eq, witnesses]
    exact ⟨fun ⟨n, ⟨hn, nx⟩, hy⟩ ↦ ⟨n, hn, nx, Classical.byContradiction fun ny ↦ hy ⟨hn, ny⟩⟩,
      fun ⟨n, hn, nx, hy⟩ ↦ ⟨n, ⟨hn, nx⟩, fun h ↦ h.2 hy⟩⟩
  | counts e t =>
    change t ∈ k.recognized s e ↔ _
    rw [hk.2.2]
    exact ⟨fun ⟨ht, n, hn, hg⟩ ↦ ⟨n, hn, ht, hg⟩,
      fun ⟨n, hn, ht, hg⟩ ↦ ⟨ht, n, hn, hg⟩⟩

variable (c) (no : S → Set (Test S E N X))

/-- The least collection of exclusions. Only when every possible grant
is ruled out does rejection force equality across the edge. -/
inductive Excluded : S → N → Prop where
  | veto {s n q} : q ∈ no s → c.witnesses s n q → Excluded s n
  | requires {s n t m} : c.requires s n t m → Excluded t m → Excluded s n
  | forward {s e t n} : t ∈ c.frame s e → (∀ g ∈ c.grants s e t, Excluded s g) →
      Excluded s n → Excluded t n
  | backward {s e t n} : t ∈ c.frame s e → (∀ g ∈ c.grants s e t, Excluded s g) →
      Excluded t n → Excluded s n

def largest (s : S) : Set N := {n | ¬ c.Excluded no s n}

/-- Partial data need say neither yes nor no about a test. -/
def fits (yes no : S → Set (Test S E N X)) : Set (System S E N X) :=
  {k ∈ c.models | (∀ s, Disjoint (no s) (k.observed s)) ∧ yes ≤ k.observed}

variable {c no}

/-- Every rule of exclusion is sound for the observed data. -/
theorem bounded (hk : k ∈ c.models) (avoids : ∀ s, Disjoint (no s) (k.observed s)) :
    k.force ≤ c.largest no := by
  have equal {s e t} (step : t ∈ c.frame s e)
      (absent : ∀ g ∈ c.grants s e t, g ∉ k.force s) : k.force t = k.force s := by
    apply k.inertia (e := e)
    rw [hk.2.2]
    exact ⟨step, fun ⟨n, hn, hg⟩ ↦ absent n hg hn⟩
  intro s n hn excluded
  induction excluded with
  | veto hq hw =>
    exact Set.disjoint_left.mp (avoids _) hq ((observed_iff hk _ _).mpr ⟨_, hn, hw⟩)
  | requires r _ ih => exact ih (hk.1 _ _ _ _ r hn)
  | forward step _ _ absent ih => exact ih (equal step absent ▸ hn)
  | backward step _ _ absent ih => exact ih ((equal step absent).symm ▸ hn)

/-- The complement of the exclusions itself satisfies all negative tests,
including the inertia condition for the gate this very stock induces. -/
theorem attain (c : Scheme S E N X) (no : S → Set (Test S E N X)) :
    ∃ k ∈ c.models, k.force = c.largest no ∧ ∀ s, Disjoint (no s) (k.observed s) := by
  have cl : c.closed (c.largest no) := fun _ _ _ _ r hn hm ↦ hn (.requires r hm)
  have law : (Dynamics.mark c.frame (fun s e t ↦
      (c.largest no s ∩ c.grants s e t).Nonempty)).Inertial (c.largest no) := by
    rintro s e t ⟨step, empty⟩
    have ex (g) (hg : g ∈ c.grants s e t) : c.Excluded no s g :=
      Classical.byContradiction fun hn ↦ empty ⟨g, hn, hg⟩
    ext n
    exact ⟨fun h old ↦ h (.forward step ex old), fun h old ↦ h (.backward step ex old)⟩
  obtain ⟨k, hk, eq⟩ := (Kind.force_bijective c.frame id c.grants c.kind).surjOn
    (show c.largest no ∈ _ from ⟨cl, law⟩)
  refine ⟨k, hk, eq, fun s ↦ Set.disjoint_left.mpr ?_⟩
  intro q hq obs
  obtain ⟨n, hn, hw⟩ := (observed_iff (c := c) hk s q).mp obs
  rw [eq] at hn
  exact hn (.veto hq hw)

/-- Simultaneous representation by a normative system is equivalent to
one surviving witness for every required observation. -/
theorem exists_iff (c : Scheme S E N X) (yes no : S → Set (Test S E N X)) :
    (c.fits yes no).Nonempty ↔
      ∀ s q, q ∈ yes s → ∃ n ∈ c.largest no s, c.witnesses s n q := by
  constructor
  · rintro ⟨k, hk, avoids, includes⟩ s q hq
    obtain ⟨n, hn, hw⟩ := (observed_iff hk s q).mp (includes s hq)
    exact ⟨n, bounded hk avoids s hn, hw⟩
  · intro h
    obtain ⟨k, hk, eq, avoids⟩ := attain c no
    refine ⟨k, hk, avoids, ?_⟩
    intro s q hq
    rw [observed_iff hk, eq]
    exact h s q hq

theorem greatest {yes : S → Set (Test S E N X)} (h : (c.fits yes no).Nonempty) :
    IsGreatest (System.force '' c.fits yes no) (c.largest no) := by
  obtain ⟨k, hk, eq, avoids⟩ := attain c no
  refine ⟨⟨k, ⟨hk, avoids, ?_⟩, eq⟩, ?_⟩
  · intro s q hq
    rw [observed_iff hk, eq]
    exact (exists_iff c yes no).mp h s q hq
  · rintro _ ⟨l, hl, rfl⟩
    exact bounded hl.1 hl.2.1

variable {yes : S → Set (Test S E N X)}

/-- A single explanation realizes every individually possible positive
test, even when the tests concern different actors, dates and powers. -/
theorem simultaneous (h : (c.fits yes no).Nonempty) :
    ∃ k ∈ c.fits yes no, ∀ l ∈ c.fits yes no, l.observed ≤ k.observed := by
  obtain ⟨k, hk, eq⟩ := (greatest h).1
  refine ⟨k, hk, ?_⟩
  intro l hl s q hq
  obtain ⟨n, hn, hw⟩ := (observed_iff hl.1 s q).mp hq
  rw [observed_iff hk.1, eq]
  exact ⟨n, bounded hl.1 hl.2.1 s hn, hw⟩

/-- Add a single denial, retaining the other observations. -/
def deny (no : S → Set (Test S E N X)) (s : S) (q : Test S E N X) (t : S) :
    Set (Test S E N X) := {p | p ∈ no t ∨ s = t ∧ q = p}

theorem fits_deny_iff (s : S) (q : Test S E N X) :
    k ∈ c.fits yes (deny no s q) ↔ k ∈ c.fits yes no ∧ q ∉ k.observed s := by
  constructor
  · rintro ⟨hk, bad, good⟩
    exact ⟨⟨hk, fun t ↦ (bad t).mono_left (fun _ hp ↦ Or.inl hp), good⟩,
      disjoint_left.mp (bad s) (Or.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨⟨hk, bad, good⟩, absent⟩
    refine ⟨hk, fun t ↦ disjoint_left.mpr ?_, good⟩
    rintro p (hp | ⟨rfl,rfl⟩)
    · exact disjoint_left.mp (bad t) hp
    · exact absent

/-- A test is forced exactly when denying it destroys every witness
for some required observation. -/
theorem forced_iff (c : Scheme S E N X) (yes no : S → Set (Test S E N X))
    (s : S) (q : Test S E N X) :
    (∀ k ∈ c.fits yes no, q ∈ k.observed s) ↔
      ∃ t p, p ∈ yes t ∧ ∀ n, c.witnesses t n p → c.Excluded (deny no s q) t n := by
  have suff : (∀ k ∈ c.fits yes no, q ∈ k.observed s) ↔
      ¬ (c.fits yes (deny no s q)).Nonempty := by
    simp [Set.nonempty_def, fits_deny_iff]
  rw [suff, exists_iff]
  simp only [largest, mem_ofPred_eq]
  push Not
  exact ⟨fun ⟨t,p,h,a⟩ ↦ ⟨t,p,h,fun n hw ↦ Classical.byContradiction fun hn ↦ a n hn hw⟩,
    fun ⟨t,p,h,a⟩ ↦ ⟨t,p,h,fun n hn hw ↦ hn (a n hw)⟩⟩

/-- To identify the whole system it suffices to challenge the surviving
live pairs, one at a time. No search over alternative systems is needed. -/
theorem unique_iff (h : (c.fits yes no).Nonempty) :
    (∃! k, k ∈ c.fits yes no) ↔
      ∀ s n, n ∈ c.largest no s →
        ∃ t p, p ∈ yes t ∧ ∀ m, c.witnesses t m p → c.Excluded (deny no s (.live n)) t m := by
  obtain ⟨k, hk, eq⟩ := (greatest h).1
  simp_rw [← forced_iff]
  constructor
  · intro unique s n hn l hl
    change n ∈ l.force s
    rw [unique.unique hl hk, eq]
    exact hn
  · intro forced
    refine ⟨k, hk, fun l hl ↦ Kind.force_injective _ _ _ _ hl.1 hk.1 ?_⟩
    rw [eq]
    exact le_antisymm (bounded hl.1 hl.2.1) (fun s n hn ↦ forced s n hn l hl)

end Scheme
end Normative
