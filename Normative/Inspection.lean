module

public import Normative.Silent

/-! A family attaining the inspection bound. The input is any binary
table M. The two founders can be switched independently. The first
permits filing and the second supplies the information for inspection. -/

@[expose] public section

namespace Normative.Inspection
open Set Function AttemptTable

variable {I J Z : Type} (M : I → J → Prop)

/-- A state remembers the founders and either a filing or the last
inspection result. Initially there is no filing and no duty. -/
abbrev State (I : Type) := Set Bool × (I ⊕ Set Bool)

/-- The duties reported by the current state, empty while a filing is pending. -/
def output (q : State I) : Set Bool :=
  match q.2 with
  | .inl _ => ∅
  | .inr s => s

open scoped Classical in
/-- A filing replaces the record if the first founder is present.
Every inspection clears the file and creates a duty to log the result.
The substantive duty requires the second founder and a matching file. -/
noncomputable def table : AttemptTable (I ⊕ J) Bool (State I) Bool where
  root L := (L, .inr ∅)
  step e q := match e with
    | .inl i => if false ∈ q.1 then (q.1, .inl i) else q
    | .inr j => (q.1, .inr {y | y = false ∨
        (true ∈ q.1 ∧ ∃ i, q.2 = .inl i ∧ M i j)})
  out := output

theorem inspection_revealed (L : Set Bool) (i : I) (j : J) :
    (table M).Revealed L [.inl i] (.inr j) := by
  refine ⟨[], fun eq ↦ ?_⟩
  by_cases h : false ∈ L <;>
    simpa [answer, act, table, output, h] using congrArg (fun s : Set Bool ↦ false ∈ s) eq

/-- The positive cell locates a rejection even though no receipt was
observed. The inspection itself must have counted on both bases. -/
theorem filing_rejected {N : Type} {c : Charter (I ⊕ J) N} {g : N} {f d : Bool → N}
    (h : (table M).Explains c g f d) {i : I} {j : J} (hit : M i j) :
    ¬ c.enabled (.inl i) (basis g f {false}) ∨ ¬ c.enabled (.inl i) (basis g f {true}) := by
  by_contra! both
  have valid (p : Bool) (en : c.enabled (.inl i) (basis g f {p})) :
      c.authorized (basis g f {p}) [.inr j, .inl i] :=
    ⟨⟨trivial, en⟩, h.enabled (inspection_revealed M {p} i j)⟩
  have eq := h.answer_union (valid false both.1) (valid true both.2)
  simpa [answer, act, table, output, hit] using congrArg (fun s : Set Bool ↦ true ∈ s) eq

theorem necessary {N : Type} {c : Charter (I ⊕ J) N} {g : N} {f d : Bool → N}
    (h : (table M).Explains c g f d) : RectangleCover M (Extra g f d) := by
  have atRoot (j) : (table M).Revealed univ [] (.inr j) ∧
      true ∉ (table M).answer univ [.inr j] := by
    refine ⟨⟨[], ?_⟩, ?_⟩
    · intro eq
      simpa [answer, act, table, output] using congrArg (fun s : Set Bool ↦ false ∈ s) eq
    · simp [answer, act, table, output]
  have empty (i) : (table M).answer univ [.inl i] = ∅ := by
    simp [answer, act, table, output]
  obtain ⟨R, cover, ok⟩ := h.inspection_bound (fun _ ↦ univ) (fun i ↦ [.inl i])
    Sum.inr (fun _ ↦ true) empty atRoot
  have eq : M = R := by
    funext i j
    apply propext
    simpa [answer, act, table, output] using
      (show true ∈ (table M).answer univ [.inr j, .inl i] ↔ R i j from
        ⟨(ok i j).1, (ok i j).2 (inspection_revealed M univ i j)⟩)
  exact eq.symm ▸ cover

/-- The permanent token, optional founders, visible duties and hidden standards. -/
abbrev Token (Z : Type) := Unit ⊕ Bool ⊕ Bool ⊕ Z

/-- The standing grant for inspection. -/
def permanent : Token Z := .inl ()
/-- A founder, with `false` for filing and `true` for substantive eligibility. -/
def founder (p : Bool) : Token Z := .inr (.inl p)
/-- A duty to log the inspection or to act on its result. -/
def duty (y : Bool) : Token Z := .inr (.inr (.inl y))
/-- An unobserved standard representing one rectangle in the cover. -/
def silent (z : Z) : Token Z := .inr (.inr (.inr z))

variable (a : I → Set Z) (b : Z → Set J)

/-- Each silent standard records membership of the file in one
rectangle. Only those standards can transmit the substantive duty. -/
def charter : Charter (I ⊕ J) (Token Z) where
  grants e := match e with
    | .inl _ => {founder false}
    | .inr _ => {permanent}
  sends e n := {m | match m with
    | .inl _ => n = permanent
    | .inr (.inl p) => n = founder p
    | .inr (.inr (.inl y)) => ∃ j, e = .inr j ∧
        ((y = false ∧ n = permanent) ∨ (y = true ∧ ∃ z, n = silent z ∧ j ∈ b z))
    | .inr (.inr (.inr z)) => ∃ i, e = .inl i ∧ n = founder true ∧ z ∈ a i}

/-- The stock representing a table state in the constructed charter. -/
def encode (q : State I) : Set (Token Z) :=
  {n | match n with
    | .inl _ => True
    | .inr (.inl p) => p ∈ q.1
    | .inr (.inr (.inl y)) => y ∈ output q
    | .inr (.inr (.inr z)) => true ∈ q.1 ∧ ∃ i, q.2 = .inl i ∧ z ∈ a i}

private theorem step (cover : ∀ i j, M i j ↔ ∃ z ∈ a i, j ∈ b z) (q : State I) (e : I ⊕ J) :
    (charter a b).update e (encode a q) = encode a ((table M).step e q) := by
  cases e with
  | inl i =>
    have en : (charter a b).enabled (.inl i) (encode a q) ↔ false ∈ q.1 := by
      simp [Charter.enabled, charter, encode, founder, Set.Nonempty]
    rw [Charter.update, en]
    by_cases h : false ∈ q.1
    · rw [ite_eq_left h]
      ext (⟨⟩ | p | y | z) <;>
        simp [Charter.transmit, charter, encode, table, output, permanent, founder, h]
      cases p <;> simp [h]
    · simp [h, table]
  | inr j =>
    have en : (charter a b).enabled (.inr j) (encode a q) := ⟨permanent, trivial, rfl⟩
    rw [Charter.update, ite_eq_left en]
    ext (⟨⟩ | p | y | z) <;>
      simp [Charter.transmit, charter, encode, table, output, permanent, founder, silent,
        Sum.exists, cover]
    · cases p <;> simp
    · cases y <;> simp
      grind

/-- This realizes the entire table, including arbitrary repetitions
and unsuccessful filings on the other bases. -/
theorem sufficient (cover : ∀ i j, M i j ↔ ∃ z ∈ a i, j ∈ b z) :
    (table M).Explains (charter a b) permanent founder duty := by
  refine ⟨?_, fun _ ↦ rfl, ?_⟩
  · rintro (⟨⟩ | p | y) (⟨⟩ | p' | y') <;> simp [permanent, founder, duty]
  · intro L w
    have eq : (charter a b).stock (basis permanent founder L) w =
        encode a ((table M).act w ((table M).root L)) := by
      induction w with
      | nil =>
        ext (⟨⟩ | p | y | z) <;>
          simp [Charter.stock, basis, permanent, founder, encode, act, table, output]
      | cons e w ih => rw [Charter.stock, ih, step M a b cover]; rfl
    rw [eq]
    rfl

private theorem extra_le [Finite Z] :
    Nat.card (Extra (permanent : Token Z) founder duty) ≤ Nat.card Z := by
  have mem (n : Extra (permanent : Token Z) founder duty) : ∃ z, silent z = n.val := by
    rcases n with ⟨(⟨⟩ | p | y | z), hn, hd⟩
    · exact (hn (.inl rfl)).elim
    · exact (hn (.inr ⟨p, trivial, rfl⟩)).elim
    · exact (hd ⟨y, rfl⟩).elim
    · exact ⟨z, rfl⟩
  choose code eq using mem
  exact Nat.card_le_card_of_injective code fun x y e ↦
    Subtype.ext ((eq x).symm.trans ((congrArg silent e).trans (eq y)))

/-- The minimum number of extra standards is the minimum rectangle
cover size (Boolean rank) of the inspection matrix. -/
theorem cost_iff (k : ℕ) :
    (∃ (N : Type) (_ : Finite N) (c : Charter (I ⊕ J) N) (g : N) (f d : Bool → N),
      (table M).Explains c g f d ∧ Nat.card (Extra g f d) ≤ k) ↔
    RectangleCover M (Fin k) := by
  constructor
  · rintro ⟨N, _, c, g, f, d, h, le⟩
    let _ := Fintype.ofFinite (Extra g f d)
    obtain ⟨emb⟩ : Nonempty (Extra g f d ↪ Fin k) :=
      Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using le)
    obtain ⟨A, B, ok⟩ := necessary M h
    refine ⟨fun i ↦ emb '' A i, fun n ↦ {j | ∃ z, emb z = n ∧ j ∈ B z}, ?_⟩
    intro i j
    rw [ok]
    constructor
    · rintro ⟨z, hz, hj⟩
      exact ⟨emb z, mem_image_of_mem _ hz, z, rfl, hj⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, w, eq, hj⟩
      exact ⟨z, hz, emb.injective eq ▸ hj⟩
  · rintro ⟨A, B, ok⟩
    refine ⟨Token (Fin k), inferInstance, _, _, _, _, sufficient M A B ok, ?_⟩
    simpa using extra_le (Z := Fin k)

end Normative.Inspection
