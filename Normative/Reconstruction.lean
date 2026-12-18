module

public import Normative.Recognition
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Reconstructing a charter from attempted histories

We use a closed set of transformations and a viable set of rows as finite
certificates. They need not be extremal. Shrinking the former to the
generated monoid or enlarging the latter to the greatest viable set
preserves the test. Lists have the newest event first.
-/

@[expose] public section

namespace Normative
open Set Function

/-- The observable state machine for attempted events, including failed attempts. -/
structure AttemptTable (E P Q D : Type) where
  /-- Initial state for each set of optional founders. -/
  root : Set P → Q
  /-- The effect of attempting an event in a state. -/
  step : E → Q → Q
  /-- The visible duties at each state. -/
  out : Q → Set D

namespace AttemptTable

variable {E P Q D N : Type} (t : AttemptTable E P Q D)

/-- Run a word of attempts, with the most recent event at the head. -/
def act : List E → Q → Q
  | [] => id
  | e :: w => t.step e ∘ act w

theorem act_append (v w : List E) : t.act (v ++ w) = t.act v ∘ t.act w := by
  induction v with
  | nil => rfl
  | cons e v ih => rw [List.cons_append, act, ih]; rfl

/-- All states are reachable and distinct states have distinct future observations. -/
structure Reduced : Prop where
  /-- Every state occurs after some word from some basis. -/
  reach : ∀ q, ∃ L w, q = t.act w (t.root L)
  /-- States agreeing on all future outputs coincide. -/
  separate : ∀ q r, (∀ v, t.out (t.act v q) = t.out (t.act v r)) → q = r

/-- Duties observed after the specified attempts from basis `L`. -/
def answer (L : Set P) (w : List E) := t.out (t.act w (t.root L))

/-- Some continuation distinguishes the attempt from its omission. -/
def Revealed (t : AttemptTable E P Q D) (L : Set P) (w : List E) (e : E) : Prop :=
  ∃ v, t.answer L (v ++ e :: w) ≠ t.answer L (v ++ w)

theorem Reduced.revealed_iff {t : AttemptTable E P Q D} (red : t.Reduced)
    (L : Set P) (w : List E) (e : E) :
    t.Revealed L w e ↔ t.step e (t.act w (t.root L)) ≠ t.act w (t.root L) := by
  simp only [Revealed, answer, act_append, act, comp_apply]
  constructor
  · rintro ⟨v, hv⟩ eq
    exact hv (by rw [eq])
  · intro ne
    exact not_forall.mp fun same ↦ ne (red.separate _ _ same)

/-- The permanent token together with the selected optional founders. -/
def basis (g : N) (f : P → N) (L : Set P) : Set N := insert g (f '' L)

@[simp] theorem basis_empty (g : N) (f : P → N) : basis g f ∅ = {g} := by simp [basis]

/-- The founders, permanent token and observed duties have distinct names.
The charter may also contain arbitrarily many other silent standards. -/
def Explains (c : Charter E N) (g : N) (f : P → N) (d : D → N) : Prop :=
  Injective (Sum.elim (fun _ : Unit ↦ g) (Sum.elim f d)) ∧ c.Permanent g ∧
  ∀ L w, d ⁻¹' c.stock (basis g f L) w = t.out (t.act w (t.root L))

/-- Some finite charter reproduces all answers in the table. -/
def Realizable : Prop :=
  ∃ (N : Type) (_ : Finite N) (c : Charter E N) (g : N) (f : P → N) (d : D → N), t.Explains c g f d

/-- A set-valued entry can express a dash (empty) or a live state
(singleton). All rows reached from the initial row have this form. -/
abbrev Row (P Q : Type) := Set P → Set Q

/-- The initial row records the root state at each nonempty basis. -/
def start : Row P Q := fun L ↦ {q | L.Nonempty ∧ q = t.root L}

/-- Apply the same state transformation to every entry of a row. -/
def move (h : Q → Q) (r : Row P Q) : Row P Q := fun L ↦ h '' r L

theorem move_comp (h k : Q → Q) (r : Row P Q) :
    move (h ∘ k) r = move h (move k r) := by
  funext L
  exact (image_image h k (r L)).symm

@[simp] theorem move_id (r : Row P Q) : move id r = r := by
  funext L
  exact image_id _

/-- Step at every basis meeting the mask and clear the other entries. -/
def advance (r : Row P Q) (e : E) (J : Set P) : Row P Q :=
  fun L ↦ {q | (L ∩ J).Nonempty ∧ q ∈ move (t.step e) r L}

/-- (P), (O) and (W). Output allocations are existential. Enlarging
each allocation to the intersection of the relevant outputs also works. -/
structure Viable (H : Set (Q → Q)) (W : Set (Row P Q)) : Prop where
  /-- No duties are visible before the first attempt. -/
  initial : ∀ L, t.out (t.root L) = ∅
  /-- The empty word induces an allowed transformation. -/
  one : id ∈ H
  /-- Allowed transformations are closed under composition. -/
  mul : ∀ h ∈ H, ∀ k ∈ H, h ∘ k ∈ H
  /-- A change at the permanent basis forces the extended transformation. -/
  change : ∀ h ∈ H, ∀ e, t.step e (h (t.root ∅)) ≠ h (t.root ∅) → t.step e ∘ h ∈ H
  /-- An allowed transformation produces its permanent duties from every state. -/
  bound : ∀ h ∈ H, ∀ q, t.out (h (t.root ∅)) ⊆ t.out (h q)
  /-- The set of viable rows contains the initial row. -/
  first : t.start ∈ W
  /-- Only nonempty bases can have entries in a viable row. -/
  live : ∀ r ∈ W, ∀ L, ∀ q ∈ r L, L.Nonempty
  /-- Assign duties to founders so their union gives the observed output at every live entry. -/
  give : ∀ r ∈ W, ∃ a : P → Set D, ∀ L, ∀ q ∈ r L, ∀ y,
    y ∈ t.out q ↔ ∃ p ∈ L, y ∈ a p
  /-- An allowed transformation sends a viable row to another viable row. -/
  suffix : ∀ r ∈ W, ∀ h ∈ H, move h r ∈ W
  /-- Each event admits a mask that preserves viability and leaves excluded states fixed. -/
  legal : ∀ r ∈ W, ∀ e, ∃ J, t.advance r e J ∈ W ∧
    ∀ L, ∀ q ∈ r L, ¬(L ∩ J).Nonempty → t.step e q = q

section Necessity

variable (c : Charter E N) (g : N) (f : P → N) (d : D → N)

/-- Direct images along a word, even on bases where some gate would fail. -/
private def raw (B : Set N) : List E → Set N
  | [] => B
  | e :: w => c.transmit e (raw B w)

private theorem raw_eq {B : Set N} {w : List E} (hw : c.authorized B w) :
    raw c B w = c.stock B w := by
  induction w with
  | nil => rfl
  | cons e w ih => rw [raw, ih hw.1, Charter.stock, Charter.update, ite_eq_left hw.2]

private theorem raw_mem {L : Set P} (hl : L.Nonempty) (w : List E) (n : N) :
    n ∈ raw c (basis g f L) w ↔ ∃ p ∈ L, n ∈ raw c (basis g f {p}) w := by
  induction w generalizing n with
  | nil =>
    simp only [raw, basis, image_singleton, mem_insert_iff, mem_image, mem_singleton_iff]
    obtain ⟨p, hp⟩ := hl
    grind
  | cons e w ih =>
    simp only [raw, Charter.transmit, mem_ofPred_eq, ih]
    grind

/-- The row of outcomes on nonempty bases authorizing the entire word. -/
def actual (w : List E) : Row P Q := fun L ↦ {q |
  L.Nonempty ∧ c.authorized (basis g f L) w ∧ q = t.act w (t.root L)}

variable {t c g f d}

theorem Explains.enabled (h : t.Explains c g f d) {L w e} (r : t.Revealed L w e) :
    c.enabled e (c.stock (basis g f L) w) := by
  obtain ⟨v, hv⟩ := r
  exact c.enabled_of_future_change (fun F ↦ d ⁻¹' F) (v := v) (by
    simpa only [h.2.2, answer] using hv)

theorem necessary (red : t.Reduced) (hc : t.Explains c g f d) :
    t.Viable (t.act '' {w | c.authorized {g} w}) (range (actual t c g f)) := by
  have force (L w e) (ne : t.step e (t.act w (t.root L)) ≠ t.act w (t.root L)) :=
    hc.enabled ((red.revealed_iff L w e).mpr ne)
  obtain ⟨inj, pg, read⟩ := hc
  constructor
  · intro L
    change t.out (t.act [] (t.root L)) = ∅
    rw [← read, Charter.stock]
    apply eq_empty_of_forall_notMem
    intro y hy
    rcases hy with he | ⟨p, _, he⟩
    · have := @inj (.inr (.inr y)) (.inl ()) he
      contradiction
    · have := @inj (.inr (.inl p)) (.inr (.inr y)) he
      simp at this
  · exact ⟨[], trivial, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ⟨v ++ w, (c.authorized_append ..).mpr
      ⟨hw, (c.permanent_suffix pg (mem_singleton g) hv w).1⟩, t.act_append ..⟩
  · rintro _ ⟨w, hw, rfl⟩ e ne
    exact ⟨e :: w, ⟨hw, by simpa using force ∅ w e ne⟩, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩ q
    obtain ⟨L, w, rfl⟩ := red.reach q
    rw [← comp_apply (f := t.act v) (g := t.act w), ← t.act_append, ← read, ← read, basis_empty]
    exact preimage_mono (c.permanent_suffix pg (show g ∈ basis g f L from Or.inl rfl) hv w).2
  · exact ⟨[], by ext; simp [actual, start, Charter.authorized, act]⟩
  · rintro _ ⟨w, rfl⟩ L q hq
    exact hq.1
  · rintro _ ⟨w, rfl⟩
    refine ⟨fun p ↦ d ⁻¹' raw c (basis g f {p}) w, ?_⟩
    rintro L q ⟨hl, hw, rfl⟩ y
    rw [← read, ← raw_eq c hw]
    exact raw_mem c g f hl w (d y)
  · rintro _ ⟨w, rfl⟩ _ ⟨v, hv, rfl⟩
    refine ⟨v ++ w, ?_⟩
    ext L q
    have suffix := (c.permanent_suffix pg (show g ∈ basis g f L from Or.inl rfl) hv w).1
    simp [actual, move, Charter.authorized_append, suffix, act_append, eq_comm, and_assoc]
  · rintro _ ⟨w, rfl⟩ e
    let J := {p | c.enabled e (raw c (basis g f {p}) w)}
    have hits (L : Set P) (hl : L.Nonempty) (hw : c.authorized (basis g f L) w) :
        (L ∩ J).Nonempty ↔ c.enabled e (c.stock (basis g f L) w) := by
      rw [← raw_eq c hw]
      simp only [J, Charter.enabled, Set.Nonempty, mem_inter_iff, mem_ofPred_eq, raw_mem c g f hl]
      grind
    refine ⟨J, ⟨e :: w, ?_⟩, ?_⟩
    · ext L q
      simp only [actual, advance, move, mem_ofPred_eq, mem_image, act, comp_apply,
        Charter.authorized]
      grind
    · rintro L q ⟨hl, hw, rfl⟩ hn
      exact by_contra fun ne ↦ hn ((hits L hl hw).mpr (force L w e ne))

end Necessity

namespace Viable

variable {t} {H : Set (Q → Q)} {W : Set (Row P Q)} (v : t.Viable H W)

open scoped Classical in
/-- A choice of duties per founder witnessing the output condition of a viable row. -/
noncomputable def allocation (r : Row P Q) : P → Set D :=
  if hr : r ∈ W then (v.give r hr).choose else fun _ ↦ ∅

theorem allocated {r : Row P Q} (hr : r ∈ W) {L : Set P} {q : Q} (hq : q ∈ r L) (y : D) :
    y ∈ t.out q ↔ ∃ p ∈ L, y ∈ v.allocation r p := by
  rw [allocation, dite_eq_left hr]
  exact (v.give r hr).choose_spec L q hq y

open scoped Classical in
/-- Prefer every founder when the whole successor row is viable. This
prevents a permanent grant from enabling an unintended transition. -/
noncomputable def mask (r : Row P Q) (e : E) : Set P :=
  if move (t.step e) r ∈ W then univ
  else if hr : r ∈ W then (v.legal r hr e).choose else ∅

/-- The row reached using the chosen mask for the event. -/
noncomputable def nextRow (r : Row P Q) (e : E) := t.advance r e (v.mask r e)

theorem full {r : Row P Q} (hr : r ∈ W) {e : E} (hm : move (t.step e) r ∈ W) :
    v.mask r e = univ ∧ v.nextRow r e = move (t.step e) r := by
  have eq : v.mask r e = univ := ite_eq_left hm
  refine ⟨eq, ?_⟩
  ext L q
  simp only [nextRow, advance, eq, inter_univ, mem_ofPred_eq, and_iff_right_iff_imp]
  rintro ⟨x, hx, _⟩
  exact v.live r hr L x hx

theorem chosen {r : Row P Q} (hr : r ∈ W) (e : E) :
    v.nextRow r e ∈ W ∧ ∀ L, ∀ q ∈ r L, ¬(L ∩ v.mask r e).Nonempty → t.step e q = q := by
  by_cases hm : move (t.step e) r ∈ W
  · rw [(v.full hr hm).1, (v.full hr hm).2]
    exact ⟨hm, fun L q hq hn ↦ False.elim (hn (by simpa using v.live r hr L q hq))⟩
  · rw [nextRow, mask, ite_eq_right hm, dite_eq_left hr]
    exact (v.legal r hr e).choose_spec

/-- A transformation, a founder carrying a row, or a visible duty. -/
abbrev Token (P Q D : Type) := (Q → Q) ⊕ ((P × Row P Q) ⊕ D)

/-- A permanent copy carrying a state transformation. -/
def perm (h : Q → Q) : Token P Q D := .inl h
/-- An optional founder labeled with its current row. -/
def opt (p : P) (r : Row P Q) : Token P Q D := .inr (.inl (p, r))
/-- A visible duty emitted at the current step. -/
def duty (y : D) : Token P Q D := .inr (.inr y)

/-- Permanent copies track transformations. Optional founders carry the
common row, even when some other bases have left that row. Duties are
read at the current step and have no descendants. -/
noncomputable def charter : Charter E (Token P Q D) where
  grants e := {n | match n with
    | .inl h => t.step e ∘ h ∈ H
    | .inr (.inl (p, r)) => p ∈ v.mask r e
    | .inr (.inr _) => False}
  sends e n := match n with
    | .inl h => {z | z = perm id ∨ (t.step e ∘ h ∈ H ∧
        (z = perm (t.step e ∘ h) ∨ ∃ y ∈ t.out (t.step e (h (t.root ∅))), z = duty y))}
    | .inr (.inl (p, r)) => {z | z = opt p (v.nextRow r e) ∨
        ∃ y ∈ v.allocation (v.nextRow r e) p, z = duty y}
    | .inr (.inr _) => ∅

variable {F : Set (Token P Q D)} {e : E} {q : Q}

private theorem gate :
    v.charter.enabled e F ↔ (∃ h, perm h ∈ F ∧ t.step e ∘ h ∈ H) ∨
      ∃ p r, opt p r ∈ F ∧ p ∈ v.mask r e := by
  simp [Charter.enabled, charter, Set.Nonempty, Sum.exists, Prod.exists, perm, opt]

private theorem transmitted (hi : perm id ∈ F) (h : Q → Q) :
    perm h ∈ v.charter.transmit e F ↔ h = id ∨
      ∃ k, perm k ∈ F ∧ t.step e ∘ k ∈ H ∧ h = t.step e ∘ k := by
  simp [Charter.transmit, charter, Sum.exists, Prod.exists, perm, duty, opt]
  grind [perm]

private theorem carried (p : P) (r : Row P Q) :
    opt p r ∈ v.charter.transmit e F ↔ ∃ s, opt p s ∈ F ∧ r = v.nextRow s e := by
  simp [Charter.transmit, charter, Sum.exists, Prod.exists, perm, duty, opt]

private theorem emitted (y : D) :
    duty y ∈ v.charter.transmit e F ↔
      (∃ h, perm h ∈ F ∧ t.step e ∘ h ∈ H ∧ y ∈ t.out (t.step e (h (t.root ∅)))) ∨
      ∃ p r, opt p r ∈ F ∧ y ∈ v.allocation (v.nextRow r e) p := by
  simp [Charter.transmit, charter, Sum.exists, Prod.exists, perm, duty, opt, eq_comm]

/-- At the empty basis, every permanent copy is a suffix of the transformation
that gives the current state. There are no optional founders. -/
private def PermanentState (t : AttemptTable E P Q D) (H : Set (Q → Q))
    (F : Set (Token P Q D)) (q : Q) : Prop :=
  ∃ a ∈ H, perm a ∈ F ∧ q = a (t.root ∅) ∧
    (∀ p r, opt p r ∉ F) ∧ ∀ h, perm h ∈ F → ∃ k ∈ H, a = h ∘ k

/-- Optional founders carry the same row. Every permanent copy acts as a
suffix on some earlier viable row. -/
private def FounderState (W : Set (Row P Q)) (L : Set P) (F : Set (Token P Q D)) (q : Q) : Prop :=
  ∃ r ∈ W, q ∈ r L ∧ (∀ p s, opt p s ∈ F ↔ p ∈ L ∧ s = r) ∧
    ∀ h, perm h ∈ F → ∃ s ∈ W, r = move h s

private structure Tracks (_v : t.Viable H W) (L : Set P) (F : Set (Token P Q D)) (q : Q) :
    Prop where
  identity : perm id ∈ F
  output : duty ⁻¹' F = t.out q
  state : PermanentState t H F q ∨ FounderState W L F q

private theorem at_root (L : Set P) :
    v.Tracks L (basis (perm id) (fun p ↦ opt p t.start) L) (t.root L) := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · rw [v.initial]
    ext
    simp [basis, duty, perm, opt]
  · rcases L.eq_empty_or_nonempty with rfl | hl
    · left
      refine ⟨id, v.one, Or.inl rfl, rfl, ?_, ?_⟩
      · simp [opt, perm]
      · intro h hh
        obtain rfl : h = id := by simpa [perm] using hh
        exact ⟨id, v.one, rfl⟩
    · right
      refine ⟨_, v.first, ⟨hl, rfl⟩, ?_, ?_⟩
      · simp [basis, opt, perm, eq_comm]
      · intro h hh
        obtain rfl : h = id := by simpa [basis, opt, perm] using hh
        exact ⟨_, v.first, (move_id _).symm⟩

variable {L : Set P}

private theorem transmit_permanent (hi : perm id ∈ F) (state : PermanentState t H F q)
    (en : v.charter.enabled e F) : v.Tracks L (v.charter.transmit e F) (t.step e q) := by
  obtain ⟨a, _, pa, rfl, no, suf⟩ := state
  have ha : t.step e ∘ a ∈ H := by
    rcases v.gate.mp en with ⟨h, ph, hh⟩ | ⟨p, r, hp, _⟩
    · obtain ⟨k, hk, rfl⟩ := suf h ph
      exact v.mul _ hh k hk
    · exact (no p r hp).elim
  refine ⟨(v.transmitted hi _).mpr (.inl rfl), ?_, .inl ⟨_, ha,
    (v.transmitted hi _).mpr (.inr ⟨a, pa, ha, rfl⟩), rfl, ?_, ?_⟩⟩
  · ext y
    rw [mem_preimage, v.emitted]
    refine ⟨?_, fun hy ↦ .inl ⟨a, pa, ha, hy⟩⟩
    rintro (⟨h, ph, hh, hy⟩ | ⟨p, r, hp, _⟩)
    · obtain ⟨k, _, rfl⟩ := suf h ph
      exact v.bound _ hh (k (t.root ∅)) hy
    · exact (no p r hp).elim
  · intro p r hp
    obtain ⟨s, hs, _⟩ := (v.carried p r).mp hp
    exact no p s hs
  · intro h ph
    rcases (v.transmitted hi h).mp ph with rfl | ⟨b, pb, _, rfl⟩
    · exact ⟨_, ha, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := suf b pb
      exact ⟨k, hk, rfl⟩

private theorem transmit_founders (hi : perm id ∈ F) (state : FounderState W L F q)
    (en : v.charter.enabled e F) : v.Tracks L (v.charter.transmit e F) (t.step e q) := by
  obtain ⟨r, hr, hq, op, suf⟩ := state
  have fullCopy (h : Q → Q) (ph : perm h ∈ F) (hh : t.step e ∘ h ∈ H) :
      v.mask r e = univ ∧ ∃ s ∈ W, v.nextRow r e = move (t.step e ∘ h) s := by
    obtain ⟨s, hs, rfl⟩ := suf h ph
    have hm := v.suffix _ hs _ hh
    rw [move_comp] at hm
    obtain ⟨all, he⟩ := v.full hr hm
    exact ⟨all, s, hs, by rw [move_comp, he]⟩
  have hit : (L ∩ v.mask r e).Nonempty := by
    rcases v.gate.mp en with ⟨h, ph, hh⟩ | ⟨p, s, hp, hj⟩
    · rw [(fullCopy h ph hh).1, inter_univ]
      exact v.live r hr L q hq
    · obtain ⟨hl, rfl⟩ := (op p s).mp hp
      exact ⟨p, hl, hj⟩
  have hn := (v.chosen hr e).1
  have live : t.step e q ∈ v.nextRow r e L := ⟨hit, q, hq, rfl⟩
  refine ⟨(v.transmitted hi _).mpr (.inl rfl), ?_, .inr ⟨_, hn, live, ?_, ?_⟩⟩
  · ext y
    rw [mem_preimage, v.emitted]
    constructor
    · rintro (⟨h, ph, hh, hy⟩ | ⟨p, s, hp, hy⟩)
      · obtain ⟨s, _, rfl⟩ := suf h ph
        obtain ⟨x, _, rfl⟩ := hq
        exact v.bound _ hh x hy
      · obtain ⟨hl, rfl⟩ := (op p s).mp hp
        exact (v.allocated hn live y).mpr ⟨p, hl, hy⟩
    · intro hy
      obtain ⟨p, hl, hp⟩ := (v.allocated hn live y).mp hy
      exact Or.inr ⟨p, r, (op p r).mpr ⟨hl, rfl⟩, hp⟩
  · intro p s
    simp [v.carried, op]
  · intro h ph
    rcases (v.transmitted hi h).mp ph with rfl | ⟨b, pb, hb, rfl⟩
    · exact ⟨_, hn, (move_id _).symm⟩
    · exact (fullCopy b pb hb).2

private theorem progress (hf : v.Tracks L F q) (e : E) :
    v.Tracks L (v.charter.update e F) (t.step e q) := by
  rw [Charter.update]
  split
  · rename_i en
    exact hf.state.elim (fun h ↦ v.transmit_permanent hf.identity h en)
      (fun h ↦ v.transmit_founders hf.identity h en)
  · rename_i en
    rw [v.gate] at en
    suffices t.step e q = q by rwa [this]
    rcases hf.state with ⟨a, ha, pa, rfl, _⟩ | ⟨r, hr, hq, op, _⟩
    · exact by_contra fun ne ↦ en (.inl ⟨a, pa, v.change _ ha e ne⟩)
    · apply (v.chosen hr e).2 L q hq
      rintro ⟨p, hl, hj⟩
      exact en (.inr ⟨p, r, (op p r).mpr ⟨hl, rfl⟩, hj⟩)

theorem explains :
    t.Explains v.charter (perm id) (fun p ↦ opt p t.start) duty := by
  refine ⟨?_, fun _ ↦ Or.inl rfl, ?_⟩
  · rintro (⟨⟩ | p | y) (⟨⟩ | a | z) <;> simp [opt, duty, perm]
  · intro L w
    suffices v.Tracks L (v.charter.stock (basis (perm id) (fun p ↦ opt p t.start) L) w)
        (t.act w (t.root L)) from this.output
    induction w with
    | nil => exact v.at_root L
    | cons e w ih => exact v.progress ih e

include v in
theorem sufficient [Finite P] [Finite Q] [Finite D] : t.Realizable :=
  ⟨Token P Q D, inferInstance, _, _, _, _, v.explains⟩

end Viable

/-- The test quantifies only over finite sets determined by the data.
In particular it has no parameter bounding the number of hidden standards. -/
theorem realizable_iff [Finite P] [Finite Q] [Finite D] (red : t.Reduced) :
    t.Realizable ↔ ∃ H W, t.Viable H W := by
  constructor
  · rintro ⟨N, _, c, g, f, d, hc⟩
    exact ⟨_, _, necessary red hc⟩
  · rintro ⟨H, W, v⟩
    exact v.sufficient

/-- Some finite explanation authorizes every word from every basis. -/
def Universal : Prop :=
  ∃ (N : Type) (_ : Finite N) (c : Charter E N) (g : N) (f : P → N) (d : D → N),
    t.Explains c g f d ∧ ∀ L w, c.authorized (basis g f L) w

/-- A single comparison of three answers only needs authorization
of the word at the two smaller bases. -/
theorem Explains.answer_union {t : AttemptTable E P Q D} {c : Charter E N}
    {g : N} {f : P → N} {d : D → N} (h : t.Explains c g f d) {L M : Set P} {v : List E}
    (hl : c.authorized (basis g f L) v) (hm : c.authorized (basis g f M) v) :
    t.answer (L ∪ M) v = t.answer L v ∪ t.answer M v := by
  have eq : basis g f (L ∪ M) = basis g f L ∪ basis g f M := by
    ext; simp [basis, image_union, or_assoc]
  simp only [answer, ← h.2.2, eq, (c.combine hl hm).2, preimage_union]

/-- Deciding whether every attempt could count needs just two laws
in addition to the initial condition. -/
theorem universal_iff [Finite P] [Finite Q] [Finite D] (red : t.Reduced) :
    t.Universal ↔ (∀ L, t.out (t.root L) = ∅) ∧
      (∀ L M v, t.answer (L ∪ M) v = t.answer L v ∪ t.answer M v) ∧
      (∀ v w, t.answer ∅ v ⊆ t.answer ∅ (v ++ w)) := by
  constructor
  · rintro ⟨N, _, c, g, f, d, hc, valid⟩
    refine ⟨(necessary red hc).initial, ?_, ?_⟩
    · exact fun L M v ↦ hc.answer_union (valid L v) (valid M v)
    · intro v w
      have hv := valid ∅ v
      rw [basis_empty] at hv
      simp only [answer, ← hc.2.2, basis_empty]
      exact preimage_mono (c.permanent_suffix hc.2.1 (mem_singleton g) hv w).2
  · rintro ⟨init, join, sub⟩
    let row := fun w ↦ move (t.act w) t.start
    have mem (w L q) : q ∈ row w L ↔ L.Nonempty ∧ q = t.act w (t.root L) := by
      simp [row, move, start, eq_comm]
    have union (v : List E) (L : Set P) (hl : L.Nonempty) (y : D) :
        y ∈ t.answer L v ↔ ∃ p ∈ L, y ∈ t.answer {p} v := by
      induction L, Set.toFinite L using Set.Finite.induction_on with
      | empty => simp at hl
      | @insert p L _ _ ih =>
        rcases L.eq_empty_or_nonempty with rfl | h
        · simp
        · rw [← singleton_union, join, mem_union, ih h]
          simp
    have cert : t.Viable (range t.act) (range row) := by
      refine ⟨init, ⟨[], rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
        exact ⟨_, t.act_append v w⟩
      · rintro _ ⟨w, rfl⟩ e _
        exact ⟨e :: w, rfl⟩
      · rintro _ ⟨v, rfl⟩ q
        obtain ⟨L, w, rfl⟩ := red.reach q
        have le := join ∅ L (v ++ w)
        rw [empty_union] at le
        have h := (sub v w).trans (union_subset_iff.mp le.ge).1
        simpa [answer, act_append] using h
      · exact ⟨[], by simp [row, act]⟩
      · rintro _ ⟨w, rfl⟩ L q hq
        exact ((mem ..).mp hq).1
      · rintro _ ⟨w, rfl⟩
        refine ⟨fun p ↦ t.answer {p} w, ?_⟩
        intro L q hq
        obtain ⟨hl, rfl⟩ := (mem ..).mp hq
        exact union w L hl
      · rintro _ ⟨w, rfl⟩ _ ⟨v, rfl⟩
        exact ⟨v ++ w, by simp only [row, act_append, move_comp]⟩
      · rintro _ ⟨w, rfl⟩ e
        refine ⟨univ, ⟨e :: w, ?_⟩, ?_⟩
        · ext L q
          simp only [mem, advance, move, mem_ofPred_eq, mem_image, inter_univ, act, comp_apply]
          grind
        · intro L q hq hn
          rw [inter_univ] at hn
          exact (hn ((mem ..).mp hq).1).elim
    refine ⟨Viable.Token P Q D, inferInstance, _, _, _, _, cert.explains, ?_⟩
    intro L w
    induction w with
    | nil => trivial
    | cons e w ih =>
      exact ⟨ih, ⟨Viable.perm id, cert.charter.persists cert.explains.2.1 (Or.inl rfl) w,
        [e], rfl⟩⟩

end AttemptTable
end Normative
