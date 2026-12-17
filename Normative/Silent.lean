module

public import Normative.Reconstruction

/-! Lower bounds on silent standards from attempted inspections.
A negative answer rules out transmission only if the inspection counted.
A later observation can certify this even when the inspection itself
left the duties unchanged. -/

@[expose] public section

namespace Normative
open Set Function

variable {I J Z : Type}

/-- The positive entries are the union of rectangles indexed by Z.
Empty rectangles are allowed. -/
def RectangleCover (M : I → J → Prop) (Z : Type) : Prop :=
  ∃ a : I → Set Z, ∃ b : Z → Set J, ∀ i j, M i j ↔ ∃ z ∈ a i, j ∈ b z

/-- Positive entries on a diagonal need different rectangles if at
least one of the two crossed entries is negative. -/
theorem RectangleCover.diagonal {M : I → I → Prop} (h : RectangleCover M Z)
    (yes : ∀ i, M i i) (cross : ∀ i j, M i j → M j i → i = j) :
    Nonempty (I ↪ Z) := by
  obtain ⟨a, b, cover⟩ := h
  choose z ha hb using fun i ↦ (cover i i).mp (yes i)
  refine ⟨z, fun i j eq ↦ cross i j ((cover i j).mpr ⟨z i, ha i, ?_⟩)
    ((cover j i).mpr ⟨z j, ha j, ?_⟩)⟩
  · rw [eq]; exact hb j
  · rw [← eq]; exact hb i

namespace AttemptTable

variable {E P Q D N : Type} {t : AttemptTable E P Q D}
  {c : Charter E N} {g : N} {f : P → N} {d : D → N}

/-- Count the silent standards in addition to the specified founders. -/
abbrev Extra (g : N) (f : P → N) (d : D → N) :=
  {n : N // n ∉ basis g f univ ∧ n ∉ range d}

/-- Start each row without duties. A counted negative inspection at
the full founding basis rules out every founder as a source. At the
other rows all positives and every certified negative constrain the
same cover. Uncertified negatives leave the entry free. -/
theorem Explains.inspection_bound (h : t.Explains c g f d)
    (L : I → Set P) (w : I → List E) (e : J → E) (y : J → D)
    (empty : ∀ i, t.answer (L i) (w i) = ∅)
    (base : ∀ j, t.Revealed univ [] (e j) ∧ y j ∉ t.answer univ [e j]) :
    ∃ M : I → J → Prop, RectangleCover M (Extra g f d) ∧
      ∀ i j, (y j ∈ t.answer (L i) (e j :: w i) → M i j) ∧
        (t.Revealed (L i) (w i) (e j) → M i j → y j ∈ t.answer (L i) (e j :: w i)) := by
  let F := fun i ↦ c.stock (basis g f (L i)) (w i)
  let a := fun i ↦ {z : Extra g f d | z.val ∈ F i}
  let b := fun z : Extra g f d ↦ {j | d (y j) ∈ c.sends (e j) z.val}
  refine ⟨fun i j ↦ ∃ z ∈ a i, j ∈ b z, ⟨a, b, fun _ _ ↦ Iff.rfl⟩, ?_⟩
  have read (S v x) : x ∈ t.answer S v ↔ d x ∈ c.stock (basis g f S) v := by
    rw [answer, ← h.2.2]; rfl
  intro i j
  have absent (x) : d x ∉ F i := fun hx ↦ by
    have mem := (read _ _ x).mpr hx
    rw [empty] at mem
    exact mem
  rw [read, Charter.stock, Charter.update]
  constructor
  · intro hit
    split at hit
    · obtain ⟨n, hn, sends⟩ := hit
      have new : n ∉ basis g f univ := by
        intro hn'
        apply (base j).2
        rw [read, Charter.stock, Charter.update, ite_eq_left (h.enabled (base j).1)]
        exact ⟨n, hn', sends⟩
      have silent : n ∉ range d := by
        rintro ⟨x, rfl⟩
        exact absent x hn
      exact ⟨⟨n, new, silent⟩, hn, sends⟩
    · exact (absent _ hit).elim
  · rintro counted ⟨z, hz, sends⟩
    rw [ite_eq_left (h.enabled counted)]
    exact ⟨z.val, hz, sends⟩

end AttemptTable
end Normative
