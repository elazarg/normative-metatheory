module

public import Normative.Origins

/-! Generation by live grants. The event data encode jurisdiction by
giving an event outside jurisdiction no eligible grant. -/

@[expose] public section

namespace Normative
open Set

structure Charter (E N : Type*) where
  grants : E → Set N
  sends : E → N → Set N

namespace Charter

variable {E N A : Type*} {X : A → Type*} (c : Charter E N)

/-- A grant permits the transmission of the *whole* stock. -/
def enabled (e : E) (F : Set N) : Prop := (F ∩ c.grants e).Nonempty

def transmit (e : E) (F : Set N) : Set N := {n | ∃ z ∈ F, n ∈ c.sends e z}

open scoped Classical in
noncomputable def update (e : E) (F : Set N) : Set N :=
  if c.enabled e F then c.transmit e F else F

/-- Each history has one parent, so the gate inspects a stock already determined. -/
noncomputable def stock (B : Set N) : List E → Set N
  | [] => B
  | e :: w => c.update e (stock B w)

theorem generated_iff (B : Set N) (V : List E → Set N) :
    V = c.stock B ↔ V [] = B ∧ ∀ e w, V (e :: w) = c.update e (V w) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨root, step⟩
    funext w
    induction w with
    | nil => exact root
    | cons e w ih => rw [step, ih]; rfl

def authorized (B : Set N) : List E → Prop
  | [] => True
  | e :: w => authorized B w ∧ c.enabled e (c.stock B w)

/-- Grants may lapse. If both bases authorize the whole sequence, combining
them still cannot produce a duty absent in both separate results. -/
theorem combine {B L : Set N} {w : List E} (hb : c.authorized B w) (hl : c.authorized L w) :
    c.authorized (B ∪ L) w ∧ c.stock (B ∪ L) w = c.stock B w ∪ c.stock L w := by
  induction w with
  | nil => exact ⟨trivial, rfl⟩
  | cons e w ih =>
    obtain ⟨prior, eq⟩ := ih hb.1 hl.1
    have en : c.enabled e (c.stock (B ∪ L) w) := by
      rw [eq]
      obtain ⟨g, hg, he⟩ := hb.2
      exact ⟨g, Or.inl hg, he⟩
    refine ⟨⟨prior, en⟩, ?_⟩
    rw [stock, stock, stock, update, ite_eq_left en, update, ite_eq_left hb.2, update, ite_eq_left hl.2, eq]
    ext n
    simp only [transmit, mem_ofPred_eq, mem_union, or_and_right, exists_or]

section
variable (meets : ∀ a, N → Set (X a))

/-- Guidance uses maximal acts under the violation preorder. -/
def assess (F : Set N) : Conduct X := fun a ↦
  let r := Ranking.violations F (meets a)
  (r, r.maximal)

noncomputable def institution (B : Set N) : System (List E) E N X where
  toDynamics := Dynamics.mark History.tree (fun w e _ ↦ c.enabled e (c.stock B w))
  force := c.stock B
  conduct w := assess meets (c.stock B w)
  inertia := by
    rintro w e t ⟨ht,h⟩
    change t = e :: w at ht
    rw [ht, stock, update, ite_eq_right h]

/-- The same kind covers every choice of founding basis. -/
noncomputable def kind : Kind (List E) N X Unit E where
  stocks := range c.stock
  respond i := assess meets i.2
  gate i := c.enabled i.1 i.2

theorem models_eq_range :
    (c.kind meets).models History.tree (fun _ ↦ ()) (fun _ e _ ↦ e) =
      range (c.institution meets) := by
  have mem (B : Set N) : c.institution meets B ∈
      (c.kind meets).models History.tree (fun _ ↦ ()) (fun _ e _ ↦ e) :=
    ⟨⟨B,rfl⟩, rfl, rfl⟩
  apply Set.Subset.antisymm
  · intro k hk
    obtain ⟨B, hB⟩ := hk.1
    exact ⟨B, Kind.force_injective _ _ _ _ (mem B) hk hB⟩
  · rintro _ ⟨B,rfl⟩
    exact mem B

end
end Charter
end Normative
