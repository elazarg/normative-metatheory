import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Order.Comparable
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Z1
open Function Set

variable {J Z B W G : Type*}

def f1 (k : J → Z) (v : J → B) (x1 : B → G) (g : Z → G) : Prop :=
  Surjective k ∧ ∀ j, x1 (v j) = g (k j)

end Z1

namespace Z1

@[ext] structure D1 (N : Type*) where
  p1 : Set N → Set N
  p2 : ∀ S, p1 S ⊆ S

@[ext] structure D2 (N : Type*) where
  p3 : N → N → Prop
  p4 (n : N) : p3 n n
  p5 {n o l : N} : p3 n o → p3 o l → p3 n l

variable {N E : Type*}

def f2 (Y : Set E) (K : E → Set N) (n : N) : Set E :=
  {e | e ∈ Y ∧ n ∉ K e}

namespace D1

def f3 (x2 : N → N → Prop) : D1 N where
  p1 S := {n | n ∈ S ∧ ∀ o ∈ S, x2 n o}
  p2 _ _ j := j.1

def f4 (Y : Set E) (K : E → Set N) : D1 N where
  p1 S := {n | n ∈ S ∧ f2 Y K n = ∅}
  p2 _ _ j := j.1

def f5 (R : D1 N) : Prop :=
  ∀ {S U : Set N} {n : N}, S ⊆ U → n ∈ S → n ∈ R.p1 U → n ∈ R.p1 S

def f6 (R : D1 N) : Prop :=
  ∀ {P : Set (Set N)} {n : N}, P.Nonempty →
    (∀ S ∈ P, n ∈ R.p1 S) → n ∈ R.p1 (⋃₀ P)

end D1

namespace D2

def f7 (M : D2 N) : D1 N :=
  D1.f3 M.p3

def f8 (M : D2 N) : D1 N :=
  D1.f3 fun n o => M.p3 o n → M.p3 n o

def f9 (Y : Set E) (K : E → Set N) : D2 N where
  p3 n o := f2 Y K n ⊆ f2 Y K o
  p4 _ := Set.Subset.rfl
  p5 := Set.Subset.trans

end D2
end Z1

namespace Z1
open Set Function

abbrev D3 (Z D : Type*) := Z → D → Set Z

@[ext] structure D4 (Z D : Type*) where
  p6 : D3 Z D
  p7 : D3 Z D
  p8 (z : Z) (d : D) : Disjoint (p6 z d) (p7 z d)

namespace D4

variable {J Z D Y : Type*}

def f10 (F : D4 Z D) : D3 Z D :=
  fun z d ↦ F.p6 z d ∪ F.p7 z d

def f11 (I : D3 Z D) (x14 : Z → D → Z → Prop) : D4 Z D where
  p6 z d := {q | q ∈ I z d ∧ x14 z d q}
  p7 z d := {q | q ∈ I z d ∧ ¬x14 z d q}
  p8 _ _ := Set.disjoint_left.mpr fun _ j t ↦ t.2 j.2

def f12 (F : D4 Z D) (C : Z → Y) : Prop :=
  ∀ ⦃z d q⦄, q ∈ F.p7 z d → C q = C z

structure D5 (k : J → Z) (F : D4 J D) (V : D4 Z D) : Prop where
  p9 : Surjective k
  p10 (j : J) (d : D) : k '' F.p6 j d = V.p6 (k j) d
  p11 (j : J) (d : D) : k '' F.p7 j d = V.p7 (k j) d

def f13 (F : D4 J D) (k : J → Z) : Prop :=
  (∀ d, FactorsThrough (fun j ↦ k '' F.p6 j d) k) ∧
  (∀ d, FactorsThrough (fun j ↦ k '' F.p7 j d) k) ∧
  ∀ j d, Disjoint (k '' F.p6 j d) (k '' F.p7 j d)

end D4
end Z1

namespace Z1
open Function Set

variable {Z D E P B W : Type*}

abbrev D6 (N : P → Type*) := ∀ p, D2 (N p) × D1 (N p)

@[ext] structure D7 (Z D E : Type*) (N : P → Type*) extends D4 Z D where
  p12 : Z → Set E
  p13 : Z → D6 N
  p14 : toD4.f12 p12

structure D8 (Z E : Type*) (N : P → Type*) (B W : Type*) where
  p15 : Set (Z → Set E)
  p16 : B × Set E → D6 N
  p17 : W × Set E → Prop

structure D9 (I : D3 Z D) where
  p18 : Z
  p19 : D
  p20 : Z
  p21 : p20 ∈ I p18 p19

variable {N : P → Type*}

namespace D7

def f14 (t : D7 Z D E N) (z : Z) (p : P) := (t.p13 z p).1

def f15 (t : D7 Z D E N) (z : Z) (p : P) := (t.p13 z p).2

variable {J : Type*}

structure D10 (k : J → Z) (t : D7 J D E N) (u : D7 Z D E N) : Prop where
  p22 : D4.D5 k t.toD4 u.toD4
  p23 (j : J) : t.p12 j = u.p12 (k j)
  p24 (j : J) : t.p13 j = u.p13 (k j)

end D7

namespace D8

variable (I : D3 Z D) (f : Z → B) (v : Z → D → Z → W)

def f16 (T : D8 Z E N B W) : Set (D7 Z D E N) :=
  {t | t.p12 ∈ T.p15 ∧
    t.p13 = (fun z ↦ T.p16 (f z, t.p12 z)) ∧
    t.toD4 = D4.f11 I (fun z d q ↦ T.p17 (v z d q, t.p12 z))}

end D8
end Z1

namespace Z1
open Set

variable {P : Type*}

inductive D11 (Z D E : Type*) (N : P → Type*) where
  | c1 (e : E)
  | c2 (p : P) (n : N p)
  | c3 (p : P) (n o : N p)
  | c4 (d : D) (q : Z)

structure D12 (Z D E : Type*) (N : P → Type*) where
  p25 : D3 Z D
  p26 : Z → ∀ p, E → Set (N p)
  p27 : Z → Set E
  p28 : Z → D → Z → Set E
  p29 : Z → E → Z → E → Prop := fun _ _ _ _ ↦ False

variable {Z D E : Type*} {N : P → Type*}

def D7.f17 (t : D7 Z D E N) (z : Z) : Set (D11 Z D E N) :=
  {h | match h with
    | .c1 e => e ∈ t.p12 z
    | .c2 p n => n ∉ (t.f15 z p).p1 {n}
    | .c3 p n o => ¬ (t.f14 z p).p3 n o
    | .c4 d q => q ∈ t.p6 z d}

namespace D12

variable (r : D12 Z D E N)

def f18 (C : Z → Set E) : Prop :=
  ∀ z e q s, r.p29 z e q s → e ∈ C z → s ∈ C q

def f19 : D8 Z E N Z (Set E) where
  p15 := {C | r.f18 C}
  p16 := fun (z, Y) p ↦
    (D2.f9 Y (r.p26 z p),
     D1.f4 (Y ∩ r.p27 z) (r.p26 z p))
  p17 := fun (X, Y) ↦ (Y ∩ X).Nonempty

def f20 := r.f19.f16 r.p25 id r.p28

def f21 (z : Z) (e : E) : D11 Z D E N → Prop
  | .c1 s => e = s
  | .c2 p n => e ∈ r.p27 z ∧ n ∉ r.p26 z p e
  | .c3 p n o => n ∉ r.p26 z p e ∧ o ∈ r.p26 z p e
  | .c4 d q => q ∈ r.p25 z d ∧ e ∈ r.p28 z d q

variable (x17 : Z → Set (D11 Z D E N))

inductive D13 : Z → E → Prop where
  | c5 {z e h} : h ∈ x17 z → r.f21 z e h → D13 z e
  | c6 {z e q s} : r.p29 z e q s → D13 q s → D13 z e
  | c7 {z d q e} : q ∈ r.p25 z d → (∀ x ∈ r.p28 z d q, D13 z x) →
      D13 z e → D13 q e
  | c8 {z d q e} : q ∈ r.p25 z d → (∀ x ∈ r.p28 z d q, D13 z x) →
      D13 q e → D13 z e

def f22 (z : Z) : Set E := {e | ¬ r.D13 x17 z e}

def f23 (x16 x17 : Z → Set (D11 Z D E N)) : Set (D7 Z D E N) :=
  {t ∈ r.f20 | (∀ z, Disjoint (x17 z) (t.f17 z)) ∧ x16 ≤ t.f17}

def f24 (x17 : Z → Set (D11 Z D E N)) (z : Z) (h : D11 Z D E N) (q : Z) :
    Set (D11 Z D E N) := {k | k ∈ x17 q ∨ z = q ∧ h = k}

end D12
end Z1

namespace Z1
open Function Set

variable {Z E B D P : Type*}

def f25 (i : Z → B) (S : Z → Set E) (z : Z) : Set E :=
  {e | ∀ q, i q = i z → e ∈ S q}

namespace Z2

variable {N : P → Type*}

def f26 : D3 (List D) D := fun a d ↦ {d :: a}

def f27 (t : D7 (List D) D E N) (W : Set D) (S : List D → Set E) :
    List D → Set E
  | [] => ∅
  | d :: a => {e | e ∈ S (d :: a) ∧
      (e ∈ f27 t W S a ∨ (d ∈ W ∧ d :: a ∈ t.p6 a d ∧ e ∉ S a))}

def f28 (F : Set E) (W : Set D) (t s : D7 (List D) D E N) : Prop :=
  s.f10 = f26 ∧ ∀ a, t.p12 a ∩ F = f27 t W s.p12 a ∩ F

def f29 (F : Set E) (W : Set D) (t : D7 (List D) D E N) : Prop :=
  t.p12 [] ∩ F = ∅ ∧ ∀ a d e, e ∈ F → e ∈ t.p12 (d :: a) → e ∉ t.p12 a → d ∈ W

end Z2
end Z1

namespace Z1
open Set

structure D14 (D E : Type*) where
  p30 : D → Set E
  p31 : D → E → Set E

namespace D14

variable {D E P : Type*} {N : P → Type*} (r : D14 D E)

def f30 (d : D) (Y : Set E) : Prop := (Y ∩ r.p30 d).Nonempty

def f31 (d : D) (Y : Set E) : Set E := {e | ∃ l ∈ Y, e ∈ r.p31 d l}

open scoped Classical in
noncomputable def f32 (d : D) (Y : Set E) : Set E :=
  if r.f30 d Y then r.f31 d Y else Y

noncomputable def f33 (V : Set E) : List D → Set E
  | [] => V
  | d :: a => r.f32 d (f33 V a)

def f34 (V : Set E) : List D → Prop
  | [] => True
  | d :: a => f34 V a ∧ r.f30 d (r.f33 V a)

section

variable (x15 : ∀ p, E → Set (N p))

def f35 (Y : Set E) : D6 N := fun p ↦
  let m := D2.f9 Y (x15 p)
  (m, m.f8)

noncomputable def f36 (V : Set E) : D7 (List D) D E N where
  toD4 := D4.f11 Z2.f26 (fun a d _ ↦ r.f30 d (r.f33 V a))
  p12 := r.f33 V
  p13 a := f35 x15 (r.f33 V a)
  p14 := by
    rintro a d q ⟨x3,j⟩
    change q = d :: a at x3
    rw [x3, f33, f32, ite_eq_right j]

noncomputable def f37 : D8 (List D) E N Unit D where
  p15 := range r.f33
  p16 b := f35 x15 b.2
  p17 b := r.f30 b.1 b.2

end
end D14
end Z1

namespace Z1
open Set

variable {Z J D G : Type*}

def f38 (x4 x5 : Set G) : Prop := x4.Nonempty ∧ x4 ⊆ x5

namespace D4

def f39 (F : D4 Z D) (z : Z) (d : D) (O : Set Z) : Prop :=
  f38 (F.p6 z d) O ∧ F.p7 z d = ∅

def f40 (F : D4 Z D) : List (D × Bool) → Z → Set Z
  | [], z => {z}
  | (d, v) :: a, z =>
    {q | ∃ i ∈ (if v then F.p6 z d else F.p7 z d), q ∈ f40 F a i}

end D4

open scoped Classical in
noncomputable def f41 (B : Set J) (M : J → Set G) : Option (Set G) :=
  if ∀ j ∈ B, (M j).Nonempty then some (⋃ j ∈ B, M j) else none

end Z1

namespace Z1.Z3
open Set
open scoped Classical

structure D15 (B X K : Type*) where
  p32 : Set X
  p33 : p32.Finite
  p34 : X → Set B
  p35 : X → Bool
  p36 : X → K

variable {B X K : Type*}

section

variable (h : D15 B X K) (V : Set B)

def f42 : Set X := {x ∈ h.p32 | h.p34 x ⊆ V}

def f43 : Set Bool := h.p35 '' f42 h V

end

variable [Preorder K] (h : D15 B X K) (V : Set B)

def f44 : Set Bool :=
  h.p35 '' {x | MaximalFor (· ∈ f42 h V) h.p36 x}

noncomputable def f45 : Option Bool :=
  if {true} = f44 h V then some true
  else if {false} = f44 h V then some false
  else none

noncomputable def f46 : Bool := decide (true ∈ f43 h V ∧ false ∈ f43 h V)

def f47 (x18 : Option Bool) (x6 : Bool) : Set Bool :=
  if x6 then univ else {v | x18 = some v}

end Z1.Z3

namespace Z1.Z4
open Finset

variable {D S R : Type*}

def f48 [AddCommMonoid S] (y : Finset D → S) (Z : Finset D) : S :=
  ∑ U ∈ Z.powerset, y U

structure D16 (R D : Type*) where
  p37 : Finset R
  p38 : R → Finset D
  p39 : R → ℕ

variable [DecidableEq D] (p : D16 R D)

def f49 (U : Finset D) : ℕ :=
  ∑ r ∈ p.p37 with p.p38 r = U, p.p39 r

def f50 (A : Finset D) : ℕ :=
  ∑ r ∈ p.p37 with Disjoint (p.p38 r) A, p.p39 r

abbrev D17 (A : Finset D) (x13 : ℕ) :=
  (Σ r : ↥(p.p37.filter fun r ↦ Disjoint (p.p38 r) A), Fin (p.p39 r)) ↪ Fin x13

def f51 (p38 : R → Finset D) (p37 : Finset R) : D16 R D :=
  ⟨p37, p38, fun _ => 1⟩

end Z1.Z4

namespace Z1.Z5
open Set Z3
open scoped Classical

variable {R B X K D : Type*}

abbrev D18 (R : Type*) := R → Option Bool

inductive D19 (R : Type*) where
  | c9 (r : R)
  | c10 (r : R) (x7 : Option Bool)

def f52 (n : D18 R) : Set R := {r | n r = some true}

def f53 (x19 : Set R) (x9 : Option (D18 R)) : Set (D19 R) :=
  {x8 | match x8 with
    | .c9 r => r ∈ x19
    | .c10 r v => ∃ n, x9 = some n ∧ n r = v}

def f54 (R : Type*) : D3 (Option (D18 R)) (D18 R) :=
  fun z n ↦ {q | z = none ∧ q = some n}

variable (x10 : Set R) (x20 : D18 R) (x21 : D18 R → Prop)
  (x11 : D18 R → Set R)

noncomputable def f55 :
    D7 (Option (D18 R)) (D18 R) (D19 R) (fun _ : Unit ↦ D18 R) where
  toD4 := D4.f11 (f54 R) (fun _ n _ ↦ x21 n)
  p12 z := match z with
    | none => f53 x10 none
    | some n => if x21 n then f53 (x11 n) (some n) else f53 x10 none
  p13 z _ :=
    let x2 : Unit → Set (D18 R) := fun _ ↦ {n | z = none → n = x20}
    (D2.f9 univ x2, D1.f4 univ x2)
  p14 := by
    rintro z n q ⟨⟨rfl, rfl⟩, x24⟩
    exact ite_eq_right x24

variable [Preorder K] (x12 : R → D15 B X K) (V : Set B)

noncomputable def f56 : D18 R := fun r ↦ f45 (x12 r) V

noncomputable def f57 [Fintype R] (C : Set (D19 R)) (x22 : R → Finset D)
    (x23 : R → ℕ) : Z4.D16 R D :=
  ⟨Finset.univ.filter (fun r ↦ D19.c9 r ∈ C), x22, x23⟩

def f58 : Set R :=
  {r | D19.c9 r ∈
    (f55 ∅ (f56 x12 V) (fun _ ↦ True) f52).p12 (some (f56 x12 V))}

end Z1.Z5

namespace Z1.Z4
open Finset

structure D20 (R B D : Type*) extends D16 R D where
  p40 : R → Finset B
  p41 : ∀ r ∈ p37, (p40 r).Nonempty

namespace D20

variable {R B D : Type*} [DecidableEq B] [DecidableEq D] (p : D20 R B D)

def f59 (V : Finset B) : D16 R D :=
  { p.toD16 with p37 := p.p37.filter fun r ↦ ¬ Disjoint (p.p40 r) V }

def f60 (U : Finset D) : D16 R B :=
  ⟨p.p37.filter (fun r ↦ p.p38 r = U), p.p40, p.p39⟩

end D20
end Z1.Z4

namespace Z1.Z6
open Finset

variable {K R : Type*} [Preorder K]

inductive D21 (y : K → ℕ) : K → K → ℕ → Prop where
  | c11 (k : K) : D21 y k k 0
  | c12 {k h o e} : k ≤ h → D21 y h o e → D21 y k o e
  | c13 {k h o e} : k ≤ h → D21 y k o e → D21 y h o (y h - y k + e)

def f61 (y : K → ℕ) (P : K → Finset R) : Prop :=
  Monotone P ∧ ∀ k, (P k).card = y k

variable [OrderBot K]

noncomputable def f62 (y : K → ℕ) (n o : K) : ℕ := by
  classical
  exact Nat.find (show ∃ t, D21 y n o t from
    ⟨_, .c13 (bot_le : ⊥ ≤ n) (.c12 bot_le (.c11 o))⟩)

end Z1.Z6

namespace Z1.Z6
open Finset

variable {K R : Type*}

def f63 (P : K → Finset R) : Prop :=
  ∃ m : R → ℕ, ∀ n, (P n).image m = range (P n).card

end Z1.Z6

namespace Z1.Z7

variable {Z N B : Type*}

def f64 (c : Z → B) (U : Z → Set N) (Y : Set Z) (S : Set N) : Prop :=
  ∃ x0 : (c '' Y) → N, ∀ l, x0 l ∈ S ∧ ∀ z ∈ Y, c z = l.val → x0 l ∈ U z

def f65 {J : Type*} (k : J → Z) (m : J → B) : Set (Set Z) :=
  (fun b => k '' {j | m j = b}) '' Set.range m

def f66 (D : Set (Set Z)) (U : Z → Set N) : Prop :=
  ∀ P ∈ D, ∃ n, ∀ z ∈ P, n ∈ U z

def f67 (D : Set (Set Z)) (T : Set Z) : Prop := ∃ P ∈ D, T ⊆ P

end Z1.Z7

namespace Z1.Z8
open Set

def f68 : D4 Bool Unit :=
  D4.f11 (fun _ _ ↦ univ) (fun _ _ q ↦ q = true)

def f69 : D4 Unit Unit :=
  D4.f11 (fun _ _ ↦ univ) (fun _ _ _ ↦ True)

def f70 : Bool → Unit := fun _ ↦ ()

def f71 : D14 Unit Bool := ⟨fun _ ↦ {false}, fun _ _ ↦ univ⟩

noncomputable def f72 : D7 (List Unit) Unit Bool (fun _ : Unit ↦ Bool) :=
  f71.f36 (fun _ e ↦ if e then {true} else univ) {false}

end Z1.Z8
