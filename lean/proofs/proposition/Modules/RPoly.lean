import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Set.Finite.Basic

namespace CX

variable {A k X : Type} [CommRing A] [Field k]

def Z (e : X → A →+* k) (a : A) : Set X := {x | e x a = 0}

def Good (e : X → A →+* k) : Prop :=
  (∀ p : A, Irreducible p → (Z e p = ∅ ∨ (Z e p).Infinite)) ∧
  (∀ p q : A, Irreducible p → Irreducible q → ¬ Associated p q → (Z e p ∩ Z e q).Finite)

end CX
