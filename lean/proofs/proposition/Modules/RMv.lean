import RPick
import Mathlib.Algebra.MvPolynomial.Equiv

namespace CX

noncomputable def ev {I k : Type} [Field k] (f : I → Points → k)
    (x : Points) : MvPolynomial I k →+* k := MvPolynomial.eval fun i => f i x

open MvPolynomial

variable {A B I J k : Type} [CommRing A] [CommRing B] [Field k]

theorem transfer_mv (φ : A ≃+* B) (f : Points → A →+* k) (g : Points → B →+* k)
    (he : ∀ x a, f x a = g x (φ a)) (hg : Good g) (ht : Thin g) :
    Good f ∧ Thin f := by
  have hz : ∀ a, Z f a = Z g (φ a) := fun a => Set.ext fun x =>
    show f x a = 0 ↔ g x (φ a) = 0 by rw [he]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    rw [hz]
    exact hg.1 _ ((MulEquiv.irreducible_iff φ).mpr hp)
  · intro p q hp hq hne
    rw [hz,hz]
    apply hg.2 _ _ ((MulEquiv.irreducible_iff φ).mpr hp)
      ((MulEquiv.irreducible_iff φ).mpr hq)
    exact fun h => hne (by simpa using h.map φ.symm)
  · intro p hp i
    rw [hz]
    exact ht _ (fun h => hp (φ.injective (h.trans (map_zero φ).symm))) i

theorem relabel_mv (φ : I ≃ J) (f : I → Points → k) (g : J → Points → k)
    (he : ∀ i, f i = g (φ i)) (h : Good (ev g) ∧ Thin (ev g)) :
    Good (ev f) ∧ Thin (ev f) := by
  apply transfer_mv (renameEquiv k φ).toRingEquiv _ _ _ h.1 h.2
  intro x p
  change ev f x p = ev g x (renameEquiv k φ p)
  rw [renameEquiv_apply,ev,ev,eval_rename]
  exact congrArg (fun a => eval a p) (funext fun i => congrFun (he i) x)

end CX
