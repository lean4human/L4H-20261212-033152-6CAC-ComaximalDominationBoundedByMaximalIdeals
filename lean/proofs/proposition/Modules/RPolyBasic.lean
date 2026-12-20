import RPoly
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace CX
open Polynomial
variable {A k X : Type} [CommRing A] [Field k] {e : X → A →+* k}

theorem associated_C_iff {a b : A} : Associated (C a) (C b) ↔ Associated a b := by
  constructor
  · intro h
    simpa using h.map (evalRingHom (0 : A))
  · exact fun h => h.map C

theorem irred_const {H : Polynomial A} (hH : Irreducible H) (hd : H.natDegree = 0) :
    ∃ a : A, Irreducible a ∧ H = C a := by
  have he := eq_C_of_natDegree_eq_zero hd
  refine ⟨H.coeff 0,⟨?_,?_⟩,he⟩
  · exact fun h => hH.not_isUnit (he.symm ▸ isUnit_C.mpr h)
  · intro a b h
    have h' : H = C a * C b := he.trans (by rw [h,map_mul])
    exact (hH.isUnit_or_isUnit h').imp isUnit_C.mp isUnit_C.mp

variable [IsDomain A]

theorem irred_primitive {H : Polynomial A} (hH : Irreducible H) (hd : 0 < H.natDegree) :
    H.IsPrimitive := by
  rintro r ⟨q,hq⟩
  rcases hH.isUnit_or_isUnit hq with hu | hu
  · exact isUnit_C.mp hu
  · have hq' := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hq,natDegree_mul (left_ne_zero_of_mul (hq ▸ hH.ne_zero)) hu.ne_zero,
      natDegree_C,hq'] at hd
    exact False.elim (Nat.lt_irrefl 0 hd)

variable [UniqueFactorizationMonoid A]

omit [IsDomain A] in
theorem finite_inter_by_factors {S : Set X} {a : A} (ha : a ≠ 0)
    (hp : ∀ p : A, Irreducible p → p ∣ a → (Z e p ∩ S).Finite) :
    (Z e a ∩ S).Finite := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (ha rfl)
  | unit a hu =>
    exact Set.finite_empty.subset fun x hx => False.elim ((hu.map (e x)).ne_zero hx.1)
  | mul a p ha' hi ih =>
    apply ((hp p hi (dvd_mul_right _ _)).union
      (ih ha' fun q hq hqa => hp q hq (hqa.trans (dvd_mul_left _ _)))).subset
    intro x hx
    have h : e x (p * a) = 0 := hx.1
    rw [map_mul,mul_eq_zero] at h
    exact h.imp (fun h => ⟨h,hx.2⟩) (fun h => ⟨h,hx.2⟩)

theorem finite_zero_map (hg : Good e) {H : Polynomial A}
    (hH : Irreducible H) (hd : 0 < H.natDegree) :
    {x | H.map (e x) = 0}.Finite := by
  have hc (x : X) (hx : H.map (e x) = 0) (i : ℕ) : e x (H.coeff i) = 0 := by
    rw [← coeff_map,hx,coeff_zero]
  have hfin : (Z e H.leadingCoeff ∩ {x | H.map (e x) = 0}).Finite := by
    apply finite_inter_by_factors (leadingCoeff_ne_zero.mpr hH.ne_zero)
    intro p hp _
    have hnp : ¬ ∀ i, p ∣ H.coeff i :=
      fun h => hp.not_isUnit (irred_primitive hH hd p ((C_dvd_iff_dvd_coeff p H).mpr h))
    obtain ⟨i,hi⟩ := not_forall.mp hnp
    have hne : H.coeff i ≠ 0 := fun h => hi (h ▸ dvd_zero p)
    have hfi : (Z e (H.coeff i) ∩ Z e p).Finite := by
      apply finite_inter_by_factors hne
      intro q hq hqd
      exact hg.2 q p hq hp (fun h => hi (h.symm.dvd.trans hqd))
    exact hfi.subset fun x hx => ⟨hc x hx.2 i,hx.1⟩
  exact hfin.subset fun x hx => ⟨hc x hx _,hx⟩

end CX
