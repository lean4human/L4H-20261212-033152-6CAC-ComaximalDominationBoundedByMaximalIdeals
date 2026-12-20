import RPolyBasic

namespace CX
open Polynomial
open scoped nonZeroDivisors
variable {A k X : Type} [CommRing A] [Field k] [IsDomain A]

private theorem den_clear {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    (P : Polynomial K) :
    ∃ b : A, b ≠ 0 ∧ ∃ P' : Polynomial A,
      P'.map (algebraMap A K) = C (algebraMap A K b) * P := by
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec A⁰ P
  refine ⟨b,nonZeroDivisors.ne_zero hb,IsLocalization.integerNormalization A⁰ P,?_⟩
  rw [he,Algebra.smul_def]
  rfl

private theorem clear_bezout {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    {H Q : Polynomial A}
    (h : IsCoprime (H.map (algebraMap A K)) (Q.map (algebraMap A K))) :
    ∃ a : A, a ≠ 0 ∧ ∃ U V : Polynomial A, U * H + V * Q = C a := by
  obtain ⟨P,R,he⟩ := h
  obtain ⟨b,hb,P',hp⟩ := den_clear (A := A) P
  obtain ⟨c,hc,R',hr⟩ := den_clear (A := A) R
  refine ⟨b*c,mul_ne_zero hb hc,C c * P',C b * R',?_⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hp,hr,map_mul]
  rw [← mul_assoc (C (algebraMap A K c)),mul_comm (C (algebraMap A K c)) (C (algebraMap A K b)),
      ← mul_assoc (C (algebraMap A K b)) (C (algebraMap A K c))]
  simp only [mul_assoc]
  rw [← mul_add,← mul_add,he,mul_one]

variable [UniqueFactorizationMonoid A]

theorem bezout_nonzero {H Q : Polynomial A} (hH : Irreducible H) (hd : 0 < H.natDegree)
    (hn : ¬ H ∣ Q) :
    ∃ a : A, a ≠ 0 ∧ ∃ U V : Polynomial A, U * H + V * Q = C a := by
  let := UniqueFactorizationMonoid.toGCDMonoid A
  have hp := irred_primitive hH hd
  apply clear_bezout (K := FractionRing A)
  have hh : Irreducible (H.map (algebraMap A (FractionRing A))) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hH
  exact hh.coprime_iff_not_dvd.mpr fun h => hn (hp.dvd_of_fraction_map_dvd_fraction_map h)

theorem common_root (e : X → A →+* k) {H Q : Polynomial A}
    (hH : Irreducible H) (hd : 0 < H.natDegree) (hn : ¬ H ∣ Q) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : X, ∀ y : k, H.eval₂ (e x) y = 0 → Q.eval₂ (e x) y = 0 → e x a = 0 := by
  obtain ⟨a,ha,U,V,h⟩ := bezout_nonzero hH hd hn
  refine ⟨a,ha,?_⟩
  intro x y hh hq
  have hp := congrArg (Polynomial.eval₂ (e x) y) h.symm
  simpa only [eval₂_add,eval₂_mul,eval₂_C,hh,hq,mul_zero,add_zero] using hp

end CX
