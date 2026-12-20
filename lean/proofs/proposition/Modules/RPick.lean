import RCurves
import RPolyElim
import RDiag
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Cardinal

namespace CX
open Polynomial
noncomputable section

variable {A k : Type} [CommRing A] [Field k]

def fiber (e : Points → A →+* k) (H : Polynomial A) (x : Points) : Set k :=
  {y | H.eval₂ (e x) y = 0}

def assign (e : Points → A →+* k) (t : Points → k) (x : Points) :
    Polynomial A →+* k := eval₂RingHom (e x) (t x)

theorem fiber_finite (e : Points → A →+* k) (H : Polynomial A) (x : Points)
    (h : H.map (e x) ≠ 0) : (fiber e H x).Finite := by
  simpa only [fiber, eval₂_eq_eval_map, IsRoot.def] using finite_setOfPred_isRoot h

variable [IsDomain A] [UniqueFactorizationMonoid A]

theorem root_fresh [IsAlgClosed k] {e : Points → A →+* k}
    (hg : Good e) (ht : Thin e) {H Q : Polynomial A}
    (hH : Irreducible H) (hd : 0 < H.natDegree) (hn : ¬ H ∣ Q)
    (s : Set (Set Points)) (hs : s.Finite) (hc : s ⊆ curves e) :
    {x | x ∉ ⋃₀ s ∧ ∃ y ∈ fiber e H x, y ∉ fiber e Q x}.Infinite := by
  obtain ⟨a,ha,h⟩ := common_root e hH hd hn
  apply (fresh hg ht s hs hc (a * H.leadingCoeff)
    (mul_ne_zero ha (leadingCoeff_ne_zero.mpr hH.ne_zero))).mono
  intro x hx
  have hx' : e x a ≠ 0 ∧ e x H.leadingCoeff ≠ 0 := by
    simpa only [map_mul, ne_eq, mul_eq_zero, not_or] using hx.2
  have hp : (H.map (e x)).degree ≠ 0 := by
    intro hdeg
    have hz := coeff_eq_zero_of_degree_lt (show (H.map (e x)).degree < H.natDegree by
      rw [hdeg]; exact_mod_cast hd)
    rw [coeff_map] at hz
    exact hx'.2 hz
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ hp
  have he : H.eval₂ (e x) y = 0 := by rw [eval₂_eq_eval_map]; exact hy
  exact ⟨hx.1,y,he,fun hq => hx'.1 (h x y he hq)⟩

def active (Q H : Polynomial A) : Prop :=
  Irreducible H ∧ 0 < H.natDegree ∧ ¬ H ∣ Q

theorem pick [Countable A] [IsAlgClosed k] [Infinite k]
    {e : Points → A →+* k} (hg : Good e) (ht : Thin e)
    (Q : Polynomial A) (hQ : ∀ x, Q.map (e x) ≠ 0) :
    ∃ t : Points → k, (∀ x, assign e t x Q ≠ 0) ∧
      (Q = 1 → ∀ c ∈ curves e, ∃ x ∈ c, t x = 0) ∧
      (∀ H, active Q H → (Z (assign e t) H).Infinite) ∧
      ∀ c ∈ curves e, ∀ H, active Q H → (Z (assign e t) H ∩ c).Finite := by
  let B := fiber e '' {H | active Q H}
  have : Countable (Polynomial A) :=
    Cardinal.mk_le_aleph0_iff.mp (Polynomial.cardinalMk_le_max.trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  have hb : B.Countable := (Set.to_countable _).image _
  obtain ⟨t,h1,h2,h3,h4⟩ := diagonal (curves e) B (fiber e Q) (Q = 1) 0
    (curves_countable e) hb (curves_inf e) (curves_inter hg ht)
    (fun x => fiber_finite e Q x (hQ x)) (by
      rintro _ ⟨H,hH,rfl⟩
      apply (finite_zero_map hg hH.1 hH.2.1).subset
      intro x hx
      exact Classical.byContradiction fun h => hx (fiber_finite e H x h))
    (by
      rintro _ ⟨H,hH,rfl⟩
      exact root_fresh hg ht hH.1 hH.2.1 hH.2.2)
    (by rintro rfl x; simp [fiber])
  refine ⟨t,h1,h2,fun H hH => h3 _ ⟨H,hH,rfl⟩,?_⟩
  intro c hc H hH
  rw [Set.inter_comm]
  exact h4 c hc _ ⟨H,hH,rfl⟩

end
end CX
