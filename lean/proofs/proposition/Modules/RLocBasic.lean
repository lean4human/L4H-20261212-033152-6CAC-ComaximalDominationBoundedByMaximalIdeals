import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Set.Countable

namespace CX

variable {A k X : Type} [CommRing A] [Field k] (e : X → A →+* k)

def denoms : Submonoid A where
  carrier := {a | ∀ x, e x a ≠ 0}
  one_mem' := fun x => by simp
  mul_mem' := fun {a b} ha hb x => by rw [map_mul]; exact mul_ne_zero (ha x) (hb x)

abbrev Loc := Localization (denoms e)
abbrev Mx (B : Type) [CommRing B] := {M : Ideal B // M.IsMaximal}

noncomputable def extendAt (x : X) : Loc e →+* k :=
  IsLocalization.lift (g := e x) (fun b : denoms e => isUnit_iff_ne_zero.mpr (b.property x))

theorem extendAt_map (x : X) (a : A) :
    extendAt e x (algebraMap A (Loc e) a) = e x a :=
  IsLocalization.lift_eq _ _

variable (he : ∀ x, Function.Surjective (e x))

noncomputable def maxAt (he : ∀ x, Function.Surjective (e x)) (x : X) : Mx (Loc e) :=
  ⟨RingHom.ker (extendAt e x), RingHom.ker_isMaximal_of_surjective _ (by
    intro z
    obtain ⟨a,rfl⟩ := he x z
    exact ⟨algebraMap A (Loc e) a, extendAt_map e x a⟩)⟩

theorem maxAt_comap (he : ∀ x, Function.Surjective (e x)) (x : X) :
    (maxAt e he x).1.comap (algebraMap A (Loc e)) = RingHom.ker (e x) := by
  ext a
  change algebraMap A (Loc e) a ∈ RingHom.ker (extendAt e x) ↔ _
  rw [RingHom.mem_ker, extendAt_map, RingHom.mem_ker]

theorem maxAt_surjective (he : ∀ x, Function.Surjective (e x))
    (hfin : ∀ I : Ideal A, (∀ a ∈ I, ∃ x, e x a = 0) → ∃ x, ∀ a ∈ I, e x a = 0) :
    Function.Surjective (maxAt e he) := by
  intro M
  let f := algebraMap A (Loc e)
  have hz : ∀ a ∈ M.val.comap f, ∃ x, e x a = 0 := by
    intro a ha
    by_contra hp
    have hb : a ∈ denoms e := fun x h => hp ⟨x,h⟩
    exact M.property.ne_top (M.val.eq_top_of_isUnit_mem (show f a ∈ M.val from ha)
      (IsLocalization.map_units (Loc e) (⟨a,hb⟩ : denoms e)))
  obtain ⟨x,hx⟩ := hfin _ hz
  refine ⟨x, Subtype.ext (M.property.eq_of_le (maxAt e he x).property.ne_top ?_).symm⟩
  intro z hz
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (denoms e) z
  change z * f b = f a at hab
  have ha : f a ∈ M.val := hab ▸ M.val.mul_mem_right (f b) hz
  change z ∈ RingHom.ker (extendAt e x)
  rw [RingHom.mem_ker]
  have heq := congrArg (extendAt e x) hab
  unfold f at heq
  rw [map_mul, extendAt_map, extendAt_map, hx a ha] at heq
  exact (mul_eq_zero.mp heq).resolve_right (b.property x)

end CX
