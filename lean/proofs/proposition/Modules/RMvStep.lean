import RMv

namespace CX

open MvPolynomial
variable {I k : Type} [LinearOrder I] [Field k]

def iicOption (i : I) : Set.Iic i ≃ Option (Set.Iio i) where
  toFun j := if h : j.val < i then some ⟨j.val,h⟩ else none
  invFun
    | none => ⟨i,le_rfl⟩
    | some j => ⟨j.val,j.property.le⟩
  left_inv j := by
    by_cases h : j.val < i
    · simp [h]
    · simp only [h,↓reduceDIte]
      exact Subtype.ext (le_antisymm (le_of_not_gt h) j.property)
  right_inv j := by
    cases j with
    | none => simp
    | some j => simp [show j.val < i from j.property]

theorem step_mv (i : I) (f : Set.Iic i → Points → k) :
    let g : Set.Iio i → Points → k := fun j => f ⟨j.val,j.property.le⟩
    let t := f ⟨i,le_rfl⟩
    Good (assign (ev g) t) → Thin (assign (ev g) t) → Good (ev f) ∧ Thin (ev f) := by
  intro g t hg ht
  let F := (renameEquiv k (iicOption i)).trans (optionEquivLeft k (Set.Iio i))
  apply transfer_mv F.toRingEquiv _ _ _ hg ht
  intro x a
  have he : ev f x = (assign (ev g) t x).comp F.toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ev f x (C r) = assign (ev g) t x (F (C r))
      simp [F,ev,assign,renameEquiv_apply]
    · intro j
      change ev f x (X j) = assign (ev g) t x (F (X j))
      by_cases h : j.val < i
      · simp [F,ev,assign,renameEquiv_apply,iicOption,h,g]
      · have hj : j = ⟨i,le_rfl⟩ := Subtype.ext (le_antisymm j.property (le_of_not_gt h))
        subst j
        simp [F,ev,assign,renameEquiv_apply,iicOption,t]
  exact DFunLike.congr_fun he a

end CX
