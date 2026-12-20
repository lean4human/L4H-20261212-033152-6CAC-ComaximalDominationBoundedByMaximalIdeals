import RMvStep

namespace CX
open MvPolynomial

variable {I k : Type} [Field k]

theorem irreducible_of_rename {J : Type} {f : J → I} {g : I → J}
    (h : Function.LeftInverse g f) {p : MvPolynomial J k}
    (hp : Irreducible (rename f p)) : Irreducible p := by
  have hu : ∀ a : MvPolynomial J k, IsUnit (rename f a) → IsUnit a := by
    intro a ha
    have h' := ha.map (rename g)
    rwa [rename_rename,show g ∘ f = id from funext h,rename_id_apply] at h'
  refine ⟨fun h => hp.not_isUnit (h.map _),?_⟩
  intro a b he
  exact (hp.isUnit_or_isUnit (by rw [he,map_mul] : rename f p = rename f a * rename f b)).imp
    (hu a) (hu b)

theorem empty_mv [IsEmpty I] (f : I → Points → k) : Good (ev f) ∧ Thin (ev f) := by
  have h : ∀ p : MvPolynomial I k, p ≠ 0 → IsUnit p := by
    intro p hp
    let φ := isEmptyRingEquiv k I
    have hu : IsUnit (φ p) := isUnit_iff_ne_zero.mpr fun he => hp
      (φ.injective (he.trans (map_zero φ).symm))
    simpa using hu.map φ.symm
  refine ⟨⟨fun p hp => (hp.not_isUnit (h p hp.ne_zero)).elim,
    fun p _ hp => (hp.not_isUnit (h p hp.ne_zero)).elim⟩,?_⟩
  intro p hp i
  exact Set.finite_empty.subset fun x hx => False.elim (((h p hp).map (ev f x)).ne_zero hx.1)

variable [LinearOrder I]

theorem bound_mv [Nonempty I] (p : MvPolynomial I k) :
    ∃ i : I, ∀ j : I, i ≤ j →
      ∃ q : MvPolynomial (Set.Iic j) k, rename (fun l : Set.Iic j => l.val) q = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Classical.arbitrary I,fun _ _ => ⟨C a,rename_C _ _⟩⟩
  | add p q hp hq =>
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    refine ⟨max i j,?_⟩
    intro l hl
    obtain ⟨a,ha⟩ := hi l (le_trans (le_max_left _ _) hl)
    obtain ⟨b,hb⟩ := hj l (le_trans (le_max_right _ _) hl)
    exact ⟨a+b,by rw [map_add,ha,hb]⟩
  | mul_X p x hp =>
    obtain ⟨i,hi⟩ := hp
    refine ⟨max i x,?_⟩
    intro l hl
    obtain ⟨a,ha⟩ := hi l (le_trans (le_max_left _ _) hl)
    exact ⟨a * X ⟨x,le_trans (le_max_right _ _) hl⟩, by rw [map_mul,ha,rename_X]⟩

theorem irred_Iic {i : I} {p : MvPolynomial (Set.Iic i) k}
    (h : Irreducible (rename (fun j : Set.Iic i => j.val) p)) : Irreducible p :=
  irreducible_of_rename (g := fun j : I => (⟨min j i,min_le_right j i⟩ : Set.Iic i))
    (fun j => Subtype.ext (min_eq_left j.property)) h

theorem Z_Iic (f : I → Points → k) (i : I) (p : MvPolynomial (Set.Iic i) k) :
    Z (ev f) (rename (fun j : Set.Iic i => j.val) p) =
      Z (ev (fun j : Set.Iic i => f j.val)) p := by
  ext x
  simp only [Z,Set.mem_ofPred_eq,ev,eval_rename,Function.comp_def]

theorem limit_mv (f : I → Points → k)
    (h : ∀ i : I, Good (ev (fun j : Set.Iic i => f j.val)) ∧
      Thin (ev (fun j : Set.Iic i => f j.val))) : Good (ev f) ∧ Thin (ev f) := by
  cases isEmpty_or_nonempty I with
  | inl he => exact empty_mv f
  | inr hn =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨i,hi⟩ := bound_mv p
      obtain ⟨q,rfl⟩ := hi i le_rfl
      rw [Z_Iic]
      exact (h i).1.1 q (irred_Iic hp)
    · intro p q hp hq hne
      obtain ⟨i,hi⟩ := bound_mv p
      obtain ⟨j,hj⟩ := bound_mv q
      obtain ⟨a,rfl⟩ := hi (max i j) (le_max_left _ _)
      obtain ⟨b,rfl⟩ := hj (max i j) (le_max_right _ _)
      rw [Z_Iic,Z_Iic]
      exact (h _).1.2 a b (irred_Iic hp) (irred_Iic hq)
        (fun he => hne (he.map (rename _)))
    · intro p hp m
      obtain ⟨i,hi⟩ := bound_mv p
      obtain ⟨q,rfl⟩ := hi i le_rfl
      rw [Z_Iic]
      exact (h i).2 q (fun hq => hp (by rw [hq,map_zero])) m

theorem limit_Iio_mv (i : I) (f : Set.Iio i → Points → k)
    (h : ∀ j : Set.Iio i,
      Good (ev (fun l : Set.Iic j.val => f ⟨l.val,lt_of_le_of_lt l.property j.property⟩)) ∧
      Thin (ev (fun l : Set.Iic j.val => f ⟨l.val,lt_of_le_of_lt l.property j.property⟩))) :
    Good (ev f) ∧ Thin (ev f) := by
  apply limit_mv f
  intro j
  let φ : Set.Iic j ≃ Set.Iic j.val := {
    toFun := fun l => ⟨l.val.val,l.property⟩
    invFun := fun l => ⟨⟨l.val,lt_of_le_of_lt l.property j.property⟩,l.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact relabel_mv φ _ _ (fun _ => rfl) (h j)

end CX
