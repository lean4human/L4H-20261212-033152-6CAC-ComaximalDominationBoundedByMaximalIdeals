import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Basic

namespace CX
open Cardinal Ordinal Set

abbrev Stage : Type := (Cardinal.ord (aleph 1)).ToType

theorem mk_stage : Cardinal.mk Stage = ℵ_ 1 := by
  rw [Stage,mk_toType,card_ord]

instance stage_uncountable : Uncountable Stage := by
  rw [← Cardinal.aleph0_lt_mk_iff,mk_stage]
  exact Cardinal.aleph0_lt_aleph_one

instance stage_countable (i : Stage) : Countable (Set.Iio i) := by
  have h := typein_lt_type (α := Stage) (LT.lt : Stage → Stage → Prop) i
  change typein (LT.lt : Stage → Stage → Prop) i < typeLT Stage at h
  rw [show typeLT Stage = (aleph 1).ord from type_toType _] at h
  have hc := Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp h)
  rw [Ordinal.card_typein] at hc
  exact Cardinal.mk_le_aleph0_iff.mp hc

theorem stage_bound (S : Set Stage) (hs : S.Countable) :
    ∃ i, ∀ j ∈ S, j < i := by
  have hc : (⋃ i ∈ S, Set.Iio i).Countable :=
    hs.biUnion (fun i _ => countable_coe_iff.mp inferInstance)
  have hne : (S ∪ ⋃ i ∈ S, Set.Iio i) ≠ Set.univ := by
    intro he
    have h := hs.union hc
    rw [he] at h
    exact not_countable_univ h
  have e : ∃ i, i ∉ S ∪ ⋃ i ∈ S, Set.Iio i := by
    by_contra! hh
    exact hne (Set.eq_univ_of_forall hh)
  obtain ⟨i,hi⟩ := e
  refine ⟨i,fun j hj => ?_⟩
  rcases lt_trichotomy j i with lt | eq | gt
  · exact lt
  · exact False.elim (hi (Or.inl (eq ▸ hj)))
  · exact False.elim (hi (Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,gt⟩)))

theorem stage_vars {k : Type} [Field k] (s : Set (MvPolynomial Stage k)) (hs : s.Countable) :
    ∃ i : Stage, ∀ p ∈ s, ∀ j ∈ p.vars, j < i := by
  have hc : (⋃ p ∈ s, (p.vars : Set Stage)).Countable :=
    hs.biUnion (fun p _ => p.vars.finite_toSet.countable)
  obtain ⟨i,hi⟩ := stage_bound _ hc
  exact ⟨i, fun p hp j hj => hi j (mem_iUnion₂.mpr ⟨p,hp,hj⟩)⟩

theorem mk_mpoly_le (k : Type) [Field k] [Countable k] :
    Cardinal.mk (MvPolynomial Stage k) ≤ Cardinal.mk Stage := by
  have h : ℵ₀ ≤ Cardinal.mk Stage := mk_stage.symm ▸ aleph0_lt_aleph_one.le
  have hh : Function.Injective
      (fun p : MvPolynomial Stage k => AddMonoidAlgebra.coeff p) := by
    rintro ⟨_⟩ ⟨_⟩ he
    exact congrArg AddMonoidAlgebra.ofCoeff he
  let _ : Infinite (Stage →₀ ℕ) := Cardinal.aleph0_le_mk_iff.mp (by
    rw [mk_finsupp_of_infinite, mk_nat]
    exact le_max_right _ _)
  refine (mk_le_of_injective hh).trans ?_
  rw [mk_finsupp_of_infinite, mk_finsupp_of_infinite, mk_nat]
  exact max_le (max_le le_rfl h) ((mk_le_aleph0_iff.mpr inferInstance).trans h)

variable (k : Type) [Field k] [Countable k]

theorem mk_tasks_le :
    Cardinal.mk (Option (Polynomial (MvPolynomial Stage k))) ≤ Cardinal.mk Stage := by
  have h : ℵ₀ ≤ Cardinal.mk Stage := by rw [mk_stage]; exact aleph0_lt_aleph_one.le
  have hh : Function.Injective
      (fun p : Polynomial (MvPolynomial Stage k) => p.toFinsupp.coeff) := by
    intro p q he
    apply Polynomial.toFinsupp_injective
    exact congrArg AddMonoidAlgebra.ofCoeff he
  rw [mk_option]
  refine le_trans (add_le_add_left ((mk_le_of_injective hh).trans ?_) 1)
    (Cardinal.add_one_eq h).le
  rw [mk_finsupp_of_infinite,mk_nat]
  exact max_le h (mk_mpoly_le k)

private theorem exists_schedule_embedding :
    Nonempty ((Option (Polynomial (MvPolynomial Stage k)) × Stage) ↪ Stage) := by
  have h : ℵ₀ ≤ Cardinal.mk Stage := by rw [mk_stage]; exact aleph0_lt_aleph_one.le
  rw [← Cardinal.le_def, mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul_left (mk_tasks_le k) _).trans (Cardinal.mul_eq_self h).le

private noncomputable def scheduleEmbedding :
    (Option (Polynomial (MvPolynomial Stage k)) × Stage) ↪ Stage :=
  Classical.choice (exists_schedule_embedding k)

noncomputable def schedule : Stage → Option (Polynomial (MvPolynomial Stage k)) :=
  Function.extend (scheduleEmbedding k) Prod.fst (fun _ => none)

theorem schedule_after {k : Type} [Field k] [Countable k] (i : Stage)
    (q : Option (Polynomial (MvPolynomial Stage k))) :
    ∃ j, i < j ∧ schedule k j = q := by
  let e : Stage → Stage := fun j => scheduleEmbedding k (q,j)
  have hi : Function.Injective e :=
    fun _ _ h => congrArg Prod.snd ((scheduleEmbedding k).injective h)
  have h : ∃ j, i < e j := by
    by_contra! ht
    have hc : (insert i (Set.Iio i)).Countable :=
      (countable_coe_iff.mp (stage_countable i)).insert i
    have hm : Set.range e ⊆ insert i (Set.Iio i) := by
      rintro _ ⟨j,rfl⟩
      rcases lt_or_eq_of_le (ht j) with hlt | he
      · exact Or.inr hlt
      · exact Or.inl he
    exact (not_countable_univ (α := Stage)) (by
      have hp := (hc.mono hm).preimage hi
      simpa using hp)
  obtain ⟨j,hj⟩ := h
  exact ⟨e j,hj,(scheduleEmbedding k).injective.extend_apply Prod.fst (fun _ => none) (q,j)⟩

end CX
