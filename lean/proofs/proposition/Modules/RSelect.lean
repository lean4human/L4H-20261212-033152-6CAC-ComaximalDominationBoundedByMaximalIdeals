import RSchedule
import RStep
import Mathlib.Data.Finsupp.Encodable
import RMv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace CX
noncomputable section

variable {k : Type} [Field k]

abbrev Old (i : Stage) (k : Type) [Field k] := MvPolynomial (Set.Iio i) k

def inc (i : Stage) (k : Type) [Field k] : Old i k →+* MvPolynomial Stage k :=
  (MvPolynomial.rename fun j : Set.Iio i => j.1).toRingHom

def past (f : Stage → Points → k) (i : Stage) : Set.Iio i → Points → k :=
  fun j => f j.1

theorem ev_inc (f : Stage → Points → k) (i : Stage) (x : Points) (p : Old i k) :
    ev f x (inc i k p) = ev (past f i) x p := by
  change MvPolynomial.eval _ (MvPolynomial.rename _ p) = _
  rw [MvPolynomial.eval_rename]
  rfl

variable [Countable k]

def Ready (i : Stage) (g : Set.Iio i → Points → k) (P : Polynomial (Old i k)) : Prop :=
  schedule k i = some (P.map (inc i k)) ∧ ∀ x, P.map (ev g x) ≠ 0

def GoalAt (i : Stage) (g : Set.Iio i → Points → k) (t : Points → k) : Prop :=
  Good (assign (ev g) t) ∧ Thin (assign (ev g) t) ∧
  (schedule k i = none → ∀ a : Old i k, (∃ x, ev g x a = 0) →
    ∃ x, ev g x a = 0 ∧ t x = 0) ∧
  (∀ P, Ready i g P → ∀ x, assign (ev g) t x P ≠ 0)

theorem ready_unique {i : Stage} {g : Set.Iio i → Points → k}
    {P Q : Polynomial (Old i k)} (hp : Ready i g P) (hq : Ready i g Q) : P = Q := by
  have hi : Function.Injective (inc i k) :=
    MvPolynomial.rename_injective _ Subtype.val_injective
  exact Polynomial.map_injective _ hi (Option.some.inj (hp.1.symm.trans hq.1))

variable [IsAlgClosed k] [Infinite k]

theorem possible (i : Stage) (g : Set.Iio i → Points → k)
    (hg : Good (ev g)) (ht : Thin (ev g)) : ∃ t, GoalAt i g t := by
  have : Countable (Old i k) := by
    apply Function.Injective.countable (f := fun p : Old i k => AddMonoidAlgebra.coeff p)
    rintro ⟨_⟩ ⟨_⟩ he
    exact congrArg AddMonoidAlgebra.ofCoeff he
  by_cases h : ∃ P, Ready i g P
  · obtain ⟨P,hP⟩ := h
    obtain ⟨t,h1,h2,h3,_⟩ := extend hg ht P hP.2
    refine ⟨t,h1,h2,fun e => ?_,fun Q hQ => ?_⟩
    · cases e.symm.trans hP.1
    · rw [ready_unique hQ hP]
      exact h3
  · obtain ⟨t,h1,h2,_,h4⟩ := extend hg ht 1 (by simp)
    exact ⟨t,h1,h2,fun _ => h4 rfl,fun Q hQ => (h ⟨Q,hQ⟩).elim⟩

def selectAt (i : Stage) (g : Set.Iio i → Points → k) : Points → k := by
  classical
  exact if h : Good (ev g) ∧ Thin (ev g) then (possible i g h.1 h.2).choose else 0

theorem selected (i : Stage) (g : Set.Iio i → Points → k)
    (h : Good (ev g) ∧ Thin (ev g)) : GoalAt i g (selectAt i g) := by
  rw [selectAt, dite_eq_left h]
  exact (possible i g h.1 h.2).choose_spec

end
end CX
