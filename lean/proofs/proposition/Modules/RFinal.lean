import RBuild
import RForce
import Mathlib.Data.Rat.Encodable
import RLocLift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality

namespace CX

open MvPolynomial

theorem kernels {k : Type} [Field k] (f : Stage → Points → k)
    (ht : Thin (ev f)) : Set.Infinite (Set.range fun x => RingHom.ker (ev f x)) := by
  let S := Set.range fun x => RingHom.ker (ev f x)
  let i : Stage := Classical.arbitrary Stage
  intro h
  have hf : ∀ I ∈ S, {x ∈ line 0 | RingHom.ker (ev f x) = I}.Finite := by
    rintro _ ⟨y,rfl⟩
    let p : MvPolynomial Stage k := X i - C (f i y)
    have hp : p ≠ 0 := by
      intro he
      have hh := congrArg (MvPolynomial.eval (fun _ : Stage => f i y + 1)) he
      simp [p] at hh
    apply (ht p hp 0).subset
    rintro x ⟨hx,hk⟩
    refine ⟨?_,hx⟩
    change p ∈ RingHom.ker (ev f x)
    rw [hk, RingHom.mem_ker]
    simp [ev,p]
  apply line_infinite 0
  apply (Set.Finite.biUnion (s := S) h hf).subset
  exact fun x hx => Set.mem_iUnion₂.mpr ⟨_,⟨x,rfl⟩,hx,rfl⟩

theorem refute (k : Type) [Field k] [Countable k] [IsAlgClosed k] [Infinite k] :
    ¬ graphBound.{0} := by
  let f := construct k
  obtain ⟨hg,ht⟩ := construct_good k
  refine not_graphBound (ev f) ?_ (kernels f ht)
    (forced_zero _ hg (realize f (construct_goals k)))
    (hit_final f (fun i => (construct_goals k i).2.2.1) ht)
  intro x a
  exact ⟨C a,by simp [ev]⟩

universe u

theorem negative : ¬ graphBound.{u} := by
  have : Countable (AlgebraicClosure ℚ) :=
    Cardinal.mk_le_aleph0_iff.mp
      ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  exact fun h => refute (AlgebraicClosure ℚ) (graphBound_down h)

end CX
