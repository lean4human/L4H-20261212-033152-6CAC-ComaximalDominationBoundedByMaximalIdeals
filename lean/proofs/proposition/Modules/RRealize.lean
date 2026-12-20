import RSelect
import RHit
import Mathlib.Algebra.Polynomial.Eval.Subring

namespace CX

variable {k : Type} [Field k] [Countable k]

theorem realize (f : Stage → Points → k) (h : ∀ i, GoalAt i (past f i) (f i))
    (Q : Polynomial (MvPolynomial Stage k)) (hQ : ∀ x, Q.map (ev f x) ≠ 0) :
    ∃ t : MvPolynomial Stage k, ∀ x, ev f x (Q.eval t) ≠ 0 := by
  obtain ⟨i,hi⟩ := stage_sections (Set.range Q.coeff) (Set.countable_range _)
  obtain ⟨j,hj,hs⟩ := schedule_after i (some Q)
  have hr : Q ∈ (Polynomial.mapRingHom (inc j k)).range := by
    rw [Polynomial.mem_map_range]
    exact fun n => hi j hj _ ⟨n,rfl⟩
  obtain ⟨P,hp⟩ := hr
  change P.map (inc j k) = Q at hp
  have he (x : Points) : Q.map (ev f x) = P.map (ev (past f j) x) := by
    rw [← hp, Polynomial.map_map]
    exact congrArg (fun a => P.map a) (RingHom.ext (ev_inc f j x))
  have hready : Ready j (past f j) P := by
    refine ⟨by rw [hp,hs],fun x => ?_⟩
    rw [← he]
    exact hQ x
  refine ⟨MvPolynomial.X j,fun x => ?_⟩
  have hn := (h j).2.2.2 P hready x
  change P.eval₂ (ev (past f j) x) (f j x) ≠ 0 at hn
  rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, he]
  rw [Polynomial.eval₂_eq_eval_map] at hn
  simpa only [ev, MvPolynomial.eval_X] using hn

end CX
