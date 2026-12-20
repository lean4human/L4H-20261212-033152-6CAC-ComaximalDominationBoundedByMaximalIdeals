import RRealize
import RMvLimit

namespace CX
noncomputable section

variable (k : Type) [Field k] [Countable k] [IsAlgClosed k] [Infinite k]

def construct : Stage → Points → k :=
  WellFounded.fix wellFounded_lt (C := fun _ : Stage => Points → k)
    (fun i prev => selectAt i (fun j => prev j.1 j.2))

theorem construct_eq (i : Stage) :
    construct k i = selectAt i (past (construct k) i) := by
  unfold construct
  rw [WellFounded.fix_eq]
  rfl

theorem construct_goals (i : Stage) :
    GoalAt i (past (construct k) i) (construct k i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have old := limit_Iio_mv i (past (construct k) i) (by
      intro j
      have h := ih j.1 j.2
      exact step_mv j.1 (fun l => construct k l.1) h.1 h.2.1)
    rw [construct_eq k i]
    exact selected i _ old

theorem construct_good : Good (ev (construct k)) ∧ Thin (ev (construct k)) := by
  apply limit_mv
  intro i
  have h := construct_goals k i
  exact step_mv i (fun l => construct k l.1) h.1 h.2.1

end
end CX
