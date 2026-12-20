import RSchedule
import RMv

namespace CX
open MvPolynomial

variable {k : Type} [Field k]

theorem stage_sections (s : Set (MvPolynomial Stage k)) (hs : s.Countable) :
    ∃ i : Stage, ∀ j : Stage, i < j → ∀ a ∈ s, ∃ p : MvPolynomial (Set.Iio j) k,
      rename (fun x : Set.Iio j => x.val) p = a := by
  choose A B h using (fun a : MvPolynomial Stage k => exists_finset_rename a)
  have hc : (⋃ a ∈ s, (A a : Set Stage)).Countable :=
    hs.biUnion (fun a _ => (A a).finite_toSet.countable)
  obtain ⟨i,hi⟩ := stage_bound _ hc
  refine ⟨i,fun j hj a ha => ?_⟩
  let φ : A a → Set.Iio j := fun x =>
    ⟨x.val, (hi x.val (Set.mem_iUnion₂.mpr ⟨a,ha,x.property⟩)).trans hj⟩
  exact ⟨rename φ (B a), (rename_rename _ _ _).trans (h a).symm⟩

private theorem hit_eval {i : Stage} (f : Stage → Points → k) (x : Points)
    (g : Stage → k) (h : ∀ j, j < i → g j = f j x) (a : MvPolynomial (Set.Iio i) k) :
    eval g (rename (fun j : Set.Iio i => j.val) a) =
      ev (fun j : Set.Iio i => f j.val) x a := by
  rw [eval_rename,ev]
  exact congrArg (fun e => eval e a) (funext fun j => h j.val j.property)

theorem hit_final [Countable k] (f : Stage → Points → k)
    (hs : ∀ i : Stage, schedule k i = none → ∀ a : MvPolynomial (Set.Iio i) k,
      (∃ x, ev (fun j : Set.Iio i => f j.1) x a = 0) →
      ∃ x, ev (fun j : Set.Iio i => f j.1) x a = 0 ∧ f i x = 0)
    (ht : Thin (ev f)) :
    ∀ S : Set (MvPolynomial Stage k), S.Countable → ∃ t : MvPolynomial Stage k,
      (∃ x, ev f x t = 0) ∧ (∃ x, ev f x t ≠ 0) ∧
      ∀ a ∈ S, (∃ x, ev f x a = 0) → (∃ x, ev f x a = 0 ∧ ev f x t = 0) ∧
        ∀ b ∈ S, (∀ x, ev f x b ≠ 0) → t*b ≠ a := by
  classical
  intro S hS
  obtain ⟨i,hi⟩ := stage_sections _ hS
  obtain ⟨j,hij,hj⟩ := schedule_after (k := k) i none
  refine ⟨X j,?_,?_,?_⟩
  · obtain ⟨x,_,hx⟩ := hs j hj 0 ⟨(0,0),map_zero _⟩
    exact ⟨x,by rw [ev,eval_X,hx]⟩
  · obtain ⟨x,hx,he⟩ := (line_infinite 0).exists_notMem_finite (ht (X j) (X_ne_zero _) 0)
    exact ⟨x,fun hz => he ⟨hz,hx⟩⟩
  · rintro a ha ⟨x,hx⟩
    obtain ⟨p,rfl⟩ := hi j hij a ha
    have hx' : ev (fun z : Set.Iio j => f z.val) x p = 0 := by
      simpa only [ev,eval_rename,Function.comp_def] using hx
    obtain ⟨y,hy,hfy⟩ := hs j hj p ⟨x,hx'⟩
    refine ⟨⟨y,?_,by rw [ev,eval_X,hfy]⟩,?_⟩
    · simpa only [ev,eval_rename,Function.comp_def] using hy
    intro b hb hb0 he
    obtain ⟨q,rfl⟩ := hi j hij b hb
    let g : Stage → k := fun z => if z = j then 1 else f z x
    have hg : ∀ z, z < j → g z = f z x := fun z hz => ite_eq_right (ne_of_lt hz)
    have h' := congrArg (eval g) he
    rw [map_mul,eval_X,show g j = 1 by simp [g],one_mul,
      hit_eval f x g hg q,hit_eval f x g hg p,hx'] at h'
    exact hb0 x (by simpa only [ev,eval_rename,Function.comp_def] using h')

end CX
