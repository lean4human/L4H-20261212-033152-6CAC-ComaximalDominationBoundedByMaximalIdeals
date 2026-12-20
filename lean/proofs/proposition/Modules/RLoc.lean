import RLocBasic
import Mathlib.SetTheory.Cardinal.Basic

namespace CX

universe u

def graphBound : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R],
    let MaxIdeals := {M : Ideal R // M.IsMaximal}
    let Vertex := {x : R // ¬ IsUnit x ∧ ∃ M : MaxIdeals, x ∉ M.1}
    Infinite MaxIdeals →
      ∃ D : Set Vertex,
        Cardinal.mk ↥D ≤ Cardinal.mk MaxIdeals ∧
          ∀ x : Vertex, x ∉ D →
            ∃ y ∈ D, x ≠ y ∧ Ideal.span ({x.1, y.1} : Set R) = ⊤

variable {A k X : Type} [CommRing A] [Field k] (e : X → A →+* k)

private theorem maxAt_infinite (he : ∀ x, Function.Surjective (e x))
    (hinf : Set.Infinite (Set.range fun x => RingHom.ker (e x))) :
    Infinite (Mx (Loc e)) := by
  refine ⟨fun h => hinf ?_⟩
  refine (Set.finite_range (fun M : Mx (Loc e) => M.val.comap (algebraMap A (Loc e)))).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨maxAt e he x, maxAt_comap e he x⟩

private theorem fraction_zero (z : Loc e) (hz : ¬ IsUnit z) (a : A) (b : denoms e)
    (hab : z * algebraMap A (Loc e) b = algebraMap A (Loc e) a) :
    ∃ x, e x a = 0 := by
  by_contra h
  have ha : a ∈ denoms e := fun x hx => h ⟨x,hx⟩
  apply hz
  apply isUnit_of_mul_isUnit_left (y := algebraMap A (Loc e) b)
  rw [hab]
  exact IsLocalization.map_units (Loc e) (⟨a,ha⟩ : denoms e)

private theorem fraction_span_ne (z : Loc e) (a t : A) (b : denoms e)
    (hab : z * algebraMap A (Loc e) b = algebraMap A (Loc e) a)
    (x : X) (ha : e x a = 0) (ht : e x t = 0) :
    Ideal.span ({algebraMap A (Loc e) t, z} : Set (Loc e)) ≠ ⊤ := by
  have hz := congrArg (extendAt e x) hab
  rw [map_mul, extendAt_map, extendAt_map, ha] at hz
  have hle : Ideal.span ({algebraMap A (Loc e) t, z} : Set (Loc e)) ≤
      RingHom.ker (extendAt e x) := by
    apply Ideal.span_le.mpr
    intro w hw
    change w ∈ RingHom.ker (extendAt e x)
    rw [RingHom.mem_ker]
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact (extendAt_map e x _).trans ht
    · rw [Set.mem_singleton_iff] at hw
      exact hw.symm ▸ (mul_eq_zero.mp hz).resolve_right (b.property x)
  intro h
  rw [h] at hle
  exact one_ne_zero ((map_one (extendAt e x)).symm.trans
    (RingHom.mem_ker.mp (hle (Submodule.mem_top : (1 : Loc e) ∈ (⊤ : Ideal (Loc e))))))

theorem not_graphBound [IsDomain A] [Countable X]
    (he : ∀ x, Function.Surjective (e x))
    (hinf : Set.Infinite (Set.range fun x => RingHom.ker (e x)))
    (hfin : ∀ I : Ideal A, (∀ a ∈ I, ∃ x, e x a = 0) → ∃ x, ∀ a ∈ I, e x a = 0)
    (hhit : ∀ S : Set A, S.Countable → ∃ t : A,
      (∃ x, e x t = 0) ∧ (∃ x, e x t ≠ 0) ∧
      ∀ a ∈ S, (∃ x, e x a = 0) → (∃ x, e x a = 0 ∧ e x t = 0) ∧
        ∀ b ∈ S, (∀ x, e x b ≠ 0) → t*b ≠ a) : ¬ graphBound.{0} := by
  intro hb
  obtain ⟨_, x, rfl⟩ := hinf.nonempty
  let f := algebraMap A (Loc e)
  have hf : Function.Injective f := by
    apply IsLocalization.injective (Loc e) (M := denoms e)
    intro a ha
    apply mem_nonZeroDivisors_of_ne_zero
    intro h
    exact ha x (h.symm ▸ map_zero (e x))
  let : Nontrivial (Loc e) := hf.nontrivial
  let : Countable (Mx (Loc e)) := Function.Surjective.countable (maxAt_surjective e he hfin)
  obtain ⟨D,hc,hd⟩ := hb (Loc e) (maxAt_infinite e he hinf)
  let : Countable ↥D := Cardinal.mk_le_aleph0_iff.mp (hc.trans Cardinal.mk_le_aleph0)
  choose p hp using fun d : D => IsLocalization.surj (denoms e) d.val.val
  let S := Set.range (fun d : D => (p d).1) ∪ Set.range (fun d : D => ((p d).2 : A))
  obtain ⟨t,⟨u,hu⟩,⟨v,hv⟩,ht⟩ := hhit S ((Set.countable_range _).union (Set.countable_range _))
  have ht0 : ¬ IsUnit (f t) := by
    intro h
    have h' := (h.map (extendAt e u)).ne_zero
    exact h' ((extendAt_map e u t).trans hu)
  have ht1 : ∃ M : Mx (Loc e), f t ∉ M.val := by
    refine ⟨maxAt e he v, fun h => hv ?_⟩
    exact (extendAt_map e v t).symm.trans (RingHom.mem_ker.mp h)
  have hpair (d : D) := ht (p d).1 (Or.inl ⟨d,rfl⟩)
    (fraction_zero e _ d.val.property.1 _ _ (hp d))
  have hnot : ⟨f t,ht0,ht1⟩ ∉ D := by
    intro hm
    let d : D := ⟨⟨f t,ht0,ht1⟩,hm⟩
    apply (hpair d).2 (p d).2 (Or.inr ⟨d,rfl⟩) (p d).2.property
    apply hf
    rw [map_mul]
    exact hp d
  obtain ⟨y,hy,_,hspan⟩ := hd _ hnot
  let d : D := ⟨y,hy⟩
  obtain ⟨i,hi,hi'⟩ := (hpair d).1
  exact fraction_span_ne e _ _ _ _ (hp d) i hi hi' hspan

end CX
