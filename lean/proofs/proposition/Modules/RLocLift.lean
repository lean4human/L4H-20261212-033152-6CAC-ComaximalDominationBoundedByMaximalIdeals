import RLoc
import Mathlib.Algebra.Ring.ULift

namespace CX
universe u

private abbrev MaxI (R : Type*) [CommRing R] := {M : Ideal R // M.IsMaximal}
private abbrev Vert (R : Type*) [CommRing R] :=
  {x : R // ¬ IsUnit x ∧ ∃ M : MaxI R, x ∉ M.1}

variable {R S : Type*} [CommRing R] [CommRing S]

private def pullMax (e : R ≃+* S) (M : MaxI S) : MaxI R := by
  have : M.val.IsMaximal := M.property
  exact ⟨M.val.comap e.toRingHom, Ideal.comap_isMaximal_of_surjective _ e.surjective⟩

private theorem pullMax_injective (e : R ≃+* S) : Function.Injective (pullMax e) := by
  intro M N h
  exact Subtype.ext (Ideal.comap_injective_of_surjective e.toRingHom e.surjective
    (congrArg Subtype.val h))

private def pushVert (e : R ≃+* S) (x : Vert R) : Vert S := by
  refine ⟨e x.val, fun h => x.property.1 ?_, ?_⟩
  · simpa using h.map e.symm
  · obtain ⟨M,hM⟩ := x.property.2
    refine ⟨pullMax e.symm M, fun h => hM ?_⟩
    change e.symm (e x.val) ∈ M.val at h
    rwa [e.symm_apply_apply] at h

private theorem pushVert_inv (e : R ≃+* S) (x : Vert R) :
    pushVert e.symm (pushVert e x) = x :=
  Subtype.ext (e.symm_apply_apply x.val)

theorem graphBound_down (h : graphBound.{u}) : graphBound.{0} := by
  intro A _ _
  change Infinite (MaxI A) → ∃ D : Set (Vert A), _
  intro hi
  let e : A ≃+* ULift.{u} A := ULift.ringEquiv.symm
  have hi' : Infinite (MaxI (ULift.{u} A)) := Infinite.of_injective _ (pullMax_injective e.symm)
  obtain ⟨D,hc,hd⟩ := h _ hi'
  let B := pushVert e ⁻¹' D
  refine ⟨B, ?_, ?_⟩
  · obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hc
    refine (Cardinal.le_def _ _).mpr ⟨⟨fun x => pullMax e (g ⟨pushVert e x.val,x.property⟩),?_⟩⟩
    intro x y hxy
    have h' : pushVert e x.val = pushVert e y.val :=
      congrArg Subtype.val (g.injective (pullMax_injective e hxy))
    exact Subtype.ext (Function.LeftInverse.injective (pushVert_inv e) h')
  intro x hx
  obtain ⟨y,hy,hne,ht⟩ := hd (pushVert e x) hx
  have heq : pushVert e (pushVert e.symm y) = y := pushVert_inv e.symm y
  refine ⟨pushVert e.symm y, show pushVert e _ ∈ D by rwa [heq], ?_, ?_⟩
  · exact fun hxy => hne ((congrArg (pushVert e) hxy).trans heq)
  · have hmap := congrArg (Ideal.map e.symm.toRingHom) ht
    rw [Ideal.map_top, Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at hmap
    change Ideal.span ({e.symm (e x.val), e.symm y.val} : Set A) = ⊤ at hmap
    rwa [e.symm_apply_apply] at hmap

end CX
