import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace CX
open Set

private theorem diag_pick {I X : Type} [Countable I] (s : I → Set X)
    (hs : ∀ i, (s i).Infinite) :
    ∃ p : I → X, Function.Injective p ∧ ∀ i, p i ∈ s i := by
  obtain ⟨n,hn⟩ := Countable.exists_injective_nat I
  let R (i j : I) := n i < n j
  have hw : WellFounded R := (measure n).wf
  have prev (i : I) : Set.Finite {j : I | R j i} :=
    (finite_Iio (n i)).preimage hn.injOn
  let used (i : I) (u : ∀ j : I, R j i → X) :=
    Set.range (fun j : {j : I // R j i} => u j.val j.property)
  have fresh (i : I) (u : ∀ j : I, R j i → X) :
      (s i \ used i u).Nonempty := by
    let : Finite {j : I // R j i} := (prev i).to_subtype
    exact ((hs i).sdiff (Set.finite_range _)).nonempty
  let step (i : I) (u : ∀ j : I, R j i → X) := (fresh i u).choose
  let p : I → X := hw.fix (C := fun _ => X) step
  have hp (i : I) : p i ∈ s i \ used i (fun j _ => p j) := by
    unfold p
    rw [hw.fix_eq step i]
    exact (fresh i (fun j _ => p j)).choose_spec
  have hne {i j : I} (h : R i j) : p i ≠ p j :=
    fun he => (hp j).2 ⟨⟨i,h⟩,he⟩
  refine ⟨p, ?_,fun i => (hp i).1⟩
  intro i j he
  rcases lt_trichotomy (n i) (n j) with h | h | h
  · exact False.elim (hne h he)
  · exact hn h
  · exact False.elim (hne h he.symm)

private theorem diag_rest {k X : Type} [Infinite k] [Countable X]
    (H : Set (X → Set k)) (F : X → Set k) (hh : H.Countable)
    (hf : ∀ x, (F x).Finite) (hhf : ∀ h ∈ H, {x | ¬ (h x).Finite}.Finite) :
    ∃ t : X → k, (∀ x, t x ∉ F x) ∧ ∀ h ∈ H, {x | t x ∈ h x}.Finite := by
  let := hh.to_subtype
  obtain ⟨a,ha⟩ := Countable.exists_injective_nat X
  obtain ⟨b,hb⟩ := Countable.exists_injective_nat H
  let B (x : X) := {h : H | b h ≤ a x ∧ (h.val x).Finite}
  let U (x : X) := ⋃ h ∈ B x, h.val x
  have hU (x : X) : (U x).Finite := by
    have hB : (B x).Finite :=
      ((finite_Iic (a x)).preimage hb.injOn).subset fun _ he => he.1
    exact hB.biUnion (fun h he => he.2)
  have hx (x : X) : (univ \ (F x ∪ U x)).Nonempty :=
    (infinite_univ.sdiff ((hf x).union (hU x))).nonempty
  let t (x : X) := (hx x).choose
  have ht (x : X) : t x ∉ F x ∪ U x := (hx x).choose_spec.2
  refine ⟨t,fun x he => ht x (Or.inl he),?_⟩
  intro h he
  let j : H := ⟨h,he⟩
  refine (((finite_Iio (b j)).preimage ha.injOn).union (hhf h he)).subset ?_
  intro x htx
  by_cases hlt : a x < b j
  · exact Or.inl hlt
  refine Or.inr (fun hfin => ht x (Or.inr ?_))
  exact mem_iUnion₂.mpr ⟨j,⟨Nat.le_of_not_gt hlt,hfin⟩,htx⟩

theorem diagonal {k X : Type} [Infinite k] [Countable X]
    (C : Set (Set X)) (H : Set (X → Set k)) (F : X → Set k) (hit : Prop) (z : k)
    (hc : C.Countable) (hh : H.Countable) (hci : ∀ c ∈ C, c.Infinite)
    (had : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → (c ∩ d).Finite)
    (hf : ∀ x, (F x).Finite) (hhf : ∀ h ∈ H, {x | ¬ (h x).Finite}.Finite)
    (hr : ∀ h ∈ H, ∀ S : Set (Set X), S.Finite → S ⊆ C →
      {x | x ∉ ⋃₀ S ∧ ∃ y ∈ h x, y ∉ F x}.Infinite)
    (hz : hit → ∀ x, z ∉ F x) :
    ∃ t : X → k, (∀ x, t x ∉ F x) ∧
      (hit → ∀ c ∈ C, ∃ x ∈ c, t x = z) ∧
      (∀ h ∈ H, {x | t x ∈ h x}.Infinite) ∧
      ∀ c ∈ C, ∀ h ∈ H, {x ∈ c | t x ∈ h x}.Finite := by
  classical
  let _ := hc.to_subtype
  let _ := hh.to_subtype
  let I := C ⊕ (H × ℕ)
  obtain ⟨n,hn⟩ := Countable.exists_injective_nat I
  let S (i : I) := Subtype.val '' {c : C | n (.inl c) < n i}
  have hs (i : I) : (S i).Finite := by
    have he : Function.Injective (fun c : C => n (.inl c)) :=
      fun _ _ e => Sum.inl.inj (hn e)
    exact ((finite_Iio (n i)).preimage he.injOn).image Subtype.val
  have hsC (i : I) : S i ⊆ C := by
    rintro _ ⟨c,_,rfl⟩
    exact c.property
  let A : I → Set X := fun i =>
    {x | x ∉ ⋃₀ S i ∧ Sum.elim (fun c : C => x ∈ c.val)
      (fun u : H × ℕ => ∃ y ∈ u.1.val x, y ∉ F x) i}
  have ha (i : I) : (A i).Infinite := by
    cases i with
    | inr u => exact hr u.1.val u.1.property _ (hs _) (hsC _)
    | inl c =>
      have he : (⋃ d ∈ S (.inl c), c.val ∩ d).Finite := by
        apply (hs _).biUnion
        rintro _ ⟨d,hd,rfl⟩
        refine had _ c.property _ d.property ?_
        intro he
        have : c = d := Subtype.ext he
        subst d
        exact Nat.lt_irrefl _ hd
      refine ((hci c.val c.property).sdiff he).mono ?_
      intro x hx
      refine ⟨?_,hx.1⟩
      intro h
      obtain ⟨d,hd,hx'⟩ := mem_sUnion.mp h
      exact hx.2 (mem_iUnion₂.mpr ⟨d,hd,hx.1,hx'⟩)
  obtain ⟨p,hp,hpA⟩ := diag_pick A ha
  obtain ⟨w,hw,hwH⟩ := diag_rest H F hh hf hhf
  have sel (i : I) : ∃ y : k, y ∉ F (p i) ∧
      Sum.elim (fun _ : C => hit → y = z) (fun u : H × ℕ => y ∈ u.1.val (p i)) i := by
    cases i with
    | inl c =>
      by_cases h : hit
      · exact ⟨z,hz h _,fun _ => rfl⟩
      · exact ⟨w _,hw _,fun e => (h e).elim⟩
    | inr u =>
      have he : ∃ y ∈ u.1.val (p (.inr u)), y ∉ F (p (.inr u)) := (hpA (.inr u)).2
      obtain ⟨y,h₁,h₂⟩ := he
      exact ⟨y,h₂,h₁⟩
  let b (i : I) := (sel i).choose
  let t := Function.extend p b w
  have te (i : I) : t (p i) = b i := hp.extend_apply b w i
  refine ⟨t,?_,?_,?_,?_⟩
  · intro x
    by_cases e : ∃ i, p i = x
    · obtain ⟨i,rfl⟩ := e
      rw [te]
      exact (sel i).choose_spec.1
    · rw [show t x = w x from Function.extend_apply' b w x e]
      exact hw x
  · intro h c hC
    let i : I := .inl ⟨c,hC⟩
    refine ⟨p i,(hpA i).2,(te i).trans ?_⟩
    exact (show hit → b i = z from (sel i).choose_spec.2) h
  · intro h hH
    let j (m : ℕ) : I := .inr (⟨h,hH⟩,m)
    have hj : Function.Injective j := fun _ _ e => congrArg Prod.snd (Sum.inr.inj e)
    refine (infinite_range_of_injective (hp.comp hj)).mono ?_
    rintro _ ⟨m,rfl⟩
    change t (p (j m)) ∈ h (p (j m))
    rw [te]
    exact (sel (j m)).choose_spec.2
  · intro c hc' h hh'
    let i : I := .inl ⟨c,hc'⟩
    have he : (p '' {j | n j ≤ n i}).Finite :=
      ((finite_Iic (n i)).preimage hn.injOn).image p
    refine (he.union (hwH h hh')).subset ?_
    intro x hx
    by_cases e : ∃ j, p j = x
    · obtain ⟨j,rfl⟩ := e
      refine Or.inl ⟨j,Nat.le_of_not_gt ?_,rfl⟩
      intro hlt
      exact (hpA j).1 (mem_sUnion.mpr ⟨c,⟨⟨c,hc'⟩,hlt,rfl⟩,hx.1⟩)
    · right
      have hhx := hx.2
      rw [show t x = w x from Function.extend_apply' b w x e] at hhx
      exact hhx

end CX
