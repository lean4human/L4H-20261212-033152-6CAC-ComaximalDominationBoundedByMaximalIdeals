import RPoly
import Mathlib.Data.Set.Countable

namespace CX

abbrev Points := ℕ × ℕ

def line (i : ℕ) : Set Points := {x | x.1 = i}

variable {A k : Type} [CommRing A] [Field k]

def Thin (e : Points → A →+* k) : Prop :=
  ∀ p : A, p ≠ 0 → ∀ i : ℕ, (Z e p ∩ line i).Finite

def curves (e : Points → A →+* k) : Set (Set Points) :=
  Set.range line ∪ Z e '' {p | Irreducible p ∧ (Z e p).Infinite}

theorem line_infinite (i : ℕ) : (line i).Infinite := by
  exact (Set.infinite_range_of_injective (f := fun n : ℕ => (i,n))
    (fun _ _ h => (Prod.mk.inj h).2)).mono (by rintro _ ⟨n,rfl⟩; rfl)

theorem z_assoc {p q : A} (e : Points → A →+* k) (h : Associated p q) :
    Z e p = Z e q := by
  obtain ⟨u,rfl⟩ := h
  ext x
  have hne := (u.isUnit.map (e x)).ne_zero
  simp [Z, hne]

theorem curves_countable [Countable A] (e : Points → A →+* k) :
    (curves e).Countable :=
  (Set.countable_range line).union (Set.to_countable _ |>.image (Z e))

theorem curves_inf (e : Points → A →+* k) (c : Set Points) (hc : c ∈ curves e) :
    c.Infinite := by
  rcases hc with ⟨i,rfl⟩ | ⟨p,hp,rfl⟩
  · exact line_infinite i
  · exact hp.2

theorem curves_inter {e : Points → A →+* k} (hg : Good e) (ht : Thin e)
    (c : Set Points) (hc : c ∈ curves e) (d : Set Points) (hd : d ∈ curves e)
    (hne : c ≠ d) : (c ∩ d).Finite := by
  rcases hc with ⟨i,rfl⟩ | ⟨p,hp,rfl⟩ <;> rcases hd with ⟨j,rfl⟩ | ⟨q,hq,rfl⟩
  · have h : (line i ∩ line j) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun x hx => hne (congrArg line (Eq.trans (Eq.symm hx.1) hx.2))
    rw [h]
    exact Set.finite_empty
  · rw [Set.inter_comm]
    exact ht q hq.1.ne_zero i
  · exact ht p hp.1.ne_zero j
  · exact hg.2 p q hp.1 hq.1 (fun h => hne (z_assoc e h))

theorem fresh {e : Points → A →+* k} (hg : Good e) (ht : Thin e)
    (s : Set (Set Points)) (hs : s.Finite) (hc : s ⊆ curves e)
    (a : A) (ha : a ≠ 0) :
    {x | x ∉ ⋃₀ s ∧ e x a ≠ 0}.Infinite := by
  have hi : Function.Injective line := by
    intro i j h
    have hx : (i,0) ∈ line j := h ▸ (show (i,0) ∈ line i from rfl)
    exact hx
  obtain ⟨_,⟨i,rfl⟩,h⟩ := (Set.infinite_range_of_injective hi).exists_notMem_finite hs
  have hfin : (⋃ c ∈ s, c ∩ line i).Finite :=
    hs.biUnion fun c hcs => curves_inter hg ht c (hc hcs) (line i)
      (Or.inl ⟨i,rfl⟩) (by rintro rfl; contradiction)
  apply ((line_infinite i).sdiff (hfin.union (ht a ha i))).mono
  intro x hx
  refine ⟨?_,fun hxa => hx.2 (Or.inr ⟨hxa,hx.1⟩)⟩
  rintro ⟨c,hcs,hxc⟩
  exact hx.2 (Or.inl (Set.mem_iUnion₂.mpr ⟨c,hcs,hxc,hx.1⟩))

variable [UniqueFactorizationMonoid A]

theorem finite_on {e : Points → A →+* k} {c : Set Points}
    (h : ∀ p : A, Irreducible p → (Z e p ∩ c).Finite)
    (a : A) (ha : a ≠ 0) : (Z e a ∩ c).Finite := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (ha rfl).elim
  | unit u hu =>
    exact Set.finite_empty.subset fun x hx => ((hu.map (e x)).ne_zero hx.1).elim
  | mul a i hne hi ih =>
    apply ((h i hi).union (ih hne)).subset
    intro x hx
    have hz : e x (i*a) = 0 := hx.1
    rw [map_mul, mul_eq_zero] at hz
    exact hz.imp (fun t => ⟨t,hx.2⟩) (fun t => ⟨t,hx.2⟩)

end CX
