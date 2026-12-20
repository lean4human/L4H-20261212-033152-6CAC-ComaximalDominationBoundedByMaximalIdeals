import RPick

namespace CX
open Polynomial
noncomputable section

variable {A k : Type} [CommRing A] [Field k]
    {e : Points → A →+* k} {t : Points → k} {Q : Polynomial A}

theorem z_C (e : Points → A →+* k) (t : Points → k) (a : A) :
    Z (assign e t) (C a) = Z e a := by
  ext x
  simp [Z, assign]

theorem z_dvd {P : Polynomial A} (hQ : ∀ x, assign e t x Q ≠ 0) (hd : P ∣ Q) :
    Z (assign e t) P = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  exact hQ x (zero_dvd_iff.mp ((show assign e t x P = 0 from hx) ▸ map_dvd (assign e t x) hd))

variable [IsDomain A] [UniqueFactorizationMonoid A]

def Cross (e : Points → A →+* k) (t : Points → k) (Q : Polynomial A) : Prop :=
  ∀ c ∈ curves e, ∀ H, active Q H → (Z (assign e t) H ∩ c).Finite

omit [IsDomain A] in
theorem cross_old (hg : Good e) (hc : Cross e t Q) {H : Polynomial A}
    (h : active Q H) (a : A) (ha : a ≠ 0) :
    (Z e a ∩ Z (assign e t) H).Finite := by
  apply finite_on _ a ha
  intro p hp
  rcases hg.1 p hp with hz|hz
  · simp [hz]
  · rw [Set.inter_comm]
    exact hc _ (Or.inr ⟨p,⟨hp,hz⟩,rfl⟩) H h

theorem cross_new (hg : Good e) (hc : Cross e t Q) {H P : Polynomial A}
    (h : active Q H) (hp : Irreducible P) (hn : ¬ Associated H P) :
    (Z (assign e t) H ∩ Z (assign e t) P).Finite := by
  have hnd : ¬ H ∣ P := fun hd => hn ((h.1.dvd_irreducible_iff_associated hp).mp hd)
  obtain ⟨a,ha,he⟩ := common_root e h.1 h.2.1 hnd
  exact (cross_old hg hc h a ha).subset fun x hx => ⟨he x (t x) hx.1 hx.2,hx.1⟩

theorem good_step (hg : Good e) (hQ : ∀ x, assign e t x Q ≠ 0)
    (hi : ∀ H, active Q H → (Z (assign e t) H).Infinite) (hc : Cross e t Q) :
    Good (assign e t) := by
  constructor
  · intro p hp
    by_cases hd : p ∣ Q
    · exact Or.inl (z_dvd hQ hd)
    rcases Nat.eq_zero_or_pos p.natDegree with hz|hz
    · obtain ⟨a,ha,rfl⟩ := irred_const hp hz
      rw [z_C]
      exact hg.1 a ha
    · exact Or.inr (hi p ⟨hp,hz,hd⟩)
  · intro p r hp hr hn
    by_cases hd : p ∣ Q
    · simp [z_dvd hQ hd]
    by_cases hd' : r ∣ Q
    · simp [z_dvd hQ hd']
    rcases Nat.eq_zero_or_pos p.natDegree with hz|hz
    · rcases Nat.eq_zero_or_pos r.natDegree with hz'|hz'
      · obtain ⟨a,ha,rfl⟩ := irred_const hp hz
        obtain ⟨b,hb,rfl⟩ := irred_const hr hz'
        rw [z_C, z_C]
        exact hg.2 a b ha hb (fun h => hn (associated_C_iff.mpr h))
      · rw [Set.inter_comm]
        exact cross_new hg hc ⟨hr,hz',hd'⟩ hp (fun h => hn h.symm)
    · exact cross_new hg hc ⟨hp,hz,hd⟩ hr hn

omit [IsDomain A] in
theorem thin_step (ht : Thin e) (hQ : ∀ x, assign e t x Q ≠ 0)
    (hc : Cross e t Q) : Thin (assign e t) := by
  intro a ha i
  apply finite_on _ a ha
  intro p hp
  by_cases hd : p ∣ Q
  · simp [z_dvd hQ hd]
  rcases Nat.eq_zero_or_pos p.natDegree with hz|hz
  · obtain ⟨b,hb,rfl⟩ := irred_const hp hz
    rw [z_C]
    exact ht b hb.ne_zero i
  · exact hc _ (Or.inl ⟨i,rfl⟩) _ ⟨hp,hz,hd⟩

omit [IsDomain A] in
theorem hit_old (hg : Good e) (h : ∀ c ∈ curves e, ∃ x ∈ c, t x = 0)
    (a : A) (ha : ∃ x, e x a = 0) : ∃ x, e x a = 0 ∧ t x = 0 := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    obtain ⟨x,_,hx⟩ := h _ (Or.inl ⟨0,rfl⟩)
    exact ⟨x,map_zero _,hx⟩
  | unit u hu =>
    obtain ⟨x,hx⟩ := ha
    exact ((hu.map (e x)).ne_zero hx).elim
  | mul a p _ hp ih =>
    obtain ⟨x,hx⟩ := ha
    rw [map_mul,mul_eq_zero] at hx
    rcases hx with h1|h1
    · have hi := (hg.1 p hp).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x,h1⟩)
      obtain ⟨y,hy,hz⟩ := h _ (Or.inr ⟨p,⟨hp,hi⟩,rfl⟩)
      exact ⟨y,by rw [map_mul,show e y p = 0 from hy,zero_mul],hz⟩
    · obtain ⟨y,hy,hz⟩ := ih ⟨x,h1⟩
      exact ⟨y,by rw [map_mul,hy,mul_zero],hz⟩

theorem extend [Countable A] [IsAlgClosed k] [Infinite k]
    (hg : Good e) (ht : Thin e) (Q : Polynomial A) (hQ : ∀ x, Q.map (e x) ≠ 0) :
    ∃ t : Points → k, Good (assign e t) ∧ Thin (assign e t) ∧
      (∀ x, assign e t x Q ≠ 0) ∧
      (Q = 1 → ∀ a : A, (∃ x, e x a = 0) → ∃ x, e x a = 0 ∧ t x = 0) := by
  obtain ⟨t,hn,hh,hi,hc⟩ := pick hg ht Q hQ
  exact ⟨t,good_step hg hn hi hc,thin_step ht hn hc,hn,fun h => hit_old hg (hh h)⟩

end
end CX
