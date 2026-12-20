import RCompact

namespace CX
open Polynomial

variable {A k X : Type} [CommRing A] [Field k]

private theorem encode_ideal (I : Ideal A) (l : List A) (h : ∀ a ∈ l, a ∈ I) :
    ∃ Q : Polynomial A, (∀ t, Q.eval t ∈ I) ∧ ∀ a ∈ l, ∃ n, Q.coeff n = a := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨Q,hQ,hc⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨C a + Q * Polynomial.X, ?_, ?_⟩
    · intro t
      rw [eval_add,eval_C,eval_mul,eval_X]
      exact I.add_mem (h _ (List.mem_cons_self ..)) (I.mul_mem_right _ (hQ t))
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨0, by simp⟩
    obtain ⟨n,hn⟩ := hc b hb
    exact ⟨n+1, by simp [coeff_mul_X,hn]⟩

theorem forced_zero [UniqueFactorizationMonoid A] [Nonempty X]
    (e : X → A →+* k) (hg : Good e)
    (hq : ∀ Q : Polynomial A, (∀ x, Q.map (e x) ≠ 0) → ∃ t : A, ∀ x, e x (Q.eval t) ≠ 0)
    (I : Ideal A) (h : ∀ a ∈ I, ∃ x, e x a = 0) : ∃ x, ∀ a ∈ I, e x a = 0 := by
  apply common_zero e hg I
  intro S hS
  obtain ⟨Q,hQ,hc⟩ := encode_ideal I S.toList fun a ha => hS a (Finset.mem_toList.mp ha)
  by_contra hn
  have hm (x : X) : Q.map (e x) ≠ 0 := by
    intro hz
    apply hn
    refine ⟨x,fun a ha => ?_⟩
    obtain ⟨n,hn⟩ := hc a (Finset.mem_toList.mpr ha)
    rw [← hn, ← coeff_map, hz, coeff_zero]
  obtain ⟨t,ht⟩ := hq Q hm
  obtain ⟨x,hx⟩ := h _ (hQ t)
  exact ht x hx

end CX
