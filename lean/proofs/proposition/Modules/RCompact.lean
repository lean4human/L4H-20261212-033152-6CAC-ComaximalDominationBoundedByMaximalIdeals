import RPolyBasic

namespace CX

variable {A k X : Type} [CommRing A] [Field k] [UniqueFactorizationMonoid A]

private theorem finite_obstruction (e : X → A →+* k) (hg : Good e)
    (I : Ideal A) (g : X → A) (hgI : ∀ x, g x ∈ I) (hne : ∀ x, e x (g x) ≠ 0)
    (a : A) (ha : a ≠ 0) :
    ∃ S : Finset A, (∀ b ∈ S, b ∈ I) ∧
      ∀ x, e x a = 0 → ∃ b ∈ S, e x b ≠ 0 := by
  classical
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (ha rfl)
  | unit a hu =>
    exact ⟨∅, by simp, fun x hx => False.elim ((hu.map (e x)).ne_zero hx)⟩
  | mul a p hna hp ih =>
    obtain ⟨S,hSI,hS⟩ := ih hna
    by_cases hz : ∃ y, e y p = 0
    · obtain ⟨y,hy⟩ := hz
      have hgy : g y ≠ 0 := fun h => hne y (h ▸ map_zero (e y))
      have hf : (Z e (g y) ∩ Z e p).Finite := by
        apply finite_inter_by_factors hgy
        intro q hq hqd
        apply hg.2 q p hq hp
        intro h
        obtain ⟨r,hr⟩ := h.symm.dvd.trans hqd
        exact hne y (by rw [hr, map_mul, hy, zero_mul])
      refine ⟨insert (g y) (S ∪ hf.toFinset.image g), ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hgI _
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hSI b hb
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
        exact hgI x
      intro x hx
      rw [map_mul,mul_eq_zero] at hx
      rcases hx with hx | hx
      · by_cases he : e x (g y) = 0
        · have hm : x ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨he,hx⟩
          exact ⟨g x, Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem g hm)), hne x⟩
        exact ⟨g y, Finset.mem_insert_self .., he⟩
      obtain ⟨b,hb,hb'⟩ := hS x hx
      exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_union_left _ hb),hb'⟩
    · refine ⟨S,hSI,fun x hx => hS x ?_⟩
      rw [map_mul,mul_eq_zero] at hx
      exact hx.resolve_left fun h => hz ⟨x,h⟩

theorem common_zero [Nonempty X] (e : X → A →+* k) (hg : Good e)
    (I : Ideal A) (h : ∀ S : Finset A, (∀ a ∈ S, a ∈ I) → ∃ x, ∀ a ∈ S, e x a = 0) :
    ∃ x, ∀ a ∈ I, e x a = 0 := by
  classical
  by_contra hn
  push Not at hn
  choose g hgI hne using hn
  obtain ⟨y⟩ := ‹Nonempty X›
  have hgy : g y ≠ 0 := fun h => hne y (h ▸ map_zero (e y))
  obtain ⟨S,hSI,hS⟩ := finite_obstruction e hg I g hgI hne _ hgy
  obtain ⟨x,hx⟩ := h (insert (g y) S) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hgI y
    exact hSI a ha)
  obtain ⟨a,ha,ha'⟩ := hS x (hx _ (Finset.mem_insert_self ..))
  exact ha' (hx a (Finset.mem_insert_of_mem ha))

end CX
