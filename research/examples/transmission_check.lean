import transmission_inverse

/-! A rational witness for a shock-speed jump. All obligations reduce
to pressure comparisons and polynomial inequalities. -/
noncomputable section
namespace Kasumi.Transmission
open Set

structure Box (a : Medium) (p l r x y : ℝ) : Prop where
  load : p ∈ Icc l r
  normal : 1 ≤ l
  bound : J a p ∈ Icc x y

variable {a : Medium} {l r p x y u v q z w : ℝ}

theorem enclose_J (hp : p ∈ Icc l r) (h : 1 ≤ l) (h₁ : 0 < x) (h₂ : x ≤ y) (h₃ : y ≤ 1)
    (hx : r ≤ pressure a x) (hy : pressure a y ≤ l) :
    Box a p l r x y := by
  have he := stretch_spec a (h.trans hp.1)
  refine ⟨hp,h,?_,?_⟩
  · by_contra! ht
    linarith only [hx,hp.2,he.2,falling a he.1 ⟨h₁,h₂.trans h₃⟩ ht]
  · by_contra! ht
    linarith only [hy,hp.1,he.2,falling a ⟨h₁.trans_le h₂,h₃⟩ he.1 ht]

theorem enclose_rest (a : Medium) : Box a 1 1 1 1 1 :=
  ⟨⟨le_rfl,le_rfl⟩,le_rfl,by rw [J_base]; exact ⟨le_rfl,le_rfl⟩⟩

theorem enclose_jump (hp : Box a p l r x y) (hq : Box a q u v z w)
    (s t : ℝ) (h : r ≤ u) (hk : w ≤ x)
    (hs : s^2*a.rho ≤ (u-r)*(x-w)) (ht : (v-l)*(y-z) ≤ t^2*a.rho) (hn : 0 ≤ t) :
    jump a p q ∈ Icc s t := by
  have h₁ := sub_nonneg.mpr h
  have h₂ := sub_nonneg.mpr hk
  have h₃ := sub_le_sub hq.load.1 hp.load.2
  have h₄ := sub_le_sub hp.bound.1 hq.bound.2
  have h₅ := sub_le_sub hq.load.2 hp.load.1
  have h₆ := sub_le_sub hp.bound.2 hq.bound.1
  exact ⟨Real.le_sqrt_of_sq_le ((le_div_iff₀ a.density).mpr
    (hs.trans (mul_le_mul h₃ h₄ h₂ (h₁.trans h₃)))),
    Real.sqrt_le_iff.mpr ⟨hn,(div_le_iff₀ a.density).mpr
      ((mul_le_mul h₅ h₆ (h₂.trans h₄) (h₁.trans (h₃.trans h₅))).trans ht)⟩⟩

theorem check_match {b : Medium} {i j k m t s g h e f : ℝ}
    (hp : 1 < p) (hm : Matched a b p q) (hl : p ≤ l) (hr : p ≤ r)
    (h₀ : jump a 1 p ∈ Icc i j)
    (h₁ : jump a p l ∈ Icc k m) (h₂ : jump b 1 l ∈ Icc t s)
    (h₃ : jump a p r ∈ Icc g h) (h₄ : jump b 1 r ∈ Icc e f)
    (h₅ : m+s < i) (h₆ : j < g+e) : q ∈ Icc l r :=
  pressure_bracket hp hm hl hr ((add_le_add h₁.2 h₂.2).trans (h₅.le.trans h₀.1))
    (h₀.2.trans (h₆.le.trans (add_le_add h₃.1 h₄.1)))

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.enclose_J
#print axioms Kasumi.Transmission.enclose_rest
#print axioms Kasumi.Transmission.enclose_jump
#print axioms Kasumi.Transmission.check_match
