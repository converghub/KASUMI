import bath_data

/-! At each material contact the incoming and scattered traces carry a
common traction. The power lost there equals the resistance times the
squared velocity jump. In the bulk all axial pairs exchange momentum. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

/-- Incoming and outgoing data on the left, then outgoing and incoming
data on the right. The two tractions use one fixed normal. -/
def ContactLaw (κ a l r c heat : ℝ) : Prop :=
  shear a l = shear r c ∧
  shear a l = -κ*(speed a l - speed r c) ∧
  heat = κ*(speed a l - speed r c)^2

theorem turn_law {κ b : ℝ} (h : b = κ*(1-b)) (a c : ℝ) :
    ContactLaw κ a (turn b a c) (turn b c a) c (b*(1-b)*(a-c)^2) := by
  unfold ContactLaw shear speed turn
  refine ⟨by ring,?_,?_⟩
  · linear_combination -(a-c)*h
  · linear_combination (1-b)*(a-c)^2*h

theorem contact_laws {p : ℝ} (hp : 0 ≤ p) {k : ℝ → ℝ} {u : Flow}
    (h : Transport (p/(1+p)) k u) {t : ℝ} (ht : t ∈ slab) :
    shear (u 0 t 0) (u 1 t 1) = 0 ∧ shear (u 4 t 1) (u 5 t 0) = 0 ∧
    ContactLaw 1 (u 0 t 1) (u 1 t 0) (u 2 t 0) (u 3 t 1) (dragPower (trace u t)) ∧
    ContactLaw p (u 2 t 1) (u 3 t 0) (u 4 t 0) (u 5 t 1)
      (slipPower (p/(1+p)) (trace u t)) := by
  have hb : p/(1+p) = p * (1-p/(1+p)) := by field_simp
  rw [h.boundary _ ht 0,h.boundary _ ht 5,h.boundary _ ht 1,
    h.boundary _ ht 2,h.boundary _ ht 3,h.boundary _ ht 4]
  refine ⟨sub_self _,sub_self _,?_,turn_law hb _ _⟩
  convert turn_law (κ := 1) (b := 1/2) (by norm_num) (u 0 t 1) (u 3 t 1) using 1
  dsimp [dragPower,trace]
  ring

theorem six_terms (f : Idx → ℝ) :
    (∑ i, f i) = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) := by
  simp only [Idx,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = _
  ring

theorem scatter_mass (b : ℝ) (x : Values) :
    ∑ i, (scatter b x i - x i) = 0 := by
  rw [six_terms]
  change (x 1 - x 0 + (turn (1/2) (x 0) (x 3) - x 1)) +
    (turn (1/2) (x 3) (x 0) - x 2 + (turn b (x 2) (x 5) - x 3)) +
    (turn b (x 5) (x 2) - x 4 + (x 4 - x 5)) = 0
  unfold turn
  ring

theorem scatter_energy (b : ℝ) (x : Values) :
    ∑ i, ((scatter b x i)^2/2 - (x i)^2/2) = -(dragPower x + slipPower b x) := by
  rw [six_terms]
  change (x 1^2/2 - x 0^2/2 + ((turn (1/2) (x 0) (x 3))^2/2 - x 1^2/2)) +
    ((turn (1/2) (x 3) (x 0))^2/2 - x 2^2/2 + ((turn b (x 2) (x 5))^2/2 - x 3^2/2)) +
    ((turn b (x 5) (x 2))^2/2 - x 4^2/2 + (x 4^2/2 - x 5^2/2)) = _
  unfold turn dragPower slipPower
  ring

variable {b t : ℝ} {k : ℝ → ℝ} {u : Flow}

theorem face_cont (h : Transport b k u) (i : Idx) {x : ℝ} (hx : x ∈ slab)
    (ht : t ∈ slab) : ContinuousOn (fun r => u i r x) (Icc 0 t) :=
  (h.cont i).comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hr => ⟨⟨hr.1,hr.2.trans ht.2⟩,hx⟩)

theorem mass_flux (h : Transport b k u) (ht : t ∈ slab) :
    (∑ i, ∫ r in (0:ℝ)..t, u i r 0 - u i r 1) = 0 := by
  have hi (i : Idx) : IntervalIntegrable (fun r => u i r 0 - u i r 1) volume 0 t :=
    ((face_cont h i (x := 0) (by norm_num [slab]) ht).sub
      (face_cont h i (x := 1) (by norm_num [slab]) ht)).intervalIntegrable_of_Icc ht.1
  rw [← intervalIntegral.integral_finset_sum (fun i _ => hi i)]
  calc
    _ = ∫ _ in (0:ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro r hr
      simp only [h.boundary r ⟨hr.1,hr.2.trans ht.2⟩]
      exact scatter_mass b (trace u r)
    _ = 0 := by simp

theorem energy_flux (h : Transport b k u) (ht : t ∈ slab) :
    (∑ i, ∫ r in (0:ℝ)..t, (u i r 0)^2/2 - (u i r 1)^2/2) =
      -(dragH u t + slipH b u t) := by
  have hc (i : Idx) := face_cont h i (x := 1) (by norm_num [slab]) ht
  have hi (i : Idx) : IntervalIntegrable
      (fun r => (u i r 0)^2/2 - (u i r 1)^2/2) volume 0 t :=
    ((((face_cont h i (x := 0) (by norm_num [slab]) ht).pow 2).div_const 2).sub
      (((hc i).pow 2).div_const 2)).intervalIntegrable_of_Icc ht.1
  have hd : ContinuousOn (fun r => dragPower (trace u r)) (Icc 0 t) :=
    ((((hc 0).sub (hc 3)).pow 2).div_const 4)
  have hs : ContinuousOn (fun r => slipPower b (trace u r)) (Icc 0 t) :=
    continuousOn_const.mul (((hc 2).sub (hc 5)).pow 2)
  rw [← intervalIntegral.integral_finset_sum (fun i _ => hi i),dragH,slipH,
    ← intervalIntegral.integral_add (hd.intervalIntegrable_of_Icc ht.1)
      (hs.intervalIntegrable_of_Icc ht.1),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro r hr
  simp only [h.boundary r ⟨hr.1,hr.2.trans ht.2⟩]
  exact scatter_energy b (trace u r)

end Kasumi.Bath
end
#print axioms Kasumi.Bath.turn_law
#print axioms Kasumi.Bath.contact_laws
#print axioms Kasumi.Bath.six_terms
#print axioms Kasumi.Bath.scatter_mass
#print axioms Kasumi.Bath.scatter_energy
#print axioms Kasumi.Bath.face_cont
#print axioms Kasumi.Bath.mass_flux
#print axioms Kasumi.Bath.energy_flux
