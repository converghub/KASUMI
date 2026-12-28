import PeriodicGrid

/-! Restrict to the left slab without introducing a large boundary
error. The horizontal correction is a centered ramp. Its slope, the
section flux divided by the width, becomes a row-constant source. -/

noncomputable section
namespace Kasumi.Grid
namespace Periodic
variable {m : ℕ}

def slope (f : Face (2*m) (2*m) → ℝ) (a : ℕ) : ℝ := hor f a m / (m:ℝ)

def corrected (f : Face (2*m) (2*m) → ℝ) (a x : ℕ) : ℝ :=
  hor f a x - ((x:ℝ) - (m:ℝ)/2) * slope f a

theorem slope_bound (hm : 0 < m) {f : Face (2*m) (2*m) → ℝ}
    (hf : Fits (unitGrid (2*m) (2*m)) f) (a : ℕ) :
    (m:ℝ) * |slope f a| ≤ 1 := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [slope,abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  exact hor_bound hf _ _

theorem corrected_bound (hm : 0 < m) {f : Face (2*m) (2*m) → ℝ}
    (hf : Fits (unitGrid (2*m) (2*m)) f) (a x : ℕ) (hx : x ≤ m) :
    |corrected f a x| ≤ 3/2 := by
  have hxm : (x:ℝ) ≤ m := Nat.cast_le.mpr hx
  have he : |(x:ℝ) - (m:ℝ)/2| ≤ (m:ℝ)/2 := by
    rw [abs_le]
    constructor <;> linarith only [hxm,Nat.cast_nonneg (α := ℝ) x]
  unfold corrected
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [hor_bound hf a x,slope_bound hm hf a,
    mul_le_mul_of_nonneg_right he (abs_nonneg (slope f a))]

theorem corrected_seam (hm : 0 < m) (f : Face (2*m) (2*m) → ℝ) (a : ℕ) :
    corrected f a m = corrected f a 0 := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h0 : hor f a 0 = 0 := by simp [hor]
  unfold corrected
  rw [h0,Nat.cast_zero]
  have he : (m:ℝ) * slope f a = hor f a m := mul_div_cancel₀ _ hp.ne'
  linarith only [he]

def horizontal (f : Face (2*m) (2*m) → ℝ) (i : HalfSite m) : ℝ :=
  corrected f i.1.val (i.2.val+1)

def vertical (f : Face (2*m) (2*m) → ℝ) (i : HalfSite m) : ℝ :=
  ver f (i.1.val+1) i.2.val

theorem decompose (hm : 0 < m) (f : Face (2*m) (2*m) → ℝ) (i : HalfSite m) :
    div (unitGrid (2*m) (2*m)) f (site i) =
      horizontal f i - horizontal f (left m i) +
        (vertical f i - vertical f (up m i)) + slope f i.1.val := by
  have hs := previous (corrected_seam hm f i.1.val) i.2
  have hv := previous (g := fun y => ver f y i.2.val) (by simp [ver]) i.1
  rw [stencil]
  change hor f i.1.val (i.2.val+1) - hor f i.1.val i.2.val +
     (ver f (i.1.val+1) i.2.val - ver f i.1.val i.2.val) =
     corrected f i.1.val (i.2.val+1) - corrected f i.1.val ((prev m i.2).val+1) +
     (ver f (i.1.val+1) i.2.val - ver f ((prev (2*m) i.1).val+1) i.2.val) + slope f i.1.val
  rw [hs,hv]
  unfold corrected
  rw [Nat.cast_add,Nat.cast_one]
  ring

end Periodic
open Periodic

/-- Periodic difference representation of the true left-hand data.
The centered potential gives the tighter horizontal bound 3/2. -/
theorem periodic_centered (m : ℕ) (hm : 0 < m) :
    ∃ (site : HalfSite m → Cell (2*m) (2*m)) (P Q : Equiv.Perm (HalfSite m)),
      Function.Commute (P : HalfSite m → HalfSite m) (Q : HalfSite m → HalfSite m) ∧
      (∀ r : Cell (2*m) (2*m) → ℝ,
        (∑ i, r (site i)) = total (slab (2*m) (2*m) m) r) ∧
      ∀ r, Input (unitGrid (2*m) (2*m)) r → ∃ h v z : HalfSite m → ℝ,
        (∀ i, r (site i) = h i - h (P i) + (v i - v (Q i)) + z i) ∧
        (∀ i, |h i| ≤ 3/2) ∧ (∀ i, |v i| ≤ 1) ∧ (∀ i, (m:ℝ) * |z i| ≤ 1) := by
  refine ⟨site,left m,up m,left_up m,site_sum,?_⟩
  rintro _ ⟨⟨f,hf,rfl⟩,_⟩
  exact ⟨horizontal f,vertical f,fun i => slope f i.1.val,decompose hm f,
    fun i => corrected_bound hm hf _ _ i.2.isLt,fun _ => ver_bound hf _ _,
    fun _ => slope_bound hm hf _⟩

theorem periodic (m : ℕ) (hm : 0 < m) :
    ∃ (site : HalfSite m → Cell (2*m) (2*m)) (P Q : Equiv.Perm (HalfSite m)),
      Function.Commute (P : HalfSite m → HalfSite m) (Q : HalfSite m → HalfSite m) ∧
      (∀ r : Cell (2*m) (2*m) → ℝ,
        (∑ i, r (site i)) = total (slab (2*m) (2*m) m) r) ∧
      ∀ r, Input (unitGrid (2*m) (2*m)) r → ∃ h v z : HalfSite m → ℝ,
        (∀ i, r (site i) = h i - h (P i) + (v i - v (Q i)) + z i) ∧
        (∀ i, |h i| ≤ 2) ∧ (∀ i, |v i| ≤ 1) ∧ (∀ i, (m:ℝ) * |z i| ≤ 1) := by
  obtain ⟨s,P,Q,hc,ht,hs⟩ := periodic_centered m hm
  refine ⟨s,P,Q,hc,ht,fun r hr => ?_⟩
  obtain ⟨h,v,z,he,hh,hv,hz⟩ := hs r hr
  exact ⟨h,v,z,he,fun i => (hh i).trans (by norm_num),hv,hz⟩

end Kasumi.Grid
#print axioms Kasumi.Grid.periodic_centered
#print axioms Kasumi.Grid.periodic
