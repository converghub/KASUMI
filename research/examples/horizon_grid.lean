import horizon_criterion
import horizon_shear

/-! Error in the supremum norm for the two transverse components.
The material cells can have different widths and either may cross zero.
Only the nonlinear terms are sampled. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon.Shear
open Coupled Set

def profile (Y Z : ℝ → ℝ) (c : ℝ) : Motion :=
  coast (fun x => c • x + ![Y (x 1), Z (x 2), 0])

def reconstruct (a u p q c : ℝ) : Motion :=
  profile (Grid.chord a u) (Grid.chord p q) c

def radius (a u p q : ℝ) := max ((u-a)^2 / 4) ((q-p)^2 / 4)

variable {b : Body} {a u p q c t T : ℝ} {m : Motion} {x : Vec}

theorem transverse_norm (y z Y Z : ℝ) :
    ‖(![Y,Z,0] : Vec) - ![y,z,0]‖ = max |Y-y| |Z-z| := by
  have hn : 0 ≤ max |Y-y| |Z-z| := (abs_nonneg _).trans (le_max_left _ _)
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs,hn]
  · apply max_le
    · simpa only [Real.norm_eq_abs] using (norm_le_pi_norm ((![Y,Z,0] : Vec) - ![y,z,0]) 0)
    · simpa only [Real.norm_eq_abs] using (norm_le_pi_norm ((![Y,Z,0] : Vec) - ![y,z,0]) 1)

/-- The identity holds against any admissible motion, including at the
last time. The two scalar discrepancies act on distinct axes. -/
theorem profile_error (h : Admissible m b c T (v c))
    (hs : ∀ z ∈ closure b.solid, z 1 < 0 ∧ z 2 < 0)
    (ht : t ∈ Icc 0 T) (hx : x ∈ b.region) (Y Z : ℝ → ℝ) :
    ‖(profile Y Z c).pos t x - m.pos t x‖ =
      t * max |Y (x 1) - Grid.g (x 1)| |Z (x 2) - Grid.g (x 2)| ∧
    ‖(profile Y Z c).vel t x - m.vel t x‖ =
      max |Y (x 1) - Grid.g (x 1)| |Z (x 2) - Grid.g (x 2)| := by
  have he := h.exact (data hs c) ⟨x,hx⟩ t ht
  rw [he.1 hx,he.2 hx]
  simp only [profile,coast,v,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.1,transverse_norm,and_self]

theorem pointwise_error (h : Admissible m b c T (v c))
    (hs : ∀ z ∈ closure b.solid, z 1 < 0 ∧ z 2 < 0)
    (ht : t ∈ Icc 0 T) (hx : x ∈ b.region) (a u p q : ℝ) :
    ‖(reconstruct a u p q c).pos t x - m.pos t x‖ =
      t * max |Grid.chord a u (x 1) - Grid.g (x 1)| |Grid.chord p q (x 2) - Grid.g (x 2)| ∧
    ‖(reconstruct a u p q c).vel t x - m.vel t x‖ =
      max |Grid.chord a u (x 1) - Grid.g (x 1)| |Grid.chord p q (x 2) - Grid.g (x 2)| :=
  profile_error h hs ht hx (Grid.chord a u) (Grid.chord p q)

theorem pointwise_bound (h : Admissible m b c T (v c))
    (hs : ∀ z ∈ closure b.solid, z 1 < 0 ∧ z 2 < 0)
    (ht : t ∈ Icc 0 T) (hx : x ∈ b.region)
    (hu : a < u) (hy : x 1 ∈ Icc a u) (hq : p < q) (hz : x 2 ∈ Icc p q) :
    ‖(reconstruct a u p q c).pos t x - m.pos t x‖ ≤ t * radius a u p q ∧
    ‖(reconstruct a u p q c).vel t x - m.vel t x‖ ≤ radius a u p q := by
  obtain ⟨hp,hv⟩ := pointwise_error h hs ht hx a u p q
  rw [hp,hv]
  have hmax := max_le_max (Grid.cell_bound hu hy) (Grid.cell_bound hq hz)
  exact ⟨mul_le_mul_of_nonneg_left hmax ht.1,hmax⟩

theorem pointwise_sharp (h : Admissible m b c T (v c))
    (hs : ∀ z ∈ closure b.solid, z 1 < 0 ∧ z 2 < 0)
    (ht : t ∈ Icc 0 T) (hx : x ∈ b.region)
    (hu : a < u) (ha : 0 ≤ a) (hy : x 1 = (a+u)/2)
    (hq : p < q) (hp : 0 ≤ p) (hz : x 2 = (p+q)/2) :
    ‖(reconstruct a u p q c).pos t x - m.pos t x‖ = t * radius a u p q ∧
    ‖(reconstruct a u p q c).vel t x - m.vel t x‖ = radius a u p q := by
  obtain ⟨hr,hv⟩ := pointwise_error h hs ht hx a u p q
  rw [hr,hv,hy,hz,Grid.cell_sharp hu ha,Grid.cell_sharp hq hp]
  exact ⟨rfl,rfl⟩

/-- An arbitrary pair of endpoint values replaces the exact samples. -/
def sampled (a u A U y : ℝ) := ((u-y)*A + (y-a)*U) / (u-a)

theorem sampled_bound {A U y η : ℝ} (hu : a < u) (hy : y ∈ Icc a u)
    (ha : |A - Grid.g a| ≤ η) (hb : |U - Grid.g u| ≤ η) :
    |sampled a u A U y - Grid.g y| ≤ (u-a)^2 / 4 + η := by
  have hL := sub_nonneg.mpr hy.1
  have hR := sub_nonneg.mpr hy.2
  have hD := sub_pos.mpr hu
  have he : sampled a u A U y - Grid.g y = (Grid.chord a u y - Grid.g y) +
      ((u-y)*(A - Grid.g a) + (y-a)*(U - Grid.g u)) / (u-a) := by
    unfold sampled Grid.chord
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (Grid.cell_bound hu hy) ?_)
  rw [abs_div,abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hR,abs_of_nonneg hL]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hR)
    (mul_le_mul_of_nonneg_left hb hL)).trans_eq (by ring)

/-- Four independent absolute nodal errors bounded by η enlarge the
velocity certificate by at most η, with no factor depending on width. -/
theorem nodal_bound {A U P Q η : ℝ} (h : Admissible m b c T (v c))
    (hs : ∀ z ∈ closure b.solid, z 1 < 0 ∧ z 2 < 0)
    (ht : t ∈ Icc 0 T) (hx : x ∈ b.region)
    (hu : a < u) (hy : x 1 ∈ Icc a u) (hq : p < q) (hz : x 2 ∈ Icc p q)
    (hA : |A - Grid.g a| ≤ η) (hU : |U - Grid.g u| ≤ η)
    (hP : |P - Grid.g p| ≤ η) (hQ : |Q - Grid.g q| ≤ η) :
    let M := profile (sampled a u A U) (sampled p q P Q) c
    ‖M.pos t x - m.pos t x‖ ≤ t * (radius a u p q + η) ∧
    ‖M.vel t x - m.vel t x‖ ≤ radius a u p q + η := by
  dsimp only
  obtain ⟨hpos,hvel⟩ := profile_error h hs ht hx (sampled a u A U) (sampled p q P Q)
  rw [hpos,hvel]
  have hmax := (max_le_max (sampled_bound hu hy hA hU) (sampled_bound hq hz hP hQ)).trans
    (show max ((u-a)^2 / 4 + η) ((q-p)^2 / 4 + η) ≤ radius a u p q + η from
      max_le (add_le_add (le_max_left _ _) le_rfl) (add_le_add (le_max_right _ _) le_rfl))
  exact ⟨mul_le_mul_of_nonneg_left hmax ht.1,hmax⟩

end Kasumi.FreeBoundary.Horizon.Shear
end
#print axioms Kasumi.FreeBoundary.Horizon.Shear.transverse_norm
#print axioms Kasumi.FreeBoundary.Horizon.Shear.profile_error
#print axioms Kasumi.FreeBoundary.Horizon.Shear.pointwise_error
#print axioms Kasumi.FreeBoundary.Horizon.Shear.pointwise_bound
#print axioms Kasumi.FreeBoundary.Horizon.Shear.pointwise_sharp
#print axioms Kasumi.FreeBoundary.Horizon.Shear.sampled_bound
#print axioms Kasumi.FreeBoundary.Horizon.Shear.nodal_bound
