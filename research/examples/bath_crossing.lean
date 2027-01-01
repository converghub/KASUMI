import bath_quartic
import bath_linear
import bath_motion
import shear_shock

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release Kasumi.Transmission

variable {d : Branch} {β : ℝ} {u : Flow} {A : ℝ → ℝ}

theorem exact_quartic (hβ : β ∈ slab) (h : PacketRun d β A u)
    (x : ℝ) (hx : x ∈ Icc (0.87:ℝ) 0.925) :
    quartic (waterV u (1/16)) x = waterV u (1/16) x := by
  have hk : ∀ i, knots x i ∈ Icc (0.87:ℝ) 0.925 := by
    intro i
    fin_cases i
    · exact show (0.87:ℝ) ∈ Icc (0.87:ℝ) 0.925 by norm_num
    · exact show (0.88:ℝ) ∈ Icc (0.87:ℝ) 0.925 by norm_num
    · exact show (0.89:ℝ) ∈ Icc (0.87:ℝ) 0.925 by norm_num
    · exact show (0.90:ℝ) ∈ Icc (0.87:ℝ) 0.925 by norm_num
    · exact show (0.91:ℝ) ∈ Icc (0.87:ℝ) 0.925 by norm_num
    · exact hx
  exact sub_eq_zero.mp ((quartic_sum _ x).symm.trans
    (water_linear hβ h _ _ hk (pulse_quartic x)))

def sectionV (u : Flow) (X : ℝ) := waterV u (1/16) (1+2*X)
def currentV (d : Branch) (u : Flow) (y : ℝ) :=
  tangent u (1/16) (Function.invFun (trajectory d (1/16)) y)
def originX (d : Branch) := point (back d) (1/16)

theorem inside_packet (d : Branch) : 1+2*originX d ∈ Ioo (0.87:ℝ) 0.925 := by
  obtain ⟨⟨hh,hl⟩,he⟩ := arrival d
  unfold edge at he
  have hd : 0 < hit d := by linarith only [hh]
  have h₁ : -1 < (back d).d := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hh,he]
  have h₂ : (back d).d < -2/3 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hl,he]
  have hx : originX d = (back d).d*(1/16) := zero_add _
  constructor <;> linarith only [hx,h₁,h₂]

def CurlJump (d : Branch) (u : Flow) : Prop :=
  let X := originX d
  let s := deriv (sectionV u) X
  0 < (back d).heat ∧ trajectory d (1/16) X = X ∧
  HasDerivWithinAt (currentV d u) s (Iic X) X ∧
  HasDerivWithinAt (currentV d u) (s/J water (contactP d)) (Ici X) X ∧
  s/J water (contactP d) < s ∧ s ≤ -1/16

/-- The coefficient need only be spatially uniform. No derivative
of a numerical reconstruction enters the jump. -/
theorem thermal_curl (hβ : β ∈ slab) (h : PacketRun d β A u) : CurlJump d u := by
  let X := originX d
  have hx : 1+2*X ∈ Ioo (0.87:ℝ) 0.925 := inside_packet d
  have hz : X ∈ Ioo edge 0 := by
    unfold edge
    constructor <;> linarith only [hx.1,hx.2]
  have ht : (1:ℝ)/16 ∈ Icc 0 (hit d) := ⟨by norm_num,by linarith only [(arrival d).1.1]⟩
  obtain ⟨ha,hb⟩ := slope_limit hx (exact_quartic hβ h)
    (fun _ _ hy hw => water_slope hβ h hy hw)
  have hm : HasDerivAt (fun x : ℝ => 1+2*x) 2 X := by
    simpa using ((hasDerivAt_id' X).const_mul 2).const_add 1
  have hv : HasDerivAt (sectionV u) (deriv (waterV u (1/16)) (1+2*X)*2) X := ha.comp X hm
  have hs : deriv (sectionV u) X ≤ -1/16 := by rw [hv.deriv]; linarith only [hb]
  have hw (Y : ℝ) (hy : Y ∈ Ioo edge 0) : tangent u (1/16) Y = sectionV u Y := by
    unfold edge at hy
    have hy' : Y ∈ Icc (-2.5:ℝ) 1 := ⟨by linarith only [hy.1],hy.2.le.trans zero_le_one⟩
    simp only [tangent,if_pos hy',label,if_neg (not_lt_of_ge hy.1.le),if_pos hy.2,
      unclip (show (1:ℝ)/16 ∈ slab by norm_num [slab])]
    rfl
  obtain ⟨hl,hr⟩ := material_traces d ht hz rfl hv.differentiableAt.hasDerivAt hw
  have hp : 1 < contactP d := (post (bracket d)).2.1
  have hj := (stretch_spec water hp.le).1.1
  have hk : J water (contactP d) < 1 := by
    simpa only [J_base] using J_falls water (le_refl (1:ℝ)) hp.le hp
  refine ⟨(back_ok d).2,?_,hl,hr,(div_lt_iff₀ hj).mpr ?_,hs⟩
  · rw [trajectory,if_pos ht.2]
    exact upstream_position d ht le_rfl
  · simpa only [mul_one] using mul_lt_mul_of_neg_left hk
      (show deriv (sectionV u) X < 0 by linarith only [hs])

end Kasumi.Bath
end
#print axioms Kasumi.Bath.exact_quartic
#print axioms Kasumi.Bath.inside_packet
#print axioms Kasumi.Bath.thermal_curl
