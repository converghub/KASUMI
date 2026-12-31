import ImpactLensExactMach
import ImpactLensExactShared
import ImpactLensExactSharp

/-! Public entry point. At width budget three the displayed rational decoder has exact joint gain five thirds. Additional certificates cover solver histories beyond the implicit stopping condition. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def broadRows : Fin 5 → Fin 5 → ℚ :=
  ![![4,-1,0,0,0],
    ![-686936/7237917,0,932024/380943,-98536/42327,-19096/804213],
    ![-8048000/7237917,0,-515500/380943,54500/42327,947000/804213],
    ![-6328000/6476031,0,-1074500/6476031,1550500/719559,-728000/719559],
    ![48560441/41014863,1,-2002136/2158677,-267296/239853,-647456/4557207]]

theorem broad_inverse : ∀ i j, decodeRows (geometry broad) 3 i j = broadRows i j := by
  decide +kernel

theorem broad_costs : ∀ i, massCost (geometry broad) 3 i =
    ![5,1864048/380943,3965000/804213,3101000/719559,179150608/41014863] i := by
  decide +kernel

theorem broad_exact (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    let y := readings broad_legal (by norm_num : (0:ℝ) < 3) r f c v T a b
    liftHeat T N (w N) (fun i => (∑ j, (broadRows i j:ℝ)*y j)/3) =
      solveBook r f c v T a b N w := by
  intro y
  rw [←exact_eight broad_legal f v (by norm_num : (0:ℝ) < 3) hD hb hT ht hn hw]
  have he (i j) : (broadRows i j:ℝ) = decodeRows (embed (geometry broad)) 3 i j := by
    rw [←broad_inverse,cast_rows,Rat.cast_ofNat]
  simp only [he]
  rfl

theorem broad_common (hr : InteriorRun r c T) (hb : Band c a b)
    (hT : 1 ≤ T*(2+T)) (hp' : 3 ≤ p) : common broad_legal hp r f v T hb := by
  have hk : worst T = 1 := by
    rw [←worst_exact hr.start]
    exact all_contractive hr.start hT Nat.one_pos ((deadStop_valid 1).2 1 le_rfl)
  apply common_upper broad_legal f v hp hr hb
  rw [aperture,hk,div_one,add_sub_cancel_right]
  exact broad_width hp'

theorem shared_example : sharedDesign 3 (7/20) 8 = some 10 := by
  rw [sharedDesign,if_pos (by norm_num),selected]
  decide +kernel

theorem shared_optimal (hr : InteriorRun r c (7/20)) (hb : Band c a b) :
    ∃ j : legal (trial 10), ∃ hq : 0 < (3:ℝ), common j hq r f v (7/20) hb := by
  have hr' : InteriorRun r c ((7/20:ℚ):ℝ) := by simpa using hr
  simpa using certified f v shared_example hr' hb

theorem shared_mach {ρ γ A M L : ℝ} (g : StiffPhase.EOS) (hρ : 0 < ρ)
    (hγ : 1 < γ) (hA : 0 < A) (hM : 0 ≤ M) (hL : 1 < L) (ω : ℝ) :
    ∃ (d : Rail.Drive) (c : Arc) (v : Vec) (f : Profile),
      let R := Rail.build d ⟨γ,L,hγ,hL⟩ 0 g hρ
      c.R = A ∧ witnessed R f c v (7/20) M L ω ∧
      ∃ j : legal (trial 10), ∃ hp : 0 < (3:ℝ),
        ∀ a b, ∀ hb : Band c a b, separated j hp R f c v (7/20) a b ∧
          common j hp R f v (7/20) hb := by
  obtain ⟨d,c,v,f,ha,_,_,_,hh⟩ := arbitrary_mach g hρ hγ hA hM hL ω
    (by norm_num : (0:ℝ) < 7/20)
  obtain ⟨_,_,_,j,hj⟩ := accepted_width shared_example
  have hf : (clearance (trial 10) : ℝ) ≤ aperture 3 (worst (7/20)) := by simpa using hj
  have ht : (0:ℝ) < 3 := by norm_num
  exact ⟨d,c,v,f,ha,hh,j,ht,fun _ _ hb =>
    ⟨closed_recovery j f v ht hh.1 hb,common_upper j f v ht hh.1 hb hf⟩⟩

/-- Resolving the solver gain matters at the shared example. Even the
    best estimator using only the broad layout misses the target. -/
theorem broad_gap : 5/3 < price broad 3 (penalty (7/20) 1 (deadStop 1)) := by
  have ht : (0:ℝ) < 7/20 := by norm_num
  have hc : charged broad 3 = (1864048/380943)/3 := by
    rw [charged,←nonshock _ (by decide : (1:Fin 5) ≠ 0) 3]
    have he : massCost (geometry broad) 3 1 = 1864048/380943 := broad_costs 1
    have hr := cast_cost (geometry broad) 3 1
    rw [he] at hr
    push_cast at hr
    rw [←hr]
  have hx : (33/40:ℝ) ≤ Real.exp (-(7/40)) := by linarith [Real.add_one_le_exp (-(7/40))]
  have hv : (33/40:ℝ)^2 ≤ Relax.decay 1 0 (7/20) := by
    rw [Relax.decay,one_mul,show (0:ℝ)-7/20 = -(7/40) + -(7/40) by norm_num,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by norm_num) hx 2
  have hu : dissipated (7/20) ≤ 1-((33/40:ℝ)^2)^2 :=
    sub_le_sub_left (pow_le_pow_left₀ (by norm_num) hv 2) _
  rw [price,hc,worst_exact ht,worst]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num))
  rw [div_mul_eq_mul_div,lt_div_iff₀ (dissipated_pos ht)]
  linarith only [hu]

theorem broad_failure (hr : InteriorRun r c (7/20)) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioc (0:ℝ) δ, ¬ ∃ F,
      boxRisk broad_legal (by norm_num : (0:ℝ) < 3) r f c v (7/20) a b 1 deadStop
        (fun _ => ε) F (fun _ => 5/3*ε) := by
  obtain ⟨δ,hδ,hd⟩ := sharp_price broad_legal f v (by norm_num : (0:ℝ) < 3) hr hb
  refine ⟨δ,hδ,fun ε he hF => ?_⟩
  exact (not_le.mpr (mul_lt_mul_of_pos_right broad_gap he.1))
    ((hd ε ⟨he.1.le,he.2⟩ 1 deadStop Nat.one_pos (deadStop_valid 1) _).mp hF)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_inverse
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_costs
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_common
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shared_example
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shared_optimal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shared_mach
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_gap
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_failure
