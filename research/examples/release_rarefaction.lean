import release_solution
import release_gas
import release_simple
import release_rays

/-! The gas shock and the water rarefaction are emitted at the same
time. The wave on the solid side continues in the original clock. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def offset (b : Branch) := contactU b - Real.sqrt 2*hi b
def gasShock (b : Branch) (g : ℝ) := reflected air 1 ((lo b)^4) 0 g
def gasContact (b : Branch) (g : ℝ) := contact air water ((lo b)^4) (surfaceU b) g
def gasWaves (b : Branch) (g : ℝ) := [gasShock b g,gasContact b g]
def solidWaves (b : Branch) := interface b :: retreat b :: tailWaves b

def fanPair (b : Branch) (g : ℝ) (w : Mix) (z : Probe) :=
  rayPair (densitySlope w (offset b)) soundRay g (lo b) (hi b) z
def fanRate (b : Branch) (g : ℝ) (w : Mix) (z : Probe) :=
  rayRate (fluxSlope w (offset b)) soundRay g (lo b) (hi b) z

theorem gas_valid (b : Branch) (g : ℝ) :
    (∀ f ∈ gasWaves b g, Fits f) ∧ 0 < (gasShock b g).heat ∧ (gasShock b g).d < 0 := by
  have hp : 1 < lo b^4 := one_lt_pow₀ (lo_spec b).1.1 (by norm_num)
  have hs := (rankine_hugoniot air le_rfl hp).1
  have hc : 4*air.mu ≤ 3 := by norm_num [air]
  simp only [gasWaves,List.forall_mem_cons]
  exact ⟨⟨reflected_fit air hc le_rfl hp _ _,contact_fit ..,by simp⟩,
    mul_pos hs (dissipates air hc le_rfl hp),neg_neg_of_pos hs⟩

theorem solid_valid (b : Branch) : ∀ f ∈ solidWaves b, Fits f :=
  fun f h => compatible b 0 f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

theorem endpoints (b : Branch) (g : ℝ) :
    (gasShock b g).r = (gasContact b g).l ∧
    (gasContact b g).r = fluid (offset b) (lo b) ∧
    fluid (offset b) (hi b) = (back b).r := by
  have hm := (lo_spec b).2
  unfold matchGas rhs at hm
  refine ⟨by simp [gasShock,gasContact,contact,reflected,surfaceU],?_,?_⟩
  · simp only [gasContact,contact,fluid,offset,surfaceU,Trace.mk.injEq]
    exact ⟨trivial,trivial,by linarith only [hm]⟩
  · rw [(seams b).1]
    simp [fluid,offset,(hi_spec b).2,interface,contact]

theorem connected_after (b : Branch) (g : ℝ) :
    joined gasState (fluid (offset b) (lo b)) (gasWaves b g) ∧
      joined (fluid (offset b) (hi b)) far (solidWaves b) := by
  obtain ⟨ha,hb,hc⟩ := endpoints b g
  rw [hc]
  exact ⟨⟨rfl,ha,hb⟩,(connected b g).2.2⟩

theorem fan_bound (b : Branch) {r : ℝ} (hr : r ∈ Icc (lo b) (hi b)) :
    0 < soundRay r ∧ soundRay r < 1 := by
  have hp : 0 < r := (zero_lt_one.trans (lo_spec b).1.1).trans_le hr.1
  have hh := hi_spec b
  have hu : hi b < 1.1 := by
    apply lt_of_not_ge
    intro h
    have he : contactP b < 1.3 := (post (bracket b)).2.2
    linarith only [he,hh.2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.1) h 4]
  unfold soundRay
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  exact (pow_le_pow_left₀ hp.le (hr.2.trans hu.le) 3).trans_lt
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

theorem fan_law (b : Branch) (g : ℝ) (w : Mix) (z : Probe) {s : ℝ} (hs : 0 ≤ s) :
    (∫ τ in (0:ℝ)..s, fanRate b g w z τ) = fanPair b g w z s - fanPair b g w z 0 := by
  have hp : ∀ r ∈ Icc (lo b) (hi b), 0 < r :=
    fun _ hr => (zero_lt_one.trans (lo_spec b).1.1).trans_le hr.1
  apply ray_balance (lo_spec b).1.2.le hs
  · intro r hr
    have := hp r hr
    apply ContinuousAt.continuousWithinAt
    unfold densitySlope
    fun_prop (disch := positivity)
  · exact (show Continuous (fluxSlope w (offset b)) by unfold fluxSlope; fun_prop).continuousOn
  · exact (show Continuous soundRay by unfold soundRay; fun_prop).continuousOn
  · exact fun r hr => speeds_match w _ (hp r hr)

theorem fan_start (b : Branch) (g : ℝ) (w : Mix) (z : Probe) :
    fanPair b g w z 0 =
      (value w (back b).r - value w (gasContact b g).r) * ∫ y in g..z.upper, z.φ y := by
  simp only [fanPair,rayPair,mul_zero,add_zero,intervalIntegral.integral_mul_const]
  rw [density_change w _ (lo_spec b).1.1 (lo_spec b).1.2.le,
    (endpoints b g).2.2,(endpoints b g).2.1]

theorem fan_profile (b : Branch) (w : Mix) {r : ℝ} (hr : r ∈ Icc (lo b) (hi b)) :
    value w (fluid (offset b) (lo b)) + (∫ k in lo b..r, densitySlope w (offset b) k)
      = value w (fluid (offset b) r) ∧
    flux w (fluid (offset b) (lo b)) + (∫ k in lo b..r, fluxSlope w (offset b) k)
      = flux w (fluid (offset b) r) := by
  rw [density_change w _ (lo_spec b).1.1 hr.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ => flux_gradient w (offset b) k)
      ((show Continuous (fluxSlope w (offset b)) by unfold fluxSlope; fun_prop).intervalIntegrable _ _)]
  constructor <;> ring

end Kasumi.Release
end
#print axioms Kasumi.Release.gas_valid
#print axioms Kasumi.Release.solid_valid
#print axioms Kasumi.Release.endpoints
#print axioms Kasumi.Release.connected_after
#print axioms Kasumi.Release.fan_bound
#print axioms Kasumi.Release.fan_law
#print axioms Kasumi.Release.fan_start
#print axioms Kasumi.Release.fan_profile
