import FanPairBox

/-! For aggregate absolute error ε, the exact joint minimax radius is the smaller of the data-limited slope times ε and the prior-only radius. Two trains of identical tiles supply the matching lower bound. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open Buried (Gauge Train testSum measured transform)

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

variable (T : Train a) (σ : Policy)

open BuriedFV (Components Within closeSum)
variable {N n : ℕ} {K ε u : ℝ} (hs : Schedule a 0 H)

variable (hu : u ∈ Icc (0:ℝ) (window a)) (ha : α ≠ 0)

open BuriedFV (copies copied_sum lower_admits upper_admits)

def budgeted (a : Range) (α : ℝ) (L : I → ℝ) (σ : Policy) (H : List ℝ)
    (N : ℕ) (u ε : ℝ) (v : Channels) :=
  estimate a α L σ H N u (if ε ≤ priorRange a N u then v else priorPair a N u)
def risk (a : Range) (N : ℕ) (u t ε : ℝ) := shockSlope a u t*min ε (priorRange a N u)
def robust (a : Range) (σ : Policy) (H : List ℝ) (N : ℕ) (u ε K : ℝ)
    (E : Channels → Components) :=
  ∀ T : Train a, T.points.length=N → ∀ v, gap₁ v (signals D B z α T u) ≤ ε →
    Within K (actual D B z α L hL T σ H) (E v)

theorem looser {e : ℝ} {x y : Components} (h : Within e x y) (hk : e ≤ K) :
    Within K x y :=
  ⟨h.work.trans hk,h.shock.trans hk,h.friction.trans hk,h.space.trans hk,
    h.time.trans hk,h.iterate.trans hk⟩

theorem repeat_space (N : ℕ) (ht : 0 ≤ t) {p : ℝ} (h : Admits a p) :
    spatialError D B z α L hL (BuriedFV.replicate N h) t =
      N*multiplier a α*(thin t-1)-4*t*(N*p+3*N) := by
  rw [spatial_error _ _ _ _ _ _ _ ht,scaled,Buried.powers,copied_sum,copies,pow_one]

theorem radius_value (a : Range) (N : ℕ) (hu : 0 ≤ u) (ht : 0 ≤ t) (ε : ℝ) :
    risk a N u t ε=min (shockSlope a u t*ε) (2*t*N*(a.hi-a.lo)) := by
  have hp := Buried.lag_pos a hu
  rw [risk,mul_min_of_nonneg _ _ (show 0 ≤ shockSlope a u t from div_nonneg ht hp.le)]
  congr 1
  unfold shockSlope priorRange
  field_simp
  ring

include hs hu ha
theorem risk_upper (N : ℕ) (ε : ℝ) :
    robust D B z α L hL a σ H N u ε (risk a N u H.sum ε) (budgeted a α L σ H N u ε) := by
  intro S hS v hv
  subst N
  rw [risk,budgeted]
  split
  · rename_i he
    rw [min_eq_left he]
    exact pair_bound D B z α L hL S σ hs hu ha hv
  rename_i he
  rw [min_eq_right (le_of_not_ge he)]
  apply pair_bound D B z α L hL S σ hs hu ha
  rw [signals_exact hu D B z α ha S]
  exact box_distance S hu.1

variable (hN : 0 < N) (he : 0 ≤ ε)
include hN he
theorem risk_lower {E : Channels → Components} (hr : robust D B z α L hL a σ H N u ε K E) :
    risk a N u H.sum ε ≤ K := by
  let w := min ε (priorRange a N u)
  let c := 2*lag a u*N
  have hc : 0 < c := by have := Buried.lag_pos a hu.1;unfold c;positivity
  have hw : 0 ≤ w := le_min he (mul_nonneg hc.le (sub_nonneg.mpr a.valid))
  let p := a.lo+w/c
  have hp : Admits a p := by
    have he' : w/c ≤ a.hi-a.lo :=
      (div_le_iff₀ hc).mpr ((min_le_right ε (priorRange a N u)).trans_eq (mul_comm c _))
    exact ⟨le_add_of_nonneg_right (div_nonneg hw hc.le),by unfold p;linarith only [he']⟩
  let v := homogeneous a N u a.lo
  let y := homogeneous a N u p
  let x := midPair v y
  have hd : c*(p-a.lo)=w := by
    rw [show p-a.lo=w/c by unfold p;ring,mul_div_cancel₀ _ hc.ne']
  have hl := lower_admits a
  have hg : gap₁ v y/2=w := by
    unfold v y
    rw [pair_gap N hl hp hp.1 hu.1]
    unfold c at hd
    linear_combination hd
  have h₁ := hr _ (copies N hl) x (by
    rw [copies_read D B z α hu ha N hl]
    exact (midpoint_distance v y).1.le.trans (hg.le.trans (min_le_left _ _)))
  have h₂ := hr _ (copies N hp) x (by
    rw [copies_read D B z α hu ha N hp]
    exact (midpoint_distance v y).2.le.trans (hg.le.trans (min_le_left _ _)))
  have h₃ := (abs_le.mp h₁.space).2
  have h₄ := (abs_le.mp h₂.space).1
  simp only [actual,repeat_space D B z α L hL N (end_time hs).1] at h₃ h₄
  have hv : shockSlope a u H.sum*w=2*H.sum*N*(p-a.lo) := by
    rw [←hd,shockSlope]
    have hh := Buried.lag_pos a hu.1
    unfold c
    field_simp
    ring
  change shockSlope a u H.sum*w ≤ K
  linarith only [hv,h₃,h₄]

theorem pair_minimax (K : ℝ) :
    (∃ E, robust D B z α L hL a σ H N u ε K E) ↔
      min (shockSlope a u H.sum*ε) (2*H.sum*N*(a.hi-a.lo)) ≤ K := by
  rw [←radius_value a N hu.1 (end_time hs).1]
  exact ⟨fun ⟨_,hr⟩ => risk_lower D B z α L hL σ hs hu ha hN he hr,
    fun hh => ⟨budgeted a α L σ H N u ε,fun T hT v hv =>
      looser (risk_upper D B z α L hL σ hs hu ha N ε T hT v hv) hh⟩⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.looser
#print axioms Kasumi.Fan.repeat_space
#print axioms Kasumi.Fan.radius_value
#print axioms Kasumi.Fan.risk_upper
#print axioms Kasumi.Fan.risk_lower
#print axioms Kasumi.Fan.pair_minimax
