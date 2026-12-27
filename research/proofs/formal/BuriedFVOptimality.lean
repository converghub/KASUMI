import BuriedFVMinimax

/-! Sharp joint max-norm minimax risk and a finite-degree correction within a prescribed tolerance. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

structure Within (ε : ℝ) (q r : Components) : Prop where
  work : |q.compression-r.compression| ≤ ε
  shock : |q.shock-r.shock| ≤ ε
  friction : |q.friction-r.friction| ≤ ε
  space : |q.space-r.space| ≤ ε
  time : |q.time-r.time| ≤ ε
  iterate : |q.iterate-r.iterate| ≤ ε

def floorRisk (a : Range) (N : ℕ) (t : ℝ) := N*(2*t*(a.hi-a.lo))

theorem prior_max {e ε : ℝ} {q r : Components} {N : ℕ} (ht : 0 ≤ H.sum)
    (he : 0 ≤ e) (hh : PriorRadius a H N e q r)
    (hε : floorRisk a N H.sum + e ≤ ε) : Within ε q r := by
  obtain ⟨hg,hs,hw⟩ := physical_order (lower_admits a) (upper_admits a) a.valid ht
  have ha : 0 ≤ radEnds a actual H.sum := div_nonneg (sub_nonneg.mpr hg) (by norm_num)
  have hb : 0 ≤ radEnds a shockHeat H.sum := div_nonneg (sub_nonneg.mpr hs) (by norm_num)
  have hc : 0 ≤ radEnds a workHeat H.sum := div_nonneg (sub_nonneg.mpr hw) (by norm_num)
  have hf := (rad_sum a H.sum).1
  rw [floorRisk,←(rad_sum a H.sum).2] at hε
  have hp : e ≤ ε := le_trans (le_add_of_nonneg_left (by positivity)) hε
  have hr : N*radEnds a actual H.sum ≤ ε := (le_add_of_nonneg_right he).trans hε
  exact ⟨hh.work.trans ((mul_le_mul_of_nonneg_left (by linarith only [hf,hb])
    (Nat.cast_nonneg _)).trans hr),
    hh.shock.trans ((mul_le_mul_of_nonneg_left (by linarith only [hf,hc])
    (Nat.cast_nonneg _)).trans hr),by rw [hh.friction,sub_self,abs_zero]; exact he.trans hp,
    hh.space.trans hε,hh.time.trans hp,by rw [hh.iterate,sub_self,abs_zero]; exact he.trans hp⟩

def ideal (a : Range) (N : ℕ) (H : List ℝ) : Components :=
  {prior 0 a N H with
   space := N*(changeExact a H.sum-avgEnds a actual H.sum)
   time := N*timeError a H}

variable (w : Schedule a H)
include w
theorem ideal_radius :
    PriorRadius a H T.points.length 0 (exactTerms D α L hL b y T H)
      (ideal a T.points.length H) := by
  have he := prior_certificate D α L hL b y T w 0
  have hn := (physical_prior D α L hL b y T (allowed_time w)).1
  refine ⟨he.work,he.shock,he.friction,?_,by simp [ideal,exactTerms],he.iterate,?_,?_⟩
  · simp only [exactTerms,ideal,trainSpace,add_zero]
    rw [mul_sub,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hn
  · simp only [exactTerms,ideal,trainSpace,add_sub_add_right_eq_sub]
    rw [mul_sub,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hn
  rw [exact_closure D α L hL b y T w]
  simp only [closeSum,ideal,prior,timeError,iterError,avgEnds,workHeat,actual,shockHeat]
  ring

theorem joint_minimax (N : ℕ) (ε : ℝ) :
    (∃ est : Data a → Components, ∀ S : Train a, S.points.length=N →
      Within ε (exactTerms D α L hL b y S H) (est (observation D α L hL b S))) ↔
      floorRisk a N H.sum ≤ ε := by
  constructor
  · rintro ⟨est,h⟩
    have hh := (spatial_minimax D α L hL b N (fun X => (est X).space) ε w).mp
      (fun S hs => (h S hs).space)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  intro h
  refine ⟨fun _ => ideal a N H,fun S hs => ?_⟩
  subst N
  exact prior_max (allowed_time w).1 le_rfl (ideal_radius D α L hL b y S w)
    (by rwa [add_zero])

theorem near_optimal {η : ℝ} (hη : 0 < η) :
    Within (floorRisk a T.points.length H.sum + η/2)
      (exactTerms D α L hL b y T H)
      (prior (degree a T.points.length η) a T.points.length H) :=
  prior_max (allowed_time w).1 (mul_nonneg (Nat.cast_nonneg _)
    ((abs_nonneg _).trans (center_bound w _)))
    (prior_certificate D α L hL b y T w _) (add_le_add le_rfl (train_precision w _ hη).le)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.prior_max
#print axioms Kasumi.BuriedFV.ideal_radius
#print axioms Kasumi.BuriedFV.joint_minimax
#print axioms Kasumi.BuriedFV.near_optimal
