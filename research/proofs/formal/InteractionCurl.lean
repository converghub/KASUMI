import InteractionLimit

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

theorem event_curl {σ : ℝ} (h : Presents P T ξ k r d t u σ w) (i : I) :
    curlAt (eventState P T ξ) i =ᶠ[approach (geometry P) (site ξ k.val) r d t u σ]
      curlAt (lifted P (site ξ k.val) w) i := by
  have ho : IsOpen {e | 0 < σ*(radialAt (geometry P) (site ξ k.val) r e-d.pos e.1.1)} :=
    isOpen_lt continuous_const (continuous_const.mul ((radius_cont (geometry P) _ _).sub
      ((wall_cont d).comp continuous_fst.fst)))
  exact (on_open_side ho h).mono fun _ he => curl_local he i

def branch (P : FlowData) (c : ℝ) (w : Fan.Field) (i : I) (e : Event) :=
  let t := e.1.1
  let x := offset (geometry P) c e
  (![0,-(w.base.vx t x*thin t),s i*w.ax t x] : V → ℝ)

theorem branch_curl (i : I) (e : Event)
    (hv : HasDerivAt (w.base.v e.1.1) (w.base.vx e.1.1 (offset (geometry P) c e))
      (offset (geometry P) c e))
    (ha : HasDerivAt (w.a e.1.1) (w.ax e.1.1 (offset (geometry P) c e))
      (offset (geometry P) c e)) :
    curlAt (lifted P c w) i e = branch P c w i e := by
  let F := lifted P c w
  let t := e.1.1
  let x := offset (geometry P) c e
  have h₁ : slopeAt F e i 1 2 = 0 :=
    (hasDerivAt_const (coord e 1) ((e.2.2+w.base.v t x)*thin t)).deriv
  have h₂ : slopeAt F e i 2 1 = 0 :=
    (hasDerivAt_const (coord e 2) (P.B+s i*w.a t x)).deriv
  have h₃ : slopeAt F e i 2 0 = 0 :=
    (hasDerivAt_const (coord e 2) (P.D+w.base.u t x)).deriv
  have h₄ : slopeAt F e i 1 0 = 0 :=
    (hasDerivAt_const (coord e 1) (P.D+w.base.u t x)).deriv
  have hd := (hasDerivAt_id' e.1.2).sub_const (c+P.D*t)
  have hv' := (((hv.comp_of_eq e.1.2 hd rfl).const_add e.2.2).mul_const (thin t)).deriv
  have ha' := (((ha.comp_of_eq e.1.2 hd rfl).const_mul (s i)).const_add P.B).deriv
  simp only [mul_one] at ha' hv'
  have h₅ : slopeAt F e i 0 2 = w.base.vx t x*thin t := hv'
  have h₆ : slopeAt F e i 0 1 = s i*w.ax t x := ha'
  change curlAt F i e = _
  simp only [curlAt,h₁,h₂,h₃,h₄,h₅,h₆,branch,sub_self,zero_sub,sub_zero,t,x]

theorem curl_limit (i : I) {σ : ℝ} (h : Presents P T ξ k r d t u σ w)
    (hv : ∀ᶠ e in 𝓝 (onSheet (geometry P) (site ξ k.val) r d t u),
      curlAt (lifted P (site ξ k.val) w) i e = branch P (site ξ k.val) w i e)
    (hc : ContinuousAt (branch P (site ξ k.val) w i)
      (onSheet (geometry P) (site ξ k.val) r d t u)) :
    Tendsto (curlAt (eventState P T ξ) i) (approach (geometry P) (site ξ k.val) r d t u σ)
      (𝓝 (![0,-(w.base.vx t (r*d.pos t)*thin t),s i*w.ax t (r*d.pos t)] : V → ℝ)) := by
  have hh : branch P (site ξ k.val) w i (onSheet (geometry P) (site ξ k.val) r d t u) =
      ![0,-(w.base.vx t (r*d.pos t)*thin t),s i*w.ax t (r*d.pos t)] := by
    simp only [branch,offset_sheet]
    rfl
  rw [←hh]
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [event_curl P T ξ k r d t u h i,hv.filter_mono nhdsWithin_le_nhds] with e he hp
  exact hp.symm.trans he.symm

end Kasumi.Interaction
#print axioms Kasumi.Interaction.event_curl
#print axioms Kasumi.Interaction.branch_curl
#print axioms Kasumi.Interaction.curl_limit
