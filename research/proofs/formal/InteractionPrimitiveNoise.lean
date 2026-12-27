import InteractionSharpMargin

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

/-- Three measured quantities and, separately, their error radii. -/
structure Readout where
  spinY : ℝ
  slipY : ℝ
  splitZ : ℝ

def trueData (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (e : Event) : Readout :=
  let q := eventState P T ξ e
  let ω := fun i => curlAt (eventState P T ξ) i e
  ⟨ω 1 1,(q 0).v 1-(q 1).v 1,ω 0 2-ω 1 2⟩

def unpackData (α t : ℝ) (m : Readout) : Channels :=
  (-m.spinY/(α*thin t),2*m.slipY*m.splitZ)

def accuracy (m v e : Readout) :=
  |m.spinY-v.spinY| ≤ e.spinY ∧ |m.slipY-v.slipY| ≤ e.slipY ∧
    |m.splitZ-v.splitZ| ≤ e.splitZ

def radii (α t : ℝ) (m e : Readout) : Channels :=
  (e.spinY / |α*thin t|,
    2*(|m.slipY| *e.splitZ + |m.splitZ| *e.slipY + e.slipY*e.splitZ))

variable {m v e : Readout} (α t : ℝ)
theorem product_error (h : accuracy m v e) :
    |2*m.slipY*m.splitZ-2*v.slipY*v.splitZ| ≤ (radii α t m e).2 := by
  let x := m.slipY-v.slipY
  let y := m.splitZ-v.splitZ
  have hx : |x| ≤ e.slipY := h.2.1
  have hy : |y| ≤ e.splitZ := h.2.2
  have h₁ := mul_le_mul_of_nonneg_left hy (abs_nonneg m.slipY)
  have h₂ := mul_le_mul_of_nonneg_left hx (abs_nonneg m.splitZ)
  have h₃ := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [show 2*m.slipY*m.splitZ-2*v.slipY*v.splitZ =
    2*((m.slipY*y+m.splitZ*x)-x*y) by dsimp [x,y];ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply (abs_sub _ _).trans
  apply add_le_add ((abs_add_le _ _).trans _) _
  · rw [abs_mul,abs_mul]
    exact add_le_add h₁ h₂
  rw [abs_mul]
  exact h₃

theorem curl_error (h : accuracy m v e) :
    |(unpackData α t m).1-(unpackData α t v).1| ≤ (radii α t m e).1 := by
  simp only [unpackData,radii,←sub_div,neg_sub_neg,abs_div,abs_sub_comm v.spinY]
  exact div_le_div_of_nonneg_right h.1 (abs_nonneg _)

theorem primitive_bound (h : accuracy m v e) (hs : Separated a (unpackData α t v)) :
    gap₁ (channels (unpackData α t m)) (channels (unpackData α t v)) ≤
      budget a (radii α t m e) :=
  sensor_bound hs (curl_error α t h) (product_error α t h)

theorem true_unpack (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (u : Cross) :
    unpackData P.α t (trueData P T ξ ((t,x),u)) = rawLine P T ξ t u x := by
  simp only [unpackData,trueData,rawLine,rawSensor,sensor]

theorem centered_error (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (u : Cross)
    (h : accuracy m (trueData P T ξ ((t,x),u)) e)
    (hs : Separated a (rawLine P T ξ t u x)) :
    gap₁ (channels (unpackData P.α t m)) (detector P T ξ ((t,x),u)) ≤
      budget a (radii P.α t m e) := by
  change gap₁ _ (channels (rawLine P T ξ t u x)) ≤ _
  rw [←true_unpack t P T ξ u] at hs ⊢
  exact primitive_bound P.α t h hs

end Kasumi.Interaction
#print axioms Kasumi.Interaction.product_error
#print axioms Kasumi.Interaction.curl_error
#print axioms Kasumi.Interaction.primitive_bound
#print axioms Kasumi.Interaction.true_unpack
#print axioms Kasumi.Interaction.centered_error
