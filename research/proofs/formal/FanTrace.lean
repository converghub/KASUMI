import FanFront

/-! Trace matching uses the material clock at the shock. Mass flux, entropy flux, heat, reversible work and relative normal Mach number are evaluated in the laboratory frame. -/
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
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open Buried (inward wave)
def before := value D B z (inlet h α r) t (r*core a p t)
def after := value D B z (middle h α r) t (r*core a p t)
def commonZ := (z+(Buried.middle h α).v t (r*core a p t))*thin t
def commonY (a : Range) (p t r : ℝ) := r*√(cold a p (preT p) t)

theorem same_before (i : I) :
    before (t:=t) h D B z α r i =
      pre h D r B (commonZ (t:=t) h z α r) (commonY a p t r) t i := by
  unfold before value commonZ
  simp only [pressure,density,inlet,still,lift,Buried.shear_match]
  simp only [pre,Buried.inlet,Buried.quiet,commonY,sub_eq_add_neg]

include hr
theorem same_after (i : I) :
    after (t:=t) h D B z α r i =
      post h D B (commonZ (t:=t) h z α r) (commonY a p t r) t i := by
  have hs : r*(r*core a p t)=core a p t := by rw [←mul_assoc,←sq,hr,one_mul]
  simp only [after,value,pressure,density,middle,lift,commonZ,hs,amplitude_match h]
  simp only [post,Buried.middle,Buried.quiet,commonY,add_zero]

omit hr
structure Through (G : I → StiffPhase.EOS) (n : V → ℝ) (v P t : ℝ)
    (l q : I → State V) : Prop where
  front : ∀ i, FrontHeat.Admissible (G i) n v (l i) (q i)
  pressure : ∀ i, (l i).p < (q i).p
  mass : ∀ i, NormalTrace.j n v (l i) = j i*(P-1)*thin t
  entropy : ∀ i, FrontHeat.entropyFlux (G i) n v (l i) < FrontHeat.entropyFlux (G i) n v (q i)
  heat : ∀ i, FrontHeat.shockBoth (G i) n v (l i) (q i) = j i*rate P*thin t/2
  work : ∀ i, FrontHeat.revBoth (G i) n v (l i) (q i) =
    j i*(P+1)*thin t/2-(G i).pInf-j i*rate P*thin t/2
  tangential : ∀ i, (l i).v 1=(q i).v 1 ∧ (l i).v 2=(q i).v 2

include hr
theorem through (t : ℝ) : Through (g L hL) (inward r) (wave D r p) p t
    (before (t:=t) h D B z α r) (after (t:=t) h D B z α r) := by
  constructor <;> intro i <;> simp only [same_before,same_after h D B z α r hr]
  · exact front_ok h D r _ _ _ t hr L hL i
  · exact pressure_rise ..
  · exact arriving h D r _ _ _ t hr i
  · exact sub_pos.mp ((FrontHeat.strict_iff (front_ok h D r _ _ _ t hr L hL i)).2.mpr
      (pressure_rise ..))
  · exact heat_through h D r _ _ _ t hr L hL i
  · exact work_through h D r _ _ _ t hr L hL i
  exact ⟨rfl,rfl⟩

theorem normal_mach (t : ℝ) (i : I) :
    let q := before (t:=t) h D B z α r i
    (NormalTrace.u (inward r) q-wave D r p)^2 * q.ρ/(2*q.p)=(3*p+1)/4 := by
  rw [same_before]
  dsimp only
  rw [ahead h D r _ _ _ t hr,←Buried.normal_mach_sq h]
  simp only [pre,state]
  have hj := SlipShock.j_pos i
  have hh := thin_pos t
  field_simp
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.same_before
#print axioms Kasumi.Fan.same_after
#print axioms Kasumi.Fan.through
#print axioms Kasumi.Fan.normal_mach
