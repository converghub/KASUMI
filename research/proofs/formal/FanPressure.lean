import FanRead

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
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (i : I)
theorem scaled_section (w : Field) (P : ℝ → ℝ) (l u : ℝ) (ht : 0 ≤ t) :
    sectionOf D B z r t (pressureGauge t i P) w l u =
      Buried.sectionOf D (fun _ => z) 0 t r (Buried.pressureGauge i P) w.base l u := by
  refine integral_congr fun x _ => ?_
  simp only [pressureGauge,Buried.pressureGauge,value,Buried.value,state,Buried.state,pressure]
  have hh : span t*(j i*(w.base.p*thin t))=j i*w.base.p := by
    linear_combination j i*w.base.p*span_reciprocal ht
  rw [hh,←mul_assoc,span_reciprocal ht,one_mul]

theorem pressure_cell (P : ℝ → ℝ) (ht : 0 ≤ t) :
    cell h D B z α t (pressureGauge t i P) =
      Buried.cell h D (fun _ => z) 0 α t (Buried.pressureGauge i P) := by
  simp only [cell,interiorHalf,edgeHalf,scaled_section D B z _ i _ _ _ _ ht]
  rfl

theorem pressure_read (P : ℝ → ℝ) (ht : 0 ≤ t) :
    cell h D B z α t (pressureGauge t i P) =
      4*P (j i)+2*(P (j i*p)-P (j i))*core a p t := by
  rw [pressure_cell _ _ _ _ _ _ _ ht,Buried.pressure_read]

theorem scan_same (T : Train a) (n : ℕ) (ht : 0 ≤ t) :
    scan D B z α T t n = Buried.scan D (fun _ => z) 0 α T t n := by
  unfold scan read Buried.scan Buried.read
  congr 1
  funext p h
  exact pressure_cell h D B z α 0 _ ht

theorem stored (ht : 0 ≤ t) :
    energyStore h D B z α L hL i t = 4*(j i+span t*L i)+2*j i*(p+3)*lag a t := by
  have he : (fun Q : I → State V => FrontHeat.U (g L hL i) (Q i)) =
      pressureGauge t i (fun x => x+span t*L i) := by
    funext q
    norm_num [FrontHeat.U,g,pressureGauge]
    linear_combination -((q i).p+L i)*span_reciprocal ht
  rw [energyStore,he,pressure_read _ _ _ _ _ _ _ ht]
  linear_combination 2*j i*(Buried.inside h t).2

theorem storage (ht : 0 ≤ t) :
    internal h D B z α L hL t=16+4*span t*(∑ i,L i)+8*(p+3)*lag a t := by
  simp only [internal,stored _ _ _ _ _ _ _ _ ht]
  simp [Fin.sum_univ_three,j]
  ring

theorem increment (ht : 0 ≤ t) :
    internal h D B z α L hL t-internal h D B z α L hL 0=
      4*t*(p+3)+4*t*(∑ i,L i) := by
  rw [storage _ _ _ _ _ _ _ ht,storage _ _ _ _ _ _ _ le_rfl,span,span,lag,lag]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.scaled_section
#print axioms Kasumi.Fan.pressure_cell
#print axioms Kasumi.Fan.pressure_read
#print axioms Kasumi.Fan.scan_same
#print axioms Kasumi.Fan.stored
#print axioms Kasumi.Fan.storage
#print axioms Kasumi.Fan.increment
