import FanMoment

/-! Each probe depends on a tile only through an affine function of its pressure. This includes total energy for every phase as well as every independent continuous test of normal or expanding tangential velocity. -/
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

variable (v : Probe) (i : I)
def model (a : Range) (p t : ℝ) :=
  Buried.base D (fun _ => z) 0 α i (basis v B t) v.normal (intercept v t) a t-
    2*lag a t*(p-1)*j i*Buried.curvature v.normal D + 2*v.press*j i*(p+3)*lag a t+
    2*evenWeight v i*second a p t+2*j i*defect v i z t

theorem model_affine (a : Range) (p t : ℝ) :
    model D B z α v i a p t =
      (model D B z α v i a 1 t-model D B z α v i a 0 t)*p+model D B z α v i a 0 t := by
  unfold model second pressureVolume
  ring

include ht
theorem probe_read :
    cell h D B z α t (probe v i) =
      Buried.cell h D (fun _ => z) 0 α t (compare v i B t)
        +2*evenWeight v i*second a p t+2*j i*defect v i z t := by
  have h₁ := half_measure h ht D B z α 1 (by norm_num) v i
  have h₂ := half_measure h ht D B z α (-1) (by norm_num) v i
  rw [actual_second h ht α 1 (by norm_num)] at h₁
  rw [actual_second h ht α (-1) (by norm_num),opposite] at h₂
  rw [cell,Buried.cell]
  linear_combination h₁+h₂

theorem observe : cell h D B z α t (probe v i) = model D B z α v i a p t := by
  rw [probe_read h ht,compare,Buried.observe _ _ _ _ _ _ _ _ _ (basis_ct v B t),model,
      Buried.linear_pressure h i (intercept v t) t (w:=v.press) (by intro x; simp [intercept])]

omit ht in
theorem read_matches {S T : Train a} {n : ℕ} (hm : Buried.Matches n S T)
    (hn : 1 ≤ n) (ht : t ∈ Icc (0:ℝ) (window a)) :
    read D B z α S t (probe v i) = read D B z α T t (probe v i) := by
  exact Buried.match_affine hm hn _ _ _ fun p hp =>
    (observe hp ht D B z α v i).trans (model_affine D B z α v i a p t)

def totalProbe (L : I → ℝ) (i : I) : Probe :=
  ⟨fun x => x^2/2,fun x => x^2/2,0,1/2,1,L i,by fun_prop,by fun_prop⟩

omit ht in
theorem total_probe :
    (fun q : I → State V => FrontHeat.E (g L hL i) (q i))=probe (totalProbe L i) i := by
  funext q
  norm_num [FrontHeat.E,FrontHeat.U,g,probe,totalProbe,Fin.sum_univ_three]
  ring

omit ht in
theorem base_probes :
    (fun q : I → State V => (q i).ρ) =
      probe ⟨fun _ => 0,fun _ => 1,0,0,0,0,continuous_const,continuous_const⟩ i ∧
    (∀ k : V, ∃ v : Probe, (fun q : I → State V => (q i).ρ*(q i).v k) = probe v i) ∧
    (fun q : I → State V => FrontHeat.U (g L hL i) (q i)) =
      probe ⟨fun _ => 0,fun _ => 0,0,0,1,L i,continuous_const,continuous_const⟩ i := by
  refine ⟨by ext; simp [probe],?_,?_⟩
  · intro k
    fin_cases k
    · exact ⟨⟨fun _ => 0,id,0,0,0,0,continuous_const,continuous_id⟩,by funext q; simp [probe,mul_comm]⟩
    · exact ⟨⟨fun _ => 0,fun _ => 0,1,0,0,0,continuous_const,continuous_const⟩,
        by funext q; simp [probe,mul_comm]⟩
    exact ⟨⟨id,fun _ => 0,0,0,0,0,continuous_id,continuous_const⟩,by funext q; simp [probe,mul_comm]⟩
  funext q
  norm_num [probe,FrontHeat.U,g]

end Kasumi.Fan
#print axioms Kasumi.Fan.model_affine
#print axioms Kasumi.Fan.probe_read
#print axioms Kasumi.Fan.observe
#print axioms Kasumi.Fan.read_matches
#print axioms Kasumi.Fan.total_probe
#print axioms Kasumi.Fan.base_probes
