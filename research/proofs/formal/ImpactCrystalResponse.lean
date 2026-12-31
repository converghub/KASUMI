import ImpactCrystalFirst
import ImpactCrystalLax

/-! A stronger experiment observes the entire first variation of all
seven material currents at the two traces, for every moving speed and
every direction of perturbation. The differential data include magnitudes
as well as characteristic speeds and polarizations. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

abbrev Response := X → ℝ → Vec → Vec → ℝ → Vec × Vec × ℝ

def response (A : Crystal) (ν v : Vec) (u : Caloric) (δ s : ℝ) : Response :=
  fun x L a b c =>
    let h := offset ν δ
    let w := (crystal A ν v δ).v x
    (fun i => deriv (fun t => kinematicCurrent L (vectorLine h a t)
        (vectorLine w b t) i) 0,
     fun i => deriv (fun t => dynamicCurrent A ν u L (vectorLine h a t)
        (vectorLine w b t) (s+t*c) i) 0,
     deriv (fun t => totalCurrent A ν u L (vectorLine h a t)
        (vectorLine w b t) (s+t*c)) 0)

variable (A : Crystal) {ν : Vec} (v : Vec) {d δ : ℝ}

theorem force_invariance (hn : dot ν ν = 1) (hd : 0 < d) (hδ : δ = 0 ∨ δ = d)
    (z y : ℝ) :
    materialForce A ν (modified A d z) (offset ν δ) (entropyAt A d z δ) =
      materialForce A ν (modified A d y) (offset ν δ) (entropyAt A d y δ) := by
  funext i
  rw [force_compressed A _ hn,force_compressed A _ hn,
    (trace_values A hd z hδ).2,(trace_values A hd y hδ).2]

theorem response_invariance (hn : dot ν ν = 1) (hd : 0 < d) (hδ : δ = 0 ∨ δ = d)
    (z y : ℝ) :
    response A ν v (modified A d z) δ (entropyAt A d z δ) =
      response A ν v (modified A d y) δ (entropyAt A d y δ) := by
  have hz := trace_gibbs A hd z hδ
  have hy := trace_gibbs A hd y hδ
  funext x L a b c
  let w := (crystal A ν v δ).v x
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    exact (dynamic_rate hn hz L w a b c i).deriv.trans
      (dynamic_rate hn hy L w a b c i).deriv.symm
  exact (total_rate hn hz L w a b c).deriv.trans (by
    rw [force_invariance A hn hd hδ z y]
    exact (total_rate hn hy L w a b c).deriv.symm)

def readings (A : Crystal) (ν v : Vec) (d : ℝ) (u : Caloric) (a b : ℝ) : Response × Response :=
  (response A ν v u 0 a,response A ν v u d b)

def experiment (A : Crystal) (ν v : Vec) (d z : ℝ) : Response × Response :=
  readings A ν v d (modified A d z) (specificEntropy A 0) (specificEntropy A d - z)

theorem experiment_invariance (hn : dot ν ν = 1) (hd : 0 < d) (z y : ℝ) :
    experiment A ν v d z = experiment A ν v d y := by
  have hl := response_invariance A v hn hd (Or.inl rfl) z y
  have hr := response_invariance A v hn hd (Or.inr rfl) z y
  rw [(entropy_ends A hd z).1,(entropy_ends A hd y).1] at hl
  rw [(entropy_ends A hd z).2,(entropy_ends A hd y).2] at hr
  exact Prod.ext hl hr

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.force_invariance
#print axioms Kasumi.Impact.CrystalStability.response_invariance
#print axioms Kasumi.Impact.CrystalStability.experiment_invariance
