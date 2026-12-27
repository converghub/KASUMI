import PressureWorkEncodedDirection

/-! Any positive per-step normalizations decode to ordinary CG. Recomputing the residual from the shared denominator is exact. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

open ExactCG
variable {M L : ℝ} (hM : 0 < M) (hL : 0 < L) (u : Vec E) (p : Vec V)

def initialCode (L : ℝ) : Encoded V :=
  ⟨0,L • residual g u p,L • residual g u p,1⟩

def rescaled (e : Encoded V) (M L : ℝ) :=
  e.den • (L • residual g u p) - M • A g e.x

theorem rebuild_residual (e : Encoded V) (M L a b : ℝ)
    (he : e.r=rescaled g u p e M L) :
    nextR g e M a=rescaled g u p (shifted g e M a b) M L := by
  simp only [nextR,he,rescaled,shifted,nextX,nextDen,map_smul,map_add,div_eq_mul_inv]
  module

theorem start_fit (L : ℝ) : fitCode (initialCode g u p L) :=
  ⟨one_pos,fun hn => dot_pos _ hn⟩

include hL
theorem start_code : decode p (initialCode g u p L) M L=
    run (dot V) (A g) (B g u) p 0 := by
  let e := initialCode g u p L
  have hd : (1/(L*e.den)) • e.r=residual g u p := by
    simp [e,initialCode,smul_smul,hL.ne']
  have hp : factorD e L • e.d=residual g u p := by
    change factorD e L • e.r=_
    by_cases hz : e.r=0
    · exact (by rw [hz,smul_zero,←hd,hz,smul_zero])
    have hn : 0 < normR e := dot_pos _ hz
    rw [factorD,show productRD e=normR e from rfl,
      show normR e/(L*e.den*normR e)=1/(L*e.den) by
        rw [show e.den=1 from rfl]; field_simp; ring]
    exact hd
  change decode p e M L=_
  rw [decode,hd,hp,show e.x=0 from rfl,smul_zero,add_zero]
  rfl

variable (a b : ℕ → Encoded V → ℝ)
  (ha : ∀ n e, 0 < a n e) (hb : ∀ n e, 0 < b n e)

def integerRun (M L : ℝ) : ℕ → Encoded V
  | 0 => initialCode g u p L
  | n+1 =>
    let e := integerRun M L n
    stepCode g e M (a n e) (b n e)

include hM ha hb
theorem decoded_run (n : ℕ) :
    let e := integerRun g u p a b M L n
    decode p e M L=run (dot V) (A g) (B g u) p n ∧ fitCode e ∧ e.r=rescaled g u p e M L := by
  induction n with
  | zero =>
    exact ⟨start_code g hL u p,start_fit ..,by simp [integerRun,initialCode,rescaled]⟩
  | succ n ih =>
    obtain ⟨he,hf,hr⟩ := ih
    let e := integerRun g u p a b M L n
    have hd : 0 < e.den := hf.1
    have hh := no_breakdown g (B g u) p n (net_mem g u)
    rw [←he] at hh
    simp only [integerRun,run,←he,stepCode,step]
    have heq := decode_zero (M:=M) hL p (integerRun g u p a b M L n) hd
    by_cases hz : e.r=0
    · rw [if_pos hz,if_pos (heq.mpr hz)]
      exact ⟨rfl,hf,hr⟩
    have hprod := hf.2 hz
    have hcurv : 0 < curvature g e M := decoded_curvature g hM p e
      (hh (fun h => hz ((decode_zero hL p e hd).mp h))).1
    rw [if_neg hz,if_neg (mt heq.mp hz)]
    exact ⟨decoded_next g hM hL (ha n e) (hb n e) p e hd hprod hcurv,
      advanced_fit g (ha n e) (hb n e) e hd hprod hcurv,
      rebuild_residual g u p e _ _ _ _ hr⟩

theorem integer_finite (n : ℕ) :
    Solves g u (decode p (integerRun g u p a b M L n) M L).x ↔ steps g u p ≤ n := by
  rw [(decoded_run g hM hL u p a b ha hb n).1]
  exact cg_iff ..

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.rebuild_residual
#print axioms Kasumi.PressureWork.start_fit
#print axioms Kasumi.PressureWork.start_code
#print axioms Kasumi.PressureWork.decoded_run
#print axioms Kasumi.PressureWork.integer_finite
