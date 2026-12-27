import FanIntegrate

/-! Laboratory-frame heat through both compressive fronts and simultaneous dissipation in every open layer. Compression contains both the reversible part at the fronts and the smooth three-dimensional pressure work. -/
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

def frictionAt (t : ℝ) := volume h D B z α r t MovingPatch.drag
def workAt (t : ℝ) := face h D B z α r L hL FrontHeat.revBoth t+
  volume h D B z α r t (MovingPatch.work (g L hL) (frame (planar D)))
def shockAt (t : ℝ) := face h D B z α r L hL FrontHeat.shockBoth t

def drag (t : ℝ) := whole t (fun r => frictionAt h D B z α r)
def work (t : ℝ) := whole t (fun r => workAt h D B z α r L hL)
def shock (t : ℝ) := whole t (fun r => shockAt h D B z α r L hL)

def friction (a : Range) (p t : ℝ) := integrated (4*(p+7)) (8*excess a p) t

theorem compression_rate (hr : r^2=1) (ht : t ∈ Icc (0:ℝ) (window a)) :
    workAt h D B z α r L hL t = 2*((∑ i,L i)-4-rate p)-4*excess a p*thin t := by
  rw [workAt,rev_area h D B z α r hr L hL ht.1,work_area h ht]
  have h₁ := pressure_split a p ht.1
  unfold outer span
  linear_combination -4*h₁

theorem drag_rate (hr : r^2=1) (ht : t ∈ Icc (0:ℝ) (window a)) :
    frictionAt h D B z α r t = 2*(p+7)+4*excess a p*thin t := by
  rw [frictionAt,drag_area h ht D B z α r hr]
  linear_combination 4*pressure_split a p ht.1

theorem shock_total (ht : 0 ≤ t) : shock h D B z α L hL t=4*t*rate p := by
  rw [shock,integral_whole ht (2*rate p) 0]
  · simp only [integrated]
    ring
  intro u hu y hy
  rw [shockAt,shock_area h D B z α u hu L hL hy.1]
  ring

include ht
theorem drag_total : drag h D B z α t=friction a p t := by
  rw [drag,integral_whole ht.1 (2*(p+7)) (4*excess a p)]
  · unfold friction integrated
    ring
  exact fun u hu y hy => drag_rate h D B z α u hu ⟨hy.1,hy.2.trans ht.2⟩

theorem rev_total :
    work h D B z α L hL t=4*t*((∑ i,L i)+p+3-rate p)-friction a p t := by
  rw [work,integral_whole ht.1 (2*((∑ i,L i)-4-rate p)) (-4*excess a p)]
  · unfold friction integrated
    ring
  intro u hu y hy
  rw [compression_rate h D B z α u L hL hu ⟨hy.1,hy.2.trans ht.2⟩]
  ring

theorem exact_budget : internal h D B z α L hL t-internal h D B z α L hL 0 =
    work h D B z α L hL t + shock h D B z α L hL t + drag h D B z α t := by
  rw [increment _ _ _ _ _ _ _ ht.1,shock_total _ _ _ _ _ _ _ ht.1,drag_total h ht,rev_total h ht]
  ring

theorem ledger (U E H : ℝ) :
    U-work h D B z α L hL t =
      shock h D B z α L hL t+drag h D B z α t+
      (E-(internal h D B z α L hL t-internal h D B z α L hL 0))+(H-E)+(U-H) := by
  rw [exact_budget h ht]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.compression_rate
#print axioms Kasumi.Fan.drag_rate
#print axioms Kasumi.Fan.shock_total
#print axioms Kasumi.Fan.drag_total
#print axioms Kasumi.Fan.rev_total
#print axioms Kasumi.Fan.exact_budget
#print axioms Kasumi.Fan.ledger
