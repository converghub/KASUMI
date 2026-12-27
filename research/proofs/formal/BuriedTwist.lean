import BuriedLocal
import BuriedTrace

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open MovingPatch
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D : ℝ) (b : ℝ → ℝ) (y α r : ℝ) (hr : r^2=1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (hb : DifferentiableAt ℝ b y)
include hb
theorem curl (w : Field) (t x : ℝ) (l : Local w t x) (i : I) :
    ShearLift.curl (patch D b y w) t x i = ![-deriv b y,0,w.vx t x] := by
  let Z : I → ℝ := fun _ => 0
  have ho : ∀ i, 0 ≤ Z i := fun _ => le_rfl
  have e := solves D b y w t x Z ho hb l
  unfold ShearLift.curl
  rw [((e.dy 0 i).vel_eq 2).deriv,((e.dy 1 i).vel_eq 1).deriv,
    ((e.dy 1 i).vel_eq 0).deriv,((e.dx i).vel_eq 2).deriv,
    ((e.dx i).vel_eq 1).deriv,((e.dy 0 i).vel_eq 0).deriv]
  simp [patch,jets,fluxJet,crossRate,alongRate]

def spin (w : Field) (x t : ℝ) (i : I) :=
  ∑ d, (ShearLift.curl (patch D b y w) t x i d)^2

theorem amplify (ha : α ≠ 0) (t : ℝ) (i : I) :
    0 < spin D b y (inlet h α r) (r*core a p t) t i ∧
    spin D b y (inlet h α r) (r*core a p t) t i <
      spin D b y (middle h α) (r*core a p t) t i := by
  have h1 : Local (middle h α) t (r*core a p t) := uniform ..
  have h2 : Local (inlet h α r) t (r*core a p t) := uniform ..
  simp only [spin,curl D b y hb _ _ _ h1,curl D b y hb _ _ _ h2]
  simp [Fin.sum_univ_three,inlet,middle,quiet,mul_pow]
  have hh := sq_pos_of_ne_zero ha
  have hx := rho_pre (strong h)
  have he := sq_lt_sq' (show -compressed p < upstream p by
    linarith only [hx,compression (strong h)]) (compression (strong h))
  exact ⟨add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hh (sq_pos_of_pos hx)),
      mul_lt_mul_of_pos_left he hh⟩

omit hb in
theorem mach_edge (hy : b y = 0) {M : ℝ} (hm : 0 ≤ M) :
    FrontHeat.mach (g L hL 1)
      (value (M*√2) b y (ambient r) 0 (r*2) 1) = M := by
  rw [exterior,FrontHeat.mach]
  norm_num [g,state,density_thin (le_refl (0:ℝ)),j,s,Fin.sum_univ_three,hy,
    mul_pow,sq_sqrt,Real.sqrt_sq hm]
  rw [show √(4:ℝ) = 2 by norm_num [Real.sqrt_eq_iff_eq_sq],div_eq_iff (by norm_num)]
  linear_combination M*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

end Kasumi.Buried
#print axioms Kasumi.Buried.curl
#print axioms Kasumi.Buried.amplify
#print axioms Kasumi.Buried.mach_edge
