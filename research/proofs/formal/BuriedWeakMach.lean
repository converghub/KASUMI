import BuriedWeakArray

/-! A laboratory Mach number can be prescribed at the actual incoming shock trace, simultaneously for all three phases. Its normal Mach number relative to the front is set separately by the pressure ratio. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def normalMach (e : EOS) (n : Axis V) (q : State V) :=
  Real.sqrt ((NormalTrace.u n.ν q-n.D)^2*q.ρ/(e.γ*q.p))

def incoming (i : I) := before (t:=t) (ok T k) P.D P.b u.2 P.α r i

theorem relative_Mach (hr : r^2=1) (i : I) :
    normalMach (g P.L P.hL i) (normalIn P.D r (T.points.get k)) (incoming P T k r t u i) =
      Real.sqrt ((3*T.points.get k+1)/4) := by
  have hj := SlipShock.j_pos i
  rw [normalMach,incoming,same_before,normalIn]
  simp only [ahead (ok T k) P.D r _ hr]
  rw [←normal_mach_sq (ok T k)]
  congr 1
  simp only [pre,g,state]
  field_simp
  ring

def marked (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α β M z : ℝ) : Setup where
  D := r+M*Real.sqrt (2/upstream (T.points.get k))
  b := fun v => β*(v-z) - (middle (ok T k) α).v t (r*core a (T.points.get k) t)
  α := α
  L := L
  hL := hL

variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α β M z : ℝ)

theorem marked_C1 : ContDiff ℝ 1 (marked T k r t L hL α β M z).b :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem lab_Mach (hm : 0 ≤ M) (y : ℝ) (i : I) :
    FrontHeat.mach (g L hL i) (incoming (marked T k r t L hL α β M z) T k r t (y,z) i) = M := by
  have hu := rho_pre (strong (ok T k))
  have hj := SlipShock.j_pos i
  have hs : shared (t:=t) (ok T k) (marked T k r t L hL α β M z).b z α r = 0 := by
    simp [shared,marked]
  rw [incoming,same_before]
  change FrontHeat.mach _ (pre (ok T k) _ r
    (shared (t:=t) (ok T k) (marked T k r t L hL α β M z).b z α r) i) = M
  rw [hs,FrontHeat.mach]
  refine Eq.trans ?_ (Real.sqrt_sq hm)
  congr 1
  simp only [pre,state,g,Fin.sum_univ_three,marked,mul_pow,add_sub_cancel_left,
    Matrix.cons_val_zero,Matrix.cons_val_one,SlipShock.final_coord,
    Real.sq_sqrt (by positivity : 0 ≤ 2/upstream (T.points.get k))]
  simp only [List.get_eq_getElem] at hu ⊢
  field_simp [hu.ne',hj.ne']
  ring

theorem exterior_Mach (z : ℝ) {M : ℝ} (hm : 0 ≤ M) (hD : P.D=M*Real.sqrt 2)
    (hb : P.b z=0) :
    FrontHeat.mach (g P.L P.hL 1) (stateAt P T ξ 0 ξ z 1) = M := by
  have ht : (0:ℝ) ∈ times a := ⟨le_rfl,(window_pos a).le⟩
  have he := start_state P T ξ ht z
  simp only [mul_zero,add_zero] at he
  rw [he,outside,hD,←exterior _ _ _ 1]
  exact mach_edge P.b z 1 P.L P.hL hb hm

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.relative_Mach
#print axioms Kasumi.BuriedWeak.marked_C1
#print axioms Kasumi.BuriedWeak.lab_Mach
#print axioms Kasumi.BuriedWeak.exterior_Mach
