import BuriedWeakMach

/-! For a surjective transverse shear profile the full set of incoming laboratory Mach numbers is characterized. The value is prescribed at a transverse coordinate, not across an entire rectangle. -/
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

def markVelocity := shared (t:=t) (ok T k) P.b u.2 P.α r

theorem incoming_speed (i : I) :
    FrontHeat.mach (g P.L P.hL i) (incoming P T k r t u i) =
      Real.sqrt (upstream (T.points.get k)*((P.D-r)^2+(markVelocity P T k r t u)^2)/2) := by
  have hj := SlipShock.j_pos i
  rw [incoming,same_before,FrontHeat.mach,markVelocity]
  congr 1
  simp only [pre,state,g,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    SlipShock.final_coord]
  field_simp
  ring

theorem attained_range (y : ℝ) (hb : Function.Surjective P.b) {M : ℝ} (hm : 0 ≤ M) :
    (∃ z, ∀ i, FrontHeat.mach (g P.L P.hL i) (incoming P T k r t (y,z) i) = M) ↔
      upstream (T.points.get k)*(P.D-r)^2 ≤ 2*M^2 := by
  let ρ := upstream (T.points.get k)
  let U := (P.D-r)^2
  have hρ : 0 < ρ := rho_pre (strong (ok T k))
  constructor
  · rintro ⟨z,h⟩
    have he := h 0
    rw [incoming_speed] at he
    let v := markVelocity P T k r t (y,z)
    change Real.sqrt (ρ*(U+v^2)/2) = M at he
    change ρ*U ≤ 2*M^2
    have h0 : 0 ≤ ρ*(U+v^2)/2 := by unfold U; positivity
    have he' := congrArg (fun a : ℝ => a^2) he
    simp only [Real.sq_sqrt h0] at he'
    linarith only [he',mul_nonneg hρ.le (sq_nonneg v)]
  intro h
  change ρ*U ≤ 2*M^2 at h
  let v := Real.sqrt (2*M^2/ρ-U)
  have hv : v^2 = 2*M^2/ρ-U :=
    Real.sq_sqrt (sub_nonneg.mpr ((le_div_iff₀ hρ).mpr (by linarith)))
  obtain ⟨z,hz⟩ := hb (v-(middle (ok T k) P.α).v t (r*core a (T.points.get k) t))
  refine ⟨z,fun i => ?_⟩
  have h₁ : markVelocity P T k r t (y,z) = v := by
    unfold markVelocity shared
    exact (congrArg (·+(middle (ok T k) P.α).v t (r*core a (T.points.get k) t))
      hz).trans (sub_add_cancel _ _)
  rw [incoming_speed,h₁,hv]
  change Real.sqrt (ρ*(U+(2*M^2/ρ-U))/2)=M
  refine Eq.trans ?_ (Real.sqrt_sq hm)
  congr 1
  field_simp
  ring

theorem all_at_fixed_setup (hD : P.D=r) (hb : Function.Surjective P.b) (y : ℝ)
    {M : ℝ} (hm : 0 ≤ M) :
    ∃ z, ∀ i, FrontHeat.mach (g P.L P.hL i) (incoming P T k r t (y,z) i) = M := by
  rw [attained_range P T k r t y hb hm,hD,sub_self]
  nlinarith only [sq_nonneg M]

theorem prescribed_relative {N : ℝ} (hn : 1 < N)
    (hp : T.points.get k = (4*N^2-1)/3) (hr : r^2=1) (i : I) :
    normalMach (g P.L P.hL i) (normalIn P.D r (T.points.get k)) (incoming P T k r t u i) = N := by
  rw [relative_Mach P T k r t u hr i,hp,show (3*((4*N^2-1)/3)+1)/4 = N^2 by ring]
  exact Real.sqrt_sq (by linarith)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.incoming_speed
#print axioms Kasumi.BuriedWeak.attained_range
#print axioms Kasumi.BuriedWeak.all_at_fixed_setup
#print axioms Kasumi.BuriedWeak.prescribed_relative
