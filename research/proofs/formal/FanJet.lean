import FanClosure

/-! The effective pressure varies in time. Keep its derivative in every Euler flux, including the full pressure work in the energy equation. -/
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

open EulerRay
open PhaseAffine (dot)
open FrontHeat (U E)
open StiffPhase (EOS)
open NormalTrace (u)

def fluxJet (n : Axis V) (q : State V) (dρ dP : ℝ) (dv : V → ℝ) : Rates V :=
  let dn := dot n.ν dv
  let dm := dρ*(u n.ν q-n.D)+q.ρ*dn
  ⟨dm,fun k => dm*q.v k + mass n q*dv k + dP*n.ν k,
   dm*kinetic q.v + mass n q*dot q.v dv + 2*q.p*dn + dP*(2*u n.ν q-n.D), dv⟩

variable {n : Axis V} {q : ℝ → State V} {x dρ dP : ℝ} {dv : V → ℝ}
theorem flux_along (e : EOS) (he : e.γ=2) (hq : e.q=0)
    (hr : HasDerivAt (fun a => (q a).ρ) dρ x)
    (hp : HasDerivAt (fun a => (q a).p) dP x)
    (hv : ∀ k, HasDerivAt (fun a => (q a).v k) (dv k) x) :
    Along e n q x (fluxJet n (q x) dρ dP dv) := by
  let u₀ := fun b => u n.ν (q b)
  have hn : HasDerivAt u₀ (dot n.ν dv) x :=
    HasDerivAt.sum (u:=univ) (fun i _ => (hv i).const_mul (n.ν i))
  have hm := hr.mul (hn.sub_const n.D)
  refine ⟨hm,?_,?_,hv⟩
  · intro i
    exact (hm.mul (hv i)).add ((hp.sub_const e.pInf).mul_const (n.ν i))
  have hk : HasDerivAt (fun a => kinetic (q a).v) (dot (q x).v dv) x := by
    have hh := ((HasDerivAt.sum (u:=univ) (fun i _ => (hv i).pow 2))).div_const (2:ℝ)
    convert hh using 1
    simp only [dot,Nat.cast_ofNat,Nat.reduceSub,pow_one,Fin.sum_univ_three]
    ring
  have hu := ((hp.div_const (e.γ-1)).add_const e.pInf).add (hr.mul_const e.q)
  have hw := ((hn.sub_const n.D).mul hu).add
    (((hp.sub_const e.pInf).mul hn).add (hm.mul hk))
  convert hw using 1
  · funext b
    simp only [total,FrontHeat.p,E,U,kinetic,u₀,mass,NormalTrace.j]
    ring
  simp only [fluxJet,u₀,mass,NormalTrace.j,he,hq]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.flux_along
