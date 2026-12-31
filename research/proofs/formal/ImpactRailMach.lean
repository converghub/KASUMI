import ImpactRailControl
import ImpactTune

/-! The observer Mach number, relative incoming normal Mach number and
signed upstream gas curl can be prescribed independently. The same
enclosed chamber also sees the two contacts and both shear layers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

open Control

def fill (p : Params) (g : StiffPhase.EOS) {ρ : ℝ} (hρ : 0 < ρ) : Fluid :=
  ⟨g,ρ,(up p).p,hρ,add_pos_of_pos_of_nonneg (up p).pressure g.stiff⟩

def rise (p : Params) := (down p).p - (up p).p
theorem rise_pos (p : Params) : 0 < rise p := sub_pos.mpr (Crossing.pressure_jump p)

def build (d : Drive) (p : Params) (D : ℝ) (g : StiffPhase.EOS) {ρ : ℝ} (hρ : 0 < ρ) :
    Rig where
  d := d
  p := p
  D := D
  o := recordShot (fill p g hρ) (up p).pressure.le (rise_pos p)
  pressure := rfl
  jump := add_sub_cancel _ _
  material := fun _ => fill p g hρ
  fits := fun _ => record_fits _ _ _

def incoming (r : Rig) (f : Profile) (x : X) := Crossing.moving f (up r.p) r.D x

structure Observable (M N ω : ℝ) : Prop where
  lab : FrontHeat.mach (Crossing.gas r.p) (incoming r f x) = M
  normal : (NormalTrace.u axis (incoming r f x) - r.D) /
    Real.sqrt ((Crossing.gas r.p).γ * (up r.p).p / Crossing.density f (up r.p) x) = N
  curl : Crossing.curlZ ((air r false f).phase false) x = ω
  post : Crossing.curlZ ((air r true f).phase false) x = ω / (down r.p).m
  stronger : ω ≠ 0 → |Crossing.curlZ ((air r true f).phase false) x| < |ω|

variable {M N γ ρ : ℝ}

theorem observation (hM : 0 ≤ M) (ω : ℝ) (hs : r.D = (M - r.p.M) * f.u (x 2))
    (hd : deriv f.u (x 2) = -ω / r.p.M) : Observable r f x M r.p.M ω := by
  have hn := zero_lt_one.trans r.p.incident
  have hw : Crossing.curlZ (Crossing.branch f r.p (up r.p) r.D) x = ω := by
    rw [Crossing.curl_formula,hd]
    change -r.p.M * _ = _
    rw [neg_div,neg_mul_neg,mul_div_cancel₀ _ hn.ne']
  refine ⟨?_,Crossing.normal_mach f r.p r.D x,hw,?_,fun he => ?_⟩
  · rw [incoming,hs]
    exact Crossing.laboratory f r.p x hM
  · rw [eq_div_iff (down r.p).density.ne',mul_comm,←hw]
    exact (Crossing.vorticity f r.p r.D x).symm
  have ht := Crossing.strict_vorticity f r.p r.D x (hd ▸ div_ne_zero (neg_ne_zero.mpr he) hn.ne')
  rw [hw] at ht
  exact ht

def Good (M N ω : ℝ) :=
  (∀ z : X, z 2 = -1/2 → Observable r f z M N ω) ∧
  Flow.CoupledLaw (mesh r f) (loads r f) (domain r.d) ∧
  Flow.Distribution (mesh r f) (loads r f) (domain r.d) ∧
  0 < horizon r ∧
  ∀ (ws : List Wall) (a c : ℝ), Sample r ws a c →
    let m := ledger r f ws a c
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip

theorem all_mach (d : Drive) (g : StiffPhase.EOS) (hρ : 0 < ρ)
    (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N) (ω : ℝ) (S : Finset ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let R := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ f : Profile, Good R f M N ω ∧
      (∀ y ∈ S, f.u y = 1) ∧ ∀ y, |f.u y - 1| < ε := by
  intro R
  obtain ⟨v,hv,hq,he⟩ := Crossing.arbitrary_slope S (-1/2) (-ω/N) ε hε
  refine ⟨v,⟨fun z hz => ?_,law R v,distribution R v,horizon_pos,fun _ _ _ h =>
    (balance (f := v) h).2.2⟩,fun _ hy => hq _ (Finset.mem_insert_of_mem hy),he⟩
  apply observation R v z hM ω
  · rw [hz,hq _ (Finset.mem_insert_self _ _),mul_one]
    rfl
  rw [hz]
  exact hv

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.rise_pos
#print axioms Kasumi.Impact.Atlas.Rail.observation
#print axioms Kasumi.Impact.Atlas.Rail.all_mach
