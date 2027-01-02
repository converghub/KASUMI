import medium_ann_material_motion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The supplied loading is gas pressure plus signed outer normal traction.
Only the region Q > 0 is used. In the state (t,Q,H), Q is the squared
inner radius and H is its half derivative. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set Driven
open scoped Topology

structure LoadModel where
  b : ℝ
  L : ℝ
  A : ℝ
  ρl : ℝ
  ρs : ℝ
  α : ℝ
  μ : ℝ
  G : ℝ
  η : ℝ

def loadDomain : Set Jet := {z | 0 < z.2.1}

def loadMass (d : LoadModel) (Q : ℝ) :=
  d.ρl/2*(Real.log (Q+2*d.L)-Real.log Q) +
    d.ρs/2*(Real.log (Q+2*(d.L+d.A))-Real.log (Q+2*d.L))

def loadBand (ρ α μ H v : ℝ) :=
  α*H/2*Real.log v + (ρ*H^2-4*μ*H)/2*(1/v)

def loadSpring (d : LoadModel) (Q y : ℝ) :=
  d.G/2*(Real.log (d.b^2+2*y)-Real.log (Q+2*y)-(Q-d.b^2)/(Q+2*y))

def resistance (d : LoadModel) (Q H : ℝ) :=
  let u := Q+2*d.L
  let v := Q+2*(d.L+d.A)
  loadBand d.ρl d.α d.μ H u - loadBand d.ρl d.α d.μ H Q +
    (loadBand d.ρs 0 d.η H v - loadBand d.ρs 0 d.η H u) +
    (loadSpring d Q (d.L+d.A) - loadSpring d Q d.L)

def loadAccel (d : LoadModel) (p : Jet → ℝ) (z : Jet) :=
  (p z - resistance d z.2.1 z.2.2)/loadMass d z.2.1

def loadFlow (d : LoadModel) (p : Jet → ℝ) (z : Jet) : Jet :=
  (1,2*z.2.2,loadAccel d p z)

def SmoothLoad (p : Jet → ℝ) := ∀ z ∈ loadDomain, ContDiffAt ℝ 1 p z

def loadState (b t : ℝ) : Jet := (t,(face b t)^2,rate b t)

variable {d : LoadModel} {p : Jet → ℝ} {z : Jet}

theorem load_mass_pos (hL : 0 < d.L) (hA : 0 < d.A)
    (hl : 0 < d.ρl) (hs : 0 < d.ρs) {Q : ℝ} (hq : 0 < Q) : 0 < loadMass d Q := by
  have hu : 0 < Q+2*d.L := by positivity
  have h₁ := sub_pos.mpr (Real.log_lt_log hq (show Q < Q+2*d.L by linarith))
  have h₂ := sub_pos.mpr (Real.log_lt_log hu
    (show Q+2*d.L < Q+2*(d.L+d.A) by linarith))
  unfold loadMass
  positivity

theorem load_smooth (hL : 0 < d.L) (hA : 0 < d.A) (hz : z ∈ loadDomain) :
    ContDiffAt ℝ 1 (fun w : Jet => loadMass d w.2.1) z ∧
      ContDiffAt ℝ 1 (fun w : Jet => resistance d w.2.1 w.2.2) z := by
  have hq : 0 < z.2.1 := hz
  have hc (a : ℝ) : ContDiffAt ℝ 1 (fun _ : Jet => a) z := contDiffAt_const
  have q : ContDiffAt ℝ 1 (fun w : Jet => w.2.1) z := contDiff_snd.fst.contDiffAt
  have u : ContDiffAt ℝ 1 (fun w : Jet => w.2.1+2*d.L) z := q.add (hc _)
  have v : ContDiffAt ℝ 1 (fun w : Jet => w.2.1+2*(d.L+d.A)) z := q.add (hc _)
  have hu : 0 < z.2.1+2*d.L := by positivity
  have hv : 0 < z.2.1+2*(d.L+d.A) := by positivity
  have h : ContDiffAt ℝ 1 (fun w : Jet => w.2.2) z := contDiff_snd.snd.contDiffAt
  have hm : ContDiffAt ℝ 1 (fun w : Jet => loadMass d w.2.1) z :=
    ((hc _).mul ((u.log hu.ne').sub (q.log hq.ne'))).add
      ((hc _).mul ((v.log hv.ne').sub (u.log hu.ne')))
  have band (ρ α μ : ℝ) {f : Jet → ℝ} (hf : ContDiffAt ℝ 1 f z) (hf' : 0 < f z) :
      ContDiffAt ℝ 1 (fun w => loadBand ρ α μ w.2.2 (f w)) z :=
    ((((hc α).mul h).div_const 2).mul (hf.log hf'.ne')).add
      (((((hc ρ).mul (h.pow 2)).sub ((hc (4*μ)).mul h)).div_const 2).mul
        ((hc 1).div hf hf'.ne'))
  have spring (y : ℝ) (hy : 0 < y) :
      ContDiffAt ℝ 1 (fun w : Jet => loadSpring d w.2.1 y) z := by
    have h0 : 0 < z.2.1+2*y := by positivity
    have hy' := q.add (hc (2*y))
    exact (hc _).mul (((hc _).sub (hy'.log h0.ne')).sub
      ((q.sub (hc _)).div hy' h0.ne'))
  have hr : ContDiffAt ℝ 1 (fun w : Jet => resistance d w.2.1 w.2.2) z :=
    (((band _ _ _ u hu).sub (band _ _ _ q hq)).add
      ((band _ _ _ v hv).sub (band _ _ _ u hu))).add
        ((spring _ (add_pos hL hA)).sub (spring _ hL))
  exact ⟨hm,hr⟩

theorem load_lip (hL : 0 < d.L) (hA : 0 < d.A)
    (hl : 0 < d.ρl) (hs : 0 < d.ρs) (hp : SmoothLoad p) (hz : z ∈ loadDomain) :
    NearLip (loadFlow d p) z := by
  have hc (a : ℝ) : ContDiffAt ℝ 1 (fun _ : Jet => a) z := contDiffAt_const
  have h : ContDiffAt ℝ 1 (fun w : Jet => w.2.2) z := contDiff_snd.snd.contDiffAt
  obtain ⟨hm,hr⟩ := load_smooth hL hA hz
  have ha := ((hp z hz).sub hr).div hm (load_mass_pos hL hA hl hs (Q:=z.2.1) hz).ne'
  exact smooth_lip ((hc 1).prodMk (((hc 2).mul h).prodMk ha))

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_mass_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_smooth
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_lip
