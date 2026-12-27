import PressureWorkReport

/-! Integrated pressure, stored-face and work bounds from the row identities. Empty color sets give an odd-period fallback. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

variable (f : Vec E) (a : Vec V) (d : Totals) (rho : Vec V)
  (m M δ : ℝ) (j : V) (c e : Finset V)

def sensor :=
  let K := 12+M*d.smax
  let k := 6/m+d.smax
  let t := cutCost g p a d +6*d.L*δ
  let r := saved g f a d.L
  let colors := max (bucket c rho r t d.L K) (bucket e rho r t d.L K)
  let allRows := bucket univ rho r t d.L K / 2
  max (max ((max 0 (|r j|-t))^2/(2*d.L^2*k)) colors) allRows

structure Tested : Prop where
  harmonic : Harmonic g rho
  sixFaces : ∀ i, degree g i ≤ 6
  density : 0 < m
  low : ∀ i, m ≤ rho i
  high : ∀ i, rho i ≤ M
  nonneg : 0 ≤ δ
  face : ∀ k, |defect g u p f k| ≤ δ
  left : Independent g c
  right : Independent g e

variable {u p f a d rho m M δ c e} {H : Vec E} {q : Vec V}
  (hv : Verified g u p f H a d) (ht : Tested g u p f rho m M δ c e)
  (hq : Solves g u q)

include hv ht hq
theorem sensor_ok : sensor g p f a d rho m M δ j c e ≤ gap g p q := by
  have hr := rho_bound g ht.harmonic ht.sixFaces ht.high hv.most
  have hk := max_row g ht.harmonic ht.sixFaces ht.density ht.low hv.most
  have hm : 0 < M := (ht.harmonic.1 j).trans_le (ht.high j)
  have hl := ht.density
  have hs := hv.shi
  have hK : 0 < 12+M*d.smax := by positivity
  have hy : 0 < 6/m+d.smax := by positivity
  have ha := fun i => (ht.harmonic.1 i).le
  have he := row_tolerance g u p ht.sixFaces hv.Lpos ht.nonneg ht.face
    (bound_cuts g p a d.L hv.cut)
  have h₁ := certified_colors g u p hq hv.Lpos hK ha hr he c e ht.left ht.right j _ hy hk
  obtain ⟨h₂,h₃,h₄⟩ := global_bound g u p hq hv.Lpos hK ha hr he
  exact max_le h₁ (h₂.trans (h₃.trans h₄))

theorem evidence (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    let caps := aggregate g p f H a d
    let lo := sensor g p f a d rho m M δ j c e
    (energy g (p-q) ≤ pressureCap caps ∧
      len (R g) (f-corrected g u q) ≤ min (Real.sqrt (splitCap caps)) (cheapCap caps b)) ∧
    WorkBand g u p f (pressureCap caps) d.defect lo q := by
  have he := estimates g (aggregate_ok g hv) hq b hb
  exact ⟨he,work_band g u p f hq he.1 hv.defBound (sensor_ok g j hv ht hq)⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.sensor_ok
#print axioms Kasumi.PressureWork.evidence
