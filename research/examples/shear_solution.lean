import shear_law
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Exact counterpropagating shear waves. The common attenuation is
chosen so each travelling amplitude obeys the damped transport equation.
Two opposite characteristics give velocity and transmitted traction. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def travel (k : ℝ) (f : ℝ → ℝ) (t X : ℝ) := decay t * f (t+k*X)

theorem travels {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) (k : ℝ) :
    Regular (travel k f) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ X : ℝ, dx (travel k f) t X =
        k * (dt (travel k f) t X + damping t * travel k f t X) := by
  obtain ⟨hd,hd'⟩ := contDiff_one_iff_deriv.mp hc
  have h := hc.continuous
  let vt : Field := fun t X => -1/2 * f (t+k*X) + decay t * deriv f (t+k*X)
  let vx : Field := fun t X => decay t * (deriv f (t+k*X)*k)
  have ht (t X : ℝ) : HasDerivAt (fun s => travel k f s X) (vt t X) t := by
    have hs : HasDerivAt decay (-1/2) t := by
      apply (((hasDerivAt_id' t).div_const 2).const_sub 1).congr_deriv
      ring
    have hf := (hd (t+k*X)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const (k*X))
    simpa only [mul_one] using hs.mul hf
  have hx (t X : ℝ) : HasDerivAt (travel k f t) (vx t X) X := by
    have hf := (hd (t+k*X)).hasDerivAt.comp X (((hasDerivAt_id' X).const_mul k).const_add t)
    simpa only [mul_one] using hf.const_mul (decay t)
  refine ⟨regular_of ?_ ?_ ?_ ht hx,?_⟩
  · unfold Cts Function.uncurry travel decay
    fun_prop
  · unfold Cts Function.uncurry vt decay
    fun_prop
  · unfold Cts Function.uncurry vx decay
    fun_prop
  · intro t htime X
    rw [dx,dt,(hx t X).deriv,(ht t X).deriv]
    dsimp [vt,vx,travel]
    linear_combination -k * f (t+k*X) * (decay_range htime).2.2

theorem wave_pair {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {ρ G k Z : ℝ} (hρ : ρ = k*Z) (hz : Z = k*G) (l r : ℝ) :
    Layer ρ G l r (travel (-k) f + travel k g)
      (fun t X => Z * (travel k g t X - travel (-k) f t X)) := by
  let a := travel (-k) f
  let b := travel k g
  obtain ⟨ha,eq₁⟩ := travels hf (-k)
  obtain ⟨hb,eq₂⟩ := travels hg k
  have hv := regular_sub hb ha
  have ht (t X : ℝ) := (ha.time t X).add (hb.time t X)
  have hx (t X : ℝ) := (ha.space t X).add (hb.space t X)
  have qt (t X : ℝ) := ((hb.time t X).sub (ha.time t X)).const_mul Z
  have qx (t X : ℝ) := ((hb.space t X).sub (ha.space t X)).const_mul Z
  refine ⟨regular_of (vt := dt a+dt b) (vx := dx a+dx b)
    (Continuous.add ha.cont hb.cont) (Continuous.add ha.ct hb.ct) (Continuous.add ha.cx hb.cx)
    ht hx,?_,?_,?_⟩
  · apply regular_of (vt := fun t X => Z*(dt b t X-dt a t X))
      (vx := fun t X => Z*(dx b t X-dx a t X)) _ _ _ qt qx
    · exact Continuous.mul continuous_const hv.cont
    · exact Continuous.mul continuous_const (Continuous.sub hb.ct ha.ct)
    · exact Continuous.mul continuous_const (Continuous.sub hb.cx ha.cx)
  · intro t h X _
    have h₁ : dt (a+b) t X = dt a t X+dt b t X := (ht t X).deriv
    have h₂ : dx (fun s Y => Z*(b s Y-a s Y)) t X = Z*(dx b t X-dx a t X) :=
      (qx t X).deriv
    change ρ*(dt (a+b) t X+damping t*(a+b) t X) = dx (fun s Y => Z*(b s Y-a s Y)) t X
    rw [h₁,h₂,hρ]
    simp only [Pi.add_apply,a,b,eq₁ t h,eq₂ t h]
    ring
  · intro t h X _
    have h₁ : dt (fun s Y => Z*(b s Y-a s Y)) t X = Z*(dt b t X-dt a t X) :=
      (qt t X).deriv
    have h₂ : dx (a+b) t X = dx a t X + dx b t X := (hx t X).deriv
    change dt (fun s Y => Z*(b s Y-a s Y)) t X + damping t*(Z*(b t X-a t X)) =
      G*dx (a+b) t X
    rw [h₁,h₂,hz]
    simp only [a,b,eq₁ t h,eq₂ t h]
    ring

theorem water_layer (p : ℝ) {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) :
    Layer 4 (1/4) (-0.5) 0 (vf p f) (tf p f) := by
  let g : ℝ → ℝ := fun t => f (-t) + refl p * f t
  have hg : ContDiff ℝ 1 g := (hc.comp contDiff_id.neg).add (contDiff_const.mul hc)
  have he (t X : ℝ) : g (t+4*X) = B p f t X := by simp [g,B,neg_add,sub_eq_add_neg,add_comm]
  have hv : vf p f = travel (-4) f + travel 4 g := by
    funext t X
    simp only [vf,A,Pi.add_apply,travel,he,neg_mul,sub_eq_add_neg]
    ring
  have hq : tf p f = fun t X => 1 * (travel 4 g t X - travel (-4) f t X) := by
    funext t X
    simp only [tf,A,travel,he,neg_mul,sub_eq_add_neg]
    ring
  rw [hv,hq]
  exact wave_pair hc hg (by norm_num) (by norm_num) _ _

theorem solid_layer (p : ℝ) {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) :
    Layer 2 2 0 1 (vs p f) (ts p f) := by
  let g : ℝ → ℝ := fun t => trans p * f t
  let z : ℝ → ℝ := fun _ => 0
  have hg : ContDiff ℝ 1 g := contDiff_const.mul hc
  have hz : ContDiff ℝ 1 z := contDiff_const
  have hv : vs p f = travel (-1) g + travel 1 z := by
    funext t X
    simp [vs,travel,g,z,sub_eq_add_neg,mul_assoc]
  have hq : ts p f = fun t X => 2 * (travel 1 z t X - travel (-1) g t X) := by
    funext t X
    simp [ts,vs,travel,g,z,sub_eq_add_neg,mul_assoc]
  rw [hv,hq]
  exact wave_pair hg hz (by norm_num) (by norm_num) _ _

theorem boundary_trace {p : ℝ} {f : ℝ → ℝ} (hl : Localized f) {t : ℝ} (ht : 0 ≤ t) :
    vf p f t 0 = decay t*(1+refl p)*f t ∧ tf p f t 0 = decay t*(refl p-1)*f t ∧
    vs p f t 0 = decay t*trans p*f t ∧ ts p f t 0 = -2*decay t*trans p*f t := by
  simp only [vf,tf,vs,ts,A,B,mul_zero,sub_zero,add_zero,
    hl (-t) (Or.inl (neg_nonpos.mpr ht)),zero_add]
  constructor
  · ring
  exact ⟨by ring,trivial,by ring⟩

theorem solve_wave {p : ℝ} {f : ℝ → ℝ} (hp : p ∈ Ioo 1 1.3) (hc : ContDiff ℝ 1 f)
    (hl : Localized f) : Model p (wave p f) ∧ Starts f (wave p f) := by
  refine ⟨⟨water_layer p hc,solid_layer p hc,?_,?_⟩,?_,?_⟩
  · intro t ht
    have h₁ := hl (t-4*(-0.5)) (Or.inr (by linarith only [ht.1]))
    have h₂ := hl (-t-4*(-0.5)) (Or.inr (by linarith only [ht.2]))
    have h₃ := hl (t+4*(-0.5)) (Or.inl (by linarith only [ht.2]))
    have h₄ := hl (t-1) (Or.inl (by linarith only [ht.2]))
    simp only [wave,tf,ts,vs,A,B,h₁,h₂,h₃,h₄]
    simp
  · intro t ht
    obtain ⟨hu,hq,hv,hs⟩ := boundary_trace (p := p) hl ht.1
    simp only [wave,hu,hq,hv,hs,refl]
    constructor
    · ring
    · linear_combination -decay t * f t * (trans_range hp).2.2
  · intro X hX
    have h := hl (4*X) (Or.inl (by linarith only [hX.2]))
    simp [wave,vf,tf,A,B,decay,initial,h]
    ring
  · intro X hX
    have h := hl (-X) (Or.inl (neg_nonpos.mpr hX.1))
    simp [wave,vs,ts,h]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.travels
#print axioms Kasumi.Antiplane.wave_pair
#print axioms Kasumi.Antiplane.water_layer
#print axioms Kasumi.Antiplane.solid_layer
#print axioms Kasumi.Antiplane.boundary_trace
#print axioms Kasumi.Antiplane.solve_wave
