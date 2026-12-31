import ImpactBlockingConditional

/-! Each pair compares two parabolas with the same curvature. Their midpoint
is affine in pressure and temperature. The peak dual mixes these affine midpoints
into a single estimator valid for all observations. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

structure Predictor where
  offset : ℝ
  pressure : ℝ
  temperature : ℝ

def predict (g : Predictor) (s : Quote) : ℝ := g.offset + g.pressure*s.1 + g.temperature*s.2

def difference (t τ σ : ℝ) (A : ι → Reading) (π : Quadratic.Row → ℝ) : Cut ι → ℝ :=
  Sum.elim (fun ij => π (Quadratic.upper t τ σ (A ij.2)) - π (Quadratic.lower t τ σ (A ij.1)))
    (fun _ => 0)

def contrast (t τ σ : ℝ) (A : ι → Reading) (s : Quote) (i : Cut ι) :=
  difference t τ σ A Quadratic.Row.e i + difference t τ σ A Quadratic.Row.a i * s.1 +
    difference t τ σ A Quadratic.Row.b i * s.2

def weighted (w : Weights (Cut ι)) (f : Cut ι → ℝ) := w.a*f w.i + w.b*f w.j + w.c*f w.k

def predictor (t τ σ p q : ℝ) (A : ι → Reading) (w : Weights (Cut ι)) : Predictor :=
  let component := fun π =>
    weighted w (difference t τ σ A π) / (-2*mass (width t τ σ p q A) w)
  ⟨component Quadratic.Row.e,component Quadratic.Row.a,component Quadratic.Row.b⟩

variable {w : Weights (Cut ι)}

theorem pair_difference (i j : ι) :
    contrast t τ σ A s (.inl (i,j)) = high t τ σ A s j - low t τ σ A s i := by
  simp only [contrast,difference,Sum.elim_inl,high,low,eval,Quadratic.upper,Quadratic.lower]
  ring

theorem scale_predictor (hm : mass (width t τ σ p q A) w ≠ 0) (s : Quote) :
    -2*mass (width t τ σ p q A) w * predict (predictor t τ σ p q A w) s =
      weighted w (contrast t τ σ A s) := by
  simp only [predict,predictor,weighted,contrast]
  field_simp
  ring

theorem one_residual (hs : ∀ i, 0 < eval (sensor t τ σ p q A i) v s) (i : Cut ι) :
    let z := width t τ σ p q A i
    |-2*z.d*v - contrast t τ σ A s i| < eval z 0 s := by
  rcases i with ⟨i,j⟩|(_|_)
  · dsimp only
    rw [pair_difference,pair_eval]
    have h1 := hs (.inl (i,false))
    have h2 := hs (.inl (j,true))
    rw [lower_slack] at h1
    rw [upper_slack] at h2
    rw [show (width t τ σ p q A (.inl (i,j))).d = -1 from rfl]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · simpa [width,contrast,difference,threshold,eval,sensor] using hs (.inr false)
  simpa [width,contrast,difference,threshold,eval,sensor] using hs (.inr true)

theorem strict_residual (ha : 0 < w.a) (hb : 0 < w.b) (hc : 0 < w.c)
    (hs : ∀ i, 0 < eval (sensor t τ σ p q A i) v s) :
    |-2*mass (width t τ σ p q A) w*v - weighted w (contrast t τ σ A s)| <
      sumAt (width t τ σ p q A) w s := by
  obtain ⟨h1,h2⟩ := abs_lt.mp (one_residual hs w.i)
  obtain ⟨h3,h4⟩ := abs_lt.mp (one_residual hs w.j)
  obtain ⟨h5,h6⟩ := abs_lt.mp (one_residual hs w.k)
  unfold mass weighted sumAt
  apply abs_lt.mpr
  constructor
  · linear_combination w.a*h1 + w.b*h3 + w.c*h5
  linear_combination w.a*h2 + w.b*h4 + w.c*h6

theorem estimate (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (hs : ∀ i, 0 < eval (sensor t τ σ p q A i) v s) :
    |v - predict (predictor t τ σ p q A w) s| < (u - t*normSq (s-r))/2 := by
  have hm := mass_neg h ht (v := 0) (by
    refine ⟨s,fun i => ?_⟩
    exact (abs_nonneg _).trans_lt (one_residual hs i))
  have hd : 0 < -2*mass (width t τ σ p q A) w :=
    mul_pos_of_neg_of_neg (by norm_num) hm
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd,mul_sub,scale_predictor hm.ne]
  apply (strict_residual h.ha h.hb h.hc hs).trans_le
  rw [sum_identity h]
  exact le_of_eq (by ring)

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.pair_difference
#print axioms Kasumi.Impact.Envelope.Blocking.scale_predictor
#print axioms Kasumi.Impact.Envelope.Blocking.one_residual
#print axioms Kasumi.Impact.Envelope.Blocking.strict_residual
#print axioms Kasumi.Impact.Envelope.Blocking.estimate
