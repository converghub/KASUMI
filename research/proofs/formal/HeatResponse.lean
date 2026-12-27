import PhaseODE
import DecayMode

/-! Endpoint injectivity for a shared exponential forcing under any
fixed symmetric nonnegative interphase conductances. All temperatures
in this module are differences, so they can have either sign. -/
noncomputable section
namespace Kasumi.HeatResponse
open PhaseDrag DecayMode Finset Set PhaseAffine

variable {I : Type*} [Fintype I]

def Driven (d : ℝ) (C : I → ℝ) (h : I → I → ℝ) (H : I → ℝ)
    (X : ℝ → I → ℝ) (t : ℝ) :=
  ∀ s ∈ Icc 0 t, ∀ i, HasDerivAt (fun r => X r i)
    ((G d s*H i - lap h (X s) i)/C i) s

variable {C H : I → ℝ} {h : I → I → ℝ} {X : ℝ → I → ℝ} {d t : ℝ}

theorem initial_rate {f r : ℝ → ℝ} (ht : 0 < t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (r s) s)
    (hr : ∀ s ∈ Icc 0 t, 0 ≤ r s) (he : f t = f 0) : r 0 = 0 := by
  have hc (s : ℝ) (hs : s ∈ Icc 0 t) : f s = f 0 := by
    have h0 := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
    have h1 := Icc_subset_Icc hs.1 (le_refl t)
    have ha := PhaseODE.ordered (f:=f) (r:=r) hs.1
      (fun a ha => hd a (h0 ha)) (fun a ha => hr a (h0 ha))
    have hb := PhaseODE.ordered (f:=f) (r:=r) hs.2
      (fun a ha => hd a (h1 ha)) (fun a ha => hr a (h1 ha))
    exact le_antisymm (hb.trans_eq he) ha
  have hz : (0:ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.le
  have hu := uniqueDiffOn_Icc ht 0 hz
  have hk : HasDerivWithinAt f 0 (Icc 0 t) 0 :=
    (hasDerivAt_const (0:ℝ) (f 0)).hasDerivWithinAt.congr_of_mem hc hz
  exact ((hd 0 hz).hasDerivWithinAt.derivWithin hu).symm.trans (hk.derivWithin hu)

def square (C z : I → ℝ) := ∑ i, C i*(z i)^2/2

theorem square_deriv {z : I → ℝ} (hd : ∀ i, HasDerivAt (fun s => X s i) (z i) t)
    (C : I → ℝ) : HasDerivAt (fun s => square C (X s))
      (∑ i, C i * X t i * z i) t := by
  have h1 (i : I) : HasDerivAt (fun s => C i*(X s i)^2/2) (C i*X t i*z i) t := by
    convert (((hd i).pow 2).const_mul (C i)).div_const 2 using 1
    norm_num
    ring
  exact HasDerivAt.sum (u:=univ) (fun i _ => h1 i)

theorem dot_nonneg (hh : Law h) (x : I → ℝ) : 0 ≤ dot x (lap h x) := by
  let v : I → Unit → ℝ := fun i _ => x i
  have hp : 0 ≤ ∑ i, heat v h i := sum_nonneg fun i _ => nonnegative v hh i
  rw [work v hh.1] at hp
  simpa [dot,force,v] using hp

theorem zero (hc : ∀ i, 0 < C i) (hh : Law h) (ht : 0 ≤ t)
    (hX : Driven d C h 0 X t) (hz : X 0 = 0) : X t = 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun r => -square C (X r)) (dot (X s) (lap h (X s))) s := by
    convert (square_deriv (hX s hs) C).neg using 1
    rw [dot,←sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hc i
    simp only [Pi.zero_apply,mul_zero,zero_sub]
    field_simp
    ring
  have hp := PhaseODE.ordered ht hd (fun s _ => dot_nonneg hh (X s))
  simp only [hz,square,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,zero_div,sum_const_zero,neg_zero,Left.nonneg_neg_iff] at hp
  have hn (i : I) (_ : i ∈ Finset.univ) : 0 ≤ C i*(X t i)^2/2 :=
    div_nonneg (mul_nonneg (hc i).le (sq_nonneg _)) (by norm_num)
  have he := le_antisymm hp (sum_nonneg hn)
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg hn).mp he i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
    ((div_eq_zero_iff.mp hi).resolve_right (by norm_num))).resolve_left (hc i).ne')

def scaled (d : ℝ) (X : ℝ → I → ℝ) (t : ℝ) (i : I) := G (-d) t * X t i

def speed (d : ℝ) (C : I → ℝ) (h : I → I → ℝ) (H z : I → ℝ) (i : I) :=
  (H i + d*C i*z i - lap h z i)/C i

theorem scaled_deriv (hc : ∀ i, 0 < C i) (hX : Driven d C h H X t)
    {s : ℝ} (hs : s ∈ Icc 0 t) (i : I) :
    HasDerivAt (fun r => scaled d X r i) (speed d C h H (scaled d X s) i) s := by
  have he : G (-d) s*G d s = 1 := by
    rw [G,G,←Real.exp_add,neg_neg,neg_mul,add_neg_cancel,Real.exp_zero]
  have hp : lap h (scaled d X s) i = G (-d) s * lap h (X s) i := by
    rw [lap,lap,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold scaled
    ring
  convert (gdiff (-d) s).mul (hX s hs i) using 1
  rw [speed,hp,scaled,neg_neg]
  have hi := hc i
  field_simp
  linarith only [congrArg (fun a => a*H i) he]

def potential (d : ℝ) (C : I → ℝ) (h : I → I → ℝ) (H z : I → ℝ) :=
  dot H z + d*square C z - dot z (lap h z)/2

theorem lap_square_deriv {z : I → ℝ} (hh : Symm h)
    (hd : ∀ i, HasDerivAt (fun s => X s i) (z i) t) :
    HasDerivAt (fun s => dot (X s) (lap h (X s))) (2*dot z (lap h (X t))) t := by
  have hl (i : I) : HasDerivAt (fun s => lap h (X s) i) (lap h z i) t :=
    HasDerivAt.sum (u:=univ) (fun j _ => ((hd i).sub (hd j)).const_mul (h i j))
  have hs := HasDerivAt.sum (u:=univ) (fun i _ => (hd i).mul (hl i))
  have he : HasDerivAt (fun s => dot (X s) (lap h (X s)))
      (dot z (lap h (X t)) + dot (X t) (lap h z)) t := by
    simpa only [dot,sum_add_distrib] using hs
  rw [self_adjoint hh (X t) z,←two_mul] at he
  exact he

theorem potential_deriv {z : I → ℝ} (hh : Symm h)
    (hd : ∀ i, HasDerivAt (fun s => X s i) (z i) t)
    (he : ∀ i, C i*z i = H i+d*C i*X t i-lap h (X t) i) :
    HasDerivAt (fun s => potential d C h H (X s)) (∑ i, C i*(z i)^2) t := by
  have h1 : HasDerivAt (fun s => dot H (X s)) (dot H z) t :=
    HasDerivAt.sum (u:=univ) (fun i _ => (hd i).const_mul (H i))
  convert (h1.add ((square_deriv hd C).const_mul d)).sub
    ((lap_square_deriv hh hd).div_const 2) using 1
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),dot,dot,
    mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  linarith only [congrArg (fun a => a*z i) (he i)]

theorem endpoint (hc : ∀ i, 0 < C i) (hh : Law h) (ht : 0 < t)
    (hX : Driven d C h H X t) (hz : X 0 = 0) : X t = 0 ↔ H = 0 := by
  constructor
  · intro he
    let z := scaled d X
    let v := fun s => speed d C h H (z s)
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt (fun r => potential d C h H (z r)) (∑ i, C i*(v s i)^2) s := by
      apply potential_deriv hh.1 (scaled_deriv hc hX hs)
      intro i
      exact mul_div_cancel₀ _ (hc i).ne'
    have hn (s : ℝ) (i : I) (_ : i ∈ Finset.univ) : 0 ≤ C i*(v s i)^2 :=
      mul_nonneg (hc i).le (sq_nonneg _)
    have hb : z t = z 0 := by funext i; simp [z,scaled,he,hz]
    have hf := initial_rate ht hd (fun s _ => sum_nonneg (hn s))
      (congrArg (potential d C h H) hb)
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (hn 0)).mp hf i (Finset.mem_univ i)
    have hv := sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hc i).ne')
    simpa [v,z,speed,scaled,hz,lap,div_eq_zero_iff,(hc i).ne'] using hv
  · intro he
    subst H
    exact zero hc hh ht.le hX hz

end Kasumi.HeatResponse
#print axioms Kasumi.HeatResponse.initial_rate
#print axioms Kasumi.HeatResponse.square_deriv
#print axioms Kasumi.HeatResponse.dot_nonneg
#print axioms Kasumi.HeatResponse.zero
#print axioms Kasumi.HeatResponse.scaled_deriv
#print axioms Kasumi.HeatResponse.lap_square_deriv
#print axioms Kasumi.HeatResponse.potential_deriv
#print axioms Kasumi.HeatResponse.endpoint
