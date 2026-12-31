import ImpactQuadraticThreshold

/-! Two distinct feasible energies generate strictly feasible intermediate jets. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


variable {a b p q : ℝ}

theorem strict_mix (z : Row) (hk : 0 < z.k) (hd : z.d ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hlt : L < H)
    (hl : 0 ≤ eval z L r) (hh : 0 ≤ eval z H s) :
    0 < eval z (a*L+b*H) (a • r + b • s) := by
  have hid : eval z (a*L+b*H) (a • r + b • s) =
      a*eval z L r+b*eval z H s+z.k/2*a*b*normSq (r-s) := by
    simp only [eval,normSq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
    rw [show b = 1-a by linarith]
    ring
  rw [hid]
  have hn := norm_nonneg (r-s)
  by_cases he : r = s
  · subst s
    have hne : eval z L r ≠ eval z H r := by
      intro h
      apply (mul_ne_zero hd (sub_ne_zero.mpr hlt.ne))
      unfold eval at h
      linarith
    apply add_pos_of_pos_of_nonneg _ (by positivity)
    rcases hl.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hb (lt_of_le_of_ne hh
        (by rw [h]; exact hne)))
    exact add_pos_of_pos_of_nonneg (mul_pos ha h) (by positivity)
  have hp : 0 < normSq (r-s) := by
    simp only [normSq,Prod.fst_sub,Prod.snd_sub]
    by_cases h : r.1 = s.1
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
        (sub_ne_zero.mpr (fun h' => he (Prod.ext h h'))))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem sensor_mix (ht : 0 < t) (hlt : L < H)
    (hl : Feasible (sensor t τ σ p q A) L r) (hh : Feasible (sensor t τ σ p q A) H s)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (i : ι) (c : Bool) :
    0 < eval (sensor t τ σ p q A (.inl (i,c))) (a*L+b*H) (a • r + b • s) := by
  refine strict_mix _ ?_ ?_ ha hb hab hlt (hl _) (hh _)
  · cases c <;> exact ht
  cases c <;> norm_num [sensor,lower,upper]

theorem sensor_axes (hl : Feasible (sensor t τ σ p q A) L r) : p ≤ r.1 ∧ q ≤ r.2 :=
  ⟨sub_nonneg.mp ((threshold_rows (u := L) (r := r) (p := p) (q := q)).1 ▸ hl (.inr false)),
    sub_nonneg.mp ((threshold_rows (u := L) (r := r) (p := p) (q := q)).2 ▸ hl (.inr true))⟩

theorem strict_between [Finite ι] (ht : 0 < t)
    (hl : Feasible (sensor t τ σ p q A) L r) (hh : Feasible (sensor t τ σ p q A) H s)
    (hu : u ∈ Ioo L H) : Strict (sensor t τ σ p q A) u := by
  have hlt := hu.1.trans hu.2
  let a := (H-u)/(H-L)
  let b := (u-L)/(H-L)
  have hd := sub_pos.mpr hlt
  have ha := div_pos (sub_pos.mpr hu.2) hd
  have hb := div_pos (sub_pos.mpr hu.1) hd
  have hab : a+b=1 := by unfold a b; field_simp
  let x := a • r + b • s
  have hm : a*L+b*H=u := by unfold a b; field_simp; ring
  have hh' (i : ι × Bool) : 0 < eval (sensor t τ σ p q A (.inl i)) u x := by
    rw [← hm]
    exact sensor_mix ht hlt hl hh ha hb hab i.1 i.2
  have he (i : ι × Bool) :
      ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < eval (sensor t τ σ p q A (.inl i)) u (x.1+ε,x.2+ε) := by
    have hc : Continuous (fun ε => eval (sensor t τ σ p q A (.inl i)) u (x.1+ε,x.2+ε)) := by
      simp only [eval,normSq]
      fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hh' i))
  have hE : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hf⟩ := (hE.and
    ((eventually_all.mpr he).filter_mono nhdsWithin_le_nhds)).exists
  have weighted {a b u v w : ℝ} (h : a+b=1) (ha : 0 < a) (hb : 0 < b)
      (h1 : w ≤ u) (h2 : w ≤ v) : w < a*u+b*v+ε := by
    have hh := add_le_add (mul_le_mul_of_nonneg_left h1 ha.le) (mul_le_mul_of_nonneg_left h2 hb.le)
    rw [←add_mul,h,one_mul] at hh
    exact lt_add_of_le_of_pos hh hε
  refine ⟨(x.1+ε,x.2+ε),?_⟩
  rintro (i|(_|_))
  · exact hf i
  · change 0 < eval (threshold p q false) u _
    rw [threshold_rows.1,sub_pos]
    exact weighted hab ha hb (sensor_axes hl).1 (sensor_axes hh).1
  · change 0 < eval (threshold p q true) u _
    rw [threshold_rows.2,sub_pos]
    exact weighted hab ha hb (sensor_axes hl).2 (sensor_axes hh).2

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.strict_mix
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_mix
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_axes
#print axioms Kasumi.Impact.Envelope.Quadratic.strict_between
