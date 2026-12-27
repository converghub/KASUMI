import WindowArithmetic

/-! Finite decision with no denominator search. If a rational solution
exists and k>1, its width belongs to a known integer grid. Bisect once
per bit of the grid denominator, round the upper endpoint down, then
verify that one rational. For k=1 choose the full width w=2. -/
namespace Kasumi.Window
open RawRank Condition Condition.RealCenter
variable {w k : ℚ} {d : ℕ} {I : Span}

def gridWidth (d : ℕ) (I : Span) : ℚ :=
  (⌊I.2*d⌋ : ℤ)/(d:ℚ)

def proposal (k : ℚ) : ℚ :=
  if k=1 then 2 else
    let d := (gap k).den
    gridWidth d (widths k (d.log2+1))

def exactWidth (k : ℚ) : Option ℚ :=
  let t := proposal k
  if 1≤t ∧ t≤2 ∧ factor t=k then some t else none

theorem grid_width (hd : d=w.den^3) (hw : w∈Set.Icc I.1 I.2)
    (hs : (I.2-I.1)*d<1) : gridWidth d I=w := by
  have hp : (0:ℚ)<d := by
    exact_mod_cast (show 0<d by rw [hd]; exact pow_pos w.den_pos 3)
  let z : ℤ := w.num*w.den^2
  have hz : (z:ℚ)=w*d := by
    have hn := (div_eq_iff (by exact_mod_cast w.den_ne_zero : (w.den:ℚ)≠0)).mp w.num_div_den
    unfold z
    rw [hd,Int.cast_mul,Int.cast_pow,Int.cast_natCast,hn,Nat.cast_pow]
    ring
  have hf : ⌊I.2*d⌋=z := by
    rw [Int.floor_eq_iff,hz]
    refine ⟨mul_le_mul_of_nonneg_right hw.2 hp.le,?_⟩
    linarith only [hs,mul_le_mul_of_nonneg_right hw.1 hp.le]
  rw [gridWidth,hf,hz,mul_div_cancel_right₀ _ hp.ne']

theorem reconstruction (hk : 1<k) (hw : w∈Set.Icc (1:ℚ) 2)
    (hf : factor w=k) : proposal k=w := by
  have hr := factor_range hw
  rw [hf] at hr
  let d := (gap k).den
  obtain ⟨hi,he⟩ := bisect_widths hr (d.log2+1)
  rw [proposal,if_neg hk.ne']
  refine grid_width (cubic_required hw.1 hk hf) (contains_width hi hk hw hf) ?_
  rw [he,div_mul_eq_mul_div,one_mul,div_lt_iff₀ (pow_pos (by norm_num) _),one_mul]
  exact_mod_cast (Nat.lt_log2_self (n:=d))

theorem exact_solution (he : exactWidth k=some w) :
    w∈Set.Icc (1:ℚ) 2 ∧ factor w=k := by
  rw [exactWidth] at he
  split at he
  · rename_i h
    cases he
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  cases he

theorem exact_synthesis (k : ℚ) :
    (exactWidth k).isSome=true ↔ ∃ w∈Set.Icc (1:ℚ) 2, factor w=k := by
  constructor
  · intro h
    obtain ⟨w,he⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w,exact_solution he⟩
  rintro ⟨w,hw,hf⟩
  rcases ((factor_range hw).1.trans hf.le).eq_or_lt with h|h
  · rw [←h]
    norm_num [exactWidth,proposal,factor,premiumAt,notch]
  have he := reconstruction h hw hf
  have ht : 1≤w ∧ w≤2 ∧ factor w=k := ⟨hw.1,hw.2,hf⟩
  rw [exactWidth,he,if_pos ht]
  rfl

theorem midpoint_none : exactWidth (3/2)=none := by
  cases h : exactWidth (3/2) with
  | none => rfl
  | some w =>
    obtain ⟨hw,hf⟩ := exact_solution h
    exact (midpoint_forbidden hw.1 hf).elim

end Kasumi.Window
#print axioms Kasumi.Window.grid_width
#print axioms Kasumi.Window.reconstruction
#print axioms Kasumi.Window.exact_solution
#print axioms Kasumi.Window.exact_synthesis
#print axioms Kasumi.Window.midpoint_none
