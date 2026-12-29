import FreeDichotomy

/- WP 23. A concrete long-window pair. The two measurement identities
are exact rational equalities. All times in the forecast interval are real. -/
noncomputable section
namespace Kasumi.Thermal.Free.Example
open PhaseAffine StiffPhase

def rate (x : ℝ) := -Real.log x / 2
def x₁ : ℝ := 1/4
def x₂ : ℝ := 1/2
def x₃ : ℝ := 65535/65536
def x₄ : ℝ := 18446744073709551615/18446744073709551616

def a : ℝ := 9223090561878032385/226682814268304848273409
def b : ℝ := 556317520557300983722620284005815/6076841716220939333271535949553823159

def L : Fin 4 → ℝ := ![rate x₁,rate x₂,rate x₃,rate x₄]
def curve (x y w : ℝ) (T : ℝ) :=
  w * response (rate x) T + (1-w) * response (rate y) T
def A := curve x₁ x₃ a
def B := curve x₂ x₄ b

theorem clock (x T : ℝ) : response (rate x) T = 1 - Real.exp (Real.log x * T) := by
  rw [response,rate,show -2 * (-Real.log x/2) * T = Real.log x * T by ring]

theorem one {x : ℝ} (hx : 0 < x) : response (rate x) 1 = 1-x := by
  rw [clock,mul_one,Real.exp_log hx]

theorem two {x : ℝ} (hx : 0 < x) : response (rate x) 2 = 1-x^2 := by
  rw [clock,mul_two,Real.exp_add,Real.exp_log hx,pow_two]

theorem same : A 1 = B 1 ∧ A 2 = B 2 := by
  have h₁ : 0 < x₁ := by norm_num [x₁]
  have h₂ : 0 < x₂ := by norm_num [x₂]
  have h₃ : 0 < x₃ := by norm_num [x₃]
  have h₄ : 0 < x₄ := by norm_num [x₄]
  simp only [A,B,curve,one h₁,one h₂,one h₃,one h₄,two h₁,two h₂,two h₃,two h₄]
  norm_num [a,b,x₁,x₂,x₃,x₄]

theorem fast {x T : ℝ} (hx : 0 < x) (hl : x ≤ x₃) (ht : 2^32 ≤ T) :
    1 - 1/65537 ≤ response (rate x) T := by
  have he := Real.log_le_sub_one_of_pos hx
  have hh : Real.log x ≤ -(1/65536) := by unfold x₃ at hl; linarith
  have hm := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ T)
  have hd : 65537 ≤ Real.exp (-(Real.log x*T)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  rw [clock]
  have h : Real.exp (Real.log x*T) ≤ 1/65537 := by
    rw [Real.exp_neg] at hd
    have hk := mul_le_mul_of_nonneg_right hd (Real.exp_pos (Real.log x*T)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hk
    linarith
  linarith

theorem slow {T : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 2^48) : response (rate x₄) T ≤ 1/32768 := by
  have hh := Real.log_le_sub_one_of_pos (show 0 < x₄⁻¹ by unfold x₄; positivity)
  rw [Real.log_inv] at hh
  have hn : -(1/9223372036854775808) ≤ Real.log x₄ := by
    unfold x₄ at *
    norm_num at hh
    linarith
  rw [clock]
  linarith [Real.add_one_le_exp (Real.log x₄*T),mul_le_mul_of_nonneg_right hn ht]

theorem gap {T : ℝ} (ht : 2^32 ≤ T) (ht' : T ≤ 2^48) : 9998/10000 < A T - B T := by
  have ha : 0 ≤ a := by norm_num [a]
  have ha' : 0 ≤ 1-a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hb' : 0 ≤ 1-b := by norm_num [b]
  have h₁ := fast (show 0 < x₁ by norm_num [x₁]) (by norm_num [x₁,x₃]) ht
  have h₂ : response (rate x₂) T ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have h₃ := fast (show 0 < x₃ by norm_num [x₃]) le_rfl ht
  have h₄ := slow (by linarith) ht'
  have h₅ : b < 1/10000 := by norm_num [b]
  unfold A B curve
  linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    mul_le_mul_of_nonneg_left h₃ ha', mul_le_mul_of_nonneg_left h₄ hb',h₅]

theorem compact_curve {x y w : ℝ} (hx : rate x ∈ Set.range L) (hy : rate y ∈ Set.range L)
    (hw : w ∈ Set.Icc (0:ℝ) 1) : Sparse 2 (Set.range L) (curve x y w) := by
  refine ⟨![rate x,rate y],![w,1-w],?_,⟨?_,?_⟩,fun _ _ => ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
  · intro i
    fin_cases i
    · exact hw.1
    · exact sub_nonneg.mpr hw.2
  · simp [Fin.sum_univ_two]
  · simp [curve,signal,dot,Fin.sum_univ_two]

theorem physical_pair :
    ∃ k, Design L k ∧ ∀ (g : Phase (Fin 4) → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
      ∃ u v, SparseFlow 2 L g M k u ∧ SparseFlow 2 L g M k v ∧ read g u = read g v ∧
        ∀ x, cumulative k u x 1 = cumulative k v x 1 ∧
          cumulative k u x 2 = cumulative k v x 2 ∧
          ∀ T : ℝ, 2^32 ≤ T → T ≤ 2^48 →
            9998/10000 < cumulative k u x T - cumulative k v x T := by
  have hpos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < rate x :=
    div_pos (neg_pos.mpr (Real.log_neg hx.1 hx.2)) zero_lt_two
  have hL : ∀ i, 0 < L i := by
    intro i
    fin_cases i <;> simp [L] <;> apply hpos <;> norm_num [x₁,x₂,x₃,x₄]
  have hA : Sparse 2 (Set.range L) A :=
    compact_curve ⟨0,rfl⟩ ⟨2,rfl⟩ (by norm_num [a])
  have hB : Sparse 2 (Set.range L) B :=
    compact_curve ⟨1,rfl⟩ ⟨3,rfl⟩ (by norm_num [b])
  obtain ⟨k,hk⟩ := design L hL
  refine ⟨k,hk,fun g M hc hM => ?_⟩
  obtain ⟨u,v,hu,hv,hr,h⟩ := sparse_twins hk hc hM hA hB
  refine ⟨u,v,hu,hv,hr,fun x => ?_⟩
  have h₁ := h x 1 zero_le_one
  have h₂ := h x 2 zero_le_two
  rw [h₁.1,h₁.2,h₂.1,h₂.2]
  refine ⟨same.1,same.2,fun T ht ht' => ?_⟩
  have hT := h x T (by linarith)
  rw [hT.1,hT.2]
  exact gap ht ht'

end Kasumi.Thermal.Free.Example
end
#print axioms Kasumi.Thermal.Free.Example.clock
#print axioms Kasumi.Thermal.Free.Example.one
#print axioms Kasumi.Thermal.Free.Example.two
#print axioms Kasumi.Thermal.Free.Example.same
#print axioms Kasumi.Thermal.Free.Example.fast
#print axioms Kasumi.Thermal.Free.Example.slow
#print axioms Kasumi.Thermal.Free.Example.gap
#print axioms Kasumi.Thermal.Free.Example.compact_curve
#print axioms Kasumi.Thermal.Free.Example.physical_pair

def main : IO Unit := do
  IO.println "Two exact matches, two modes per flow, 65 phases."
  IO.println "Lean proves the normalized gap exceeds 0.9998 throughout [2^32, 2^48]."
