import ImpactFanProfile

/-! Finite expansion of a stiffened gas. The pressure change d is signed.
The terminal fluid has the initial entropy and lower positive effective
pressure. Its sound speed gives the right edge of the fan. -/
noncomputable section
namespace Kasumi.Impact.Fan

variable (a : Fluid) (u : ℝ) {d : ℝ}

def tau (d : ℝ) := 1 + d / a.P
def alpha := (a.g.γ - 1) / (2 * a.g.γ)
def cStar (d : ℝ) := a.c * tau a d ^ alpha a
def uStar (d : ℝ) := u - 2 * a.c / (a.g.γ - 1) * (tau a d ^ alpha a - 1)
def rhoStar (d : ℝ) := a.ρ * tau a d ^ (1 / a.g.γ)
def tail (d : ℝ) := uStar a u d - cStar a d

theorem tau_eq (d : ℝ) : tau a d = (a.P + d) / a.P := by
  rw [tau,add_div,div_self a.P_pos.ne']

theorem tau_pos (hd : -a.P < d) : 0 < tau a d := by
  rw [tau_eq]
  exact div_pos (by linarith) a.P_pos

theorem tau_lt (hd : d < 0) : tau a d < 1 := by
  rw [tau_eq]
  exact (div_lt_one a.P_pos).mpr (by linarith)

theorem alpha_pos : 0 < alpha a :=
  div_pos (sub_pos.mpr a.g.exponent) (mul_pos (by norm_num) (zero_lt_one.trans a.g.exponent))

theorem cStar_pos (hd : -a.P < d) : 0 < cStar a d :=
  mul_pos a.c_pos (Real.rpow_pos_of_pos (tau_pos a hd) _)

theorem rhoStar_pos (hd : -a.P < d) : 0 < rhoStar a d :=
  mul_pos a.density (Real.rpow_pos_of_pos (tau_pos a hd) _)

theorem expansion (hd : -a.P < d) (hn : d < 0) :
    cStar a d < a.c ∧ rhoStar a d < a.ρ ∧ u < uStar a u d := by
  have h := Real.rpow_lt_one (tau_pos a hd).le (tau_lt a hn) (alpha_pos a)
  have k := Real.rpow_lt_one (tau_pos a hd).le (tau_lt a hn)
    (one_div_pos.mpr (zero_lt_one.trans a.g.exponent))
  refine ⟨mul_lt_of_lt_one_right a.c_pos h,mul_lt_of_lt_one_right a.density k,?_⟩
  have m := div_pos (mul_pos (show (0:ℝ) < 2 by norm_num) a.c_pos) (sub_pos.mpr a.g.exponent)
  unfold uStar
  linarith only [mul_neg_of_pos_of_neg m (sub_neg.mpr h)]

theorem ordered (hd : -a.P < d) (hn : d < 0) :
    head a u < tail a u d ∧ tail a u d < uStar a u d := by
  obtain ⟨h,_,k⟩ := expansion a u hd hn
  exact ⟨sub_lt_sub k h,sub_lt_self _ (cStar_pos a hd)⟩

theorem head_values :
    C a u (head a u) = a.c ∧ v a u (head a u) = u ∧
    rho a u (head a u) = a.ρ ∧ P a u (head a u) = a.P := by
  have h : C a u (head a u) = a.c := by simp [C]
  refine ⟨h,?_,?_,?_⟩
  · rw [v,h,head,sub_add_cancel]
  · rw [rho,ratio,h,div_self a.c_pos.ne',Real.one_rpow,mul_one]
  · rw [P,ratio,h,div_self a.c_pos.ne',Real.one_rpow,mul_one]

theorem C_tail (d : ℝ) : C a u (tail a u d) = cStar a d := by
  have h := sub_pos.mpr a.g.exponent
  have k : 0 < a.g.γ + 1 := by linarith [a.g.exponent]
  unfold C beta tail uStar cStar head
  field_simp
  ring

theorem tail_values (hd : -a.P < d) :
    v a u (tail a u d) = uStar a u d ∧
    rho a u (tail a u d) = rhoStar a d ∧ P a u (tail a u d) = a.P + d := by
  have ht := tau_pos a hd
  have hg := zero_lt_one.trans a.g.exponent
  have h := sub_pos.mpr a.g.exponent
  have hr : ratio a u (tail a u d) = tau a d ^ alpha a := by
    rw [ratio,C_tail,cStar,mul_div_cancel_left₀ _ a.c_pos.ne']
  refine ⟨?_,?_,?_⟩
  · rw [v,C_tail,tail,sub_add_cancel]
  · have he : alpha a * (2 / (a.g.γ - 1)) = 1 / a.g.γ := by
      rw [alpha]
      field_simp
      ring
    rw [rho,hr,←Real.rpow_mul ht.le,he,rhoStar]
  · have he : alpha a * (2 * a.g.γ / (a.g.γ - 1)) = 1 := by
      rw [alpha]
      field_simp
    rw [P,hr,←Real.rpow_mul ht.le,he,Real.rpow_one,tau_eq,mul_div_cancel₀ _ a.P_pos.ne']

theorem C_pos (hd : -a.P < d) {s : ℝ} (hs : s ≤ tail a u d) : 0 < C a u s := by
  have h := (C_decreasing a u).antitone hs
  rw [C_tail] at h
  exact (cStar_pos a hd).trans_le h

def terminal (d : ℝ) (hd : -a.P < d) : Fluid where
  g := a.g
  ρ := rhoStar a d
  p := a.p + d
  density := rhoStar_pos a hd
  pressure := by unfold Fluid.P at hd; linarith

theorem terminal_P (hd : -a.P < d) : (terminal a d hd).P = a.P + d := by
  change (a.p + d) + a.g.pInf = (a.p + a.g.pInf) + d
  ring

theorem terminal_c (hd : -a.P < d) : (terminal a d hd).c = cStar a d := by
  have h := sound a 0 (C_pos a 0 hd le_rfl)
  obtain ⟨_,hr,hP⟩ := tail_values a 0 hd
  rw [hr,hP,C_tail] at h
  have hs : (terminal a d hd).c ^ 2 = cStar a d ^ 2 := by
    rw [Fluid.c_sq,Fluid.A,terminal_P,div_eq_iff (terminal a d hd).density.ne',mul_comm (cStar a d ^ 2)]
    exact h.symm
  nlinarith [(terminal a d hd).c_pos,cStar_pos a hd]

end Kasumi.Impact.Fan
#print axioms Kasumi.Impact.Fan.tau_eq
#print axioms Kasumi.Impact.Fan.tau_pos
#print axioms Kasumi.Impact.Fan.tau_lt
#print axioms Kasumi.Impact.Fan.alpha_pos
#print axioms Kasumi.Impact.Fan.cStar_pos
#print axioms Kasumi.Impact.Fan.rhoStar_pos
#print axioms Kasumi.Impact.Fan.expansion
#print axioms Kasumi.Impact.Fan.ordered
#print axioms Kasumi.Impact.Fan.head_values
#print axioms Kasumi.Impact.Fan.C_tail
#print axioms Kasumi.Impact.Fan.tail_values
#print axioms Kasumi.Impact.Fan.C_pos
#print axioms Kasumi.Impact.Fan.terminal_P
#print axioms Kasumi.Impact.Fan.terminal_c
