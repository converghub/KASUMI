import release_medium
import release_fan
import release_lax

/-! Selection among arbitrary finite lists of strict single-family shocks.
The water and solid are coupled only by the physical matching conditions
of pressure and velocity. Neither a pressure bracket nor a pattern of
one front on either side is imposed. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

structure Scattering (p u : ℝ) (left right : List Front) : Prop where
  positive : 1 ≤ p
  water_join : joined lake ⟨water,p,u⟩ left
  solid_join : joined ⟨solid,p,u⟩ far right
  water_order : ∃ l, ordered 1 l left
  solid_order : ordered 1 0 right
  water_waves : ClassicalFan (fun a => -cw (stretch a)) left
  solid_waves : ClassicalFan (fun a => sound (stretch a)) right

theorem empty_wave {c : Trace → ℝ} {fs : List Front} {a : Trace} {z : ℝ}
    (hj : joined a a fs) (ho : ordered 1 z fs) (hc : ClassicalFan c fs) : fs = [] := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    obtain ⟨h₀,_,hr,hl⟩ := hc f List.mem_cons_self
    cases fs with
    | nil =>
      simp only [joined] at hj
      rw [hj.2,hj.1] at hr
      exact (not_lt_of_ge hl.le hr).elim
    | cons g gs =>
      obtain ⟨h₁,_,_,hg⟩ := hc g (List.mem_cons_of_mem f List.mem_cons_self)
      simp only [joined] at hj
      simp only [ordered,point,h₀,h₁,mul_one,zero_add] at ho
      rw [hj.2.1] at hr
      exact (not_lt_of_ge ho.2.1 (hg.trans hr)).elim

theorem fan_unique {c : ℝ → ℝ} {l r : List Front} {a b : Trace} {y z : ℝ}
    (hj : joined a b l) (ho : ordered 1 y l) (hc : ClassicalFan (fun v => c (stretch v)) l)
    (kj : joined a b r) (ko : ordered 1 z r) (kc : ClassicalFan (fun v => c (stretch v)) r) :
    l = r := by
  by_cases h : a = b
  · subst b
    exact (empty_wave hj ho hc).trans (empty_wave kj ko kc).symm
  obtain ⟨f,rfl,fl,fr,fo,hf,hr,hl⟩ := one_wave h hj ho hc
  obtain ⟨g,rfl,gl,gr,go',hg,_,_⟩ := one_wave h kj ko kc
  have hd : stretch f.l ≠ stretch f.r := by
    rw [fl,fr]
    intro e
    exact (ne_of_lt (hr.trans hl)) (congrArg c e.symm)
  rw [front_unique hf hg (fl.trans gl.symm) (fr.trans gr.symm) (fo.trans go'.symm) hd]

variable {p u q v : ℝ} {l r s t : List Front}

theorem water_relation (h : Scattering p u l r) : u = -jump water 1 p ∧ u ≤ 0 := by
  have hj : 0 ≤ jump water 1 p := Real.sqrt_nonneg _
  suffices he : u = -jump water 1 p from ⟨he,he.trans_le (neg_nonpos.mpr hj)⟩
  by_cases hn : lake = (⟨water,p,u⟩ : Trace)
  · have hp : 1 = p := congrArg Trace.p hn
    have hu : 0 = u := congrArg Trace.u hn
    rw [← hp,← hu,jump_self,neg_zero]
  obtain ⟨z,ho⟩ := h.water_order
  obtain ⟨f,_,hl,hr,_,hf,_,hd⟩ := one_wave hn h.water_join ho h.water_waves
  have hs := jump_square hf (by rw [hl,hr]; rfl)
  have hk := hf.kin
  rw [hl,hr] at hs hk
  have hd' : f.d ≤ 0 := hd.le.trans (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hx : J water p ≤ J water 1 :=
    (J_falls water).antitoneOn (le_refl (1:ℝ)) h.positive h.positive
  change -u + 0 = f.d * (J water p - J water 1) at hk
  have hu : u ≤ 0 := by
    linarith only [hk,mul_nonneg_of_nonpos_of_nonpos hd' (sub_nonpos.mpr hx)]
  change water.rho * (0-u)^2 = (1-p)*(J water p - J water 1) at hs
  have he : water.rho * u^2 = water.rho * (jump water 1 p)^2 := by
    rw [jump_sq water le_rfl h.positive]
    linear_combination hs
  have eq := mul_left_cancel₀ water.density.ne' he
  nlinarith only [hu,hj,eq]

theorem solid_relation (h : Scattering p u l r) :
    p < P x ∧ x < J solid p ∧ solid.rho * (U-u)^2 = (P x-p)*(J solid p-x) := by
  have hu : u < U := (water_relation h).2.trans_lt (by norm_num [U])
  have hn : (⟨solid,p,u⟩ : Trace) ≠ far := fun e => hu.ne (congrArg Trace.u e)
  obtain ⟨f,_,hl,hr,_,hf,hd,_⟩ := one_wave hn h.solid_join h.solid_order h.solid_waves
  have hs := jump_square hf (by rw [hl,hr]; rfl)
  have hk := hf.kin
  rw [hl,hr] at hs hk
  have hd' : 0 < f.d := lt_of_le_of_lt (Real.sqrt_nonneg _) hd
  change -U + u = f.d * (J solid (P x) - J solid p) at hk
  change solid.rho * (u-U)^2 = (p-P x)*(J solid (P x) - J solid p) at hs
  rw [recovered start_stretch] at hk hs
  have hx : x < J solid p := by
    apply lt_of_not_ge
    intro hle
    linarith only [hk,hu,mul_nonneg hd'.le (sub_nonneg.mpr hle)]
  refine ⟨?_,hx,?_⟩
  · apply lt_of_not_ge
    intro hle
    have hJ := (J_falls solid).antitoneOn (load start_stretch) h.positive hle
    rw [recovered start_stretch] at hJ
    exact not_le_of_gt hx hJ
  · linear_combination hs

theorem pressure_le (h : Scattering p u l r) (k : Scattering q v s t) : p ≤ q := by
  apply le_of_not_gt
  intro hqp
  have huv : u < v := by
    rw [(water_relation h).1,(water_relation k).1]
    exact neg_lt_neg (jump_rises water le_rfl k.positive h.positive hqp)
  have hv : v < U := (water_relation k).2.trans_lt (by norm_num [U])
  have hs := mul_lt_mul_of_pos_left (pow_lt_pow_left₀
    (sub_lt_sub_left huv U) (sub_pos.mpr hv).le (by decide : 2 ≠ 0)) solid.density
  obtain ⟨_,hx,he⟩ := solid_relation h
  obtain ⟨hq,_,ke⟩ := solid_relation k
  rw [he,ke] at hs
  have hj := J_falls solid k.positive h.positive hqp
  exact not_le_of_gt hs (mul_le_mul (sub_le_sub_left hqp.le _) (sub_le_sub_right hj.le _)
    (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hq.le))

theorem selection (h : Scattering p u l r) (k : Scattering q v s t) :
    p = q ∧ u = v ∧ l = s ∧ r = t := by
  obtain rfl := le_antisymm (pressure_le h k) (pressure_le k h)
  obtain rfl := (water_relation h).1.trans (water_relation k).1.symm
  obtain ⟨a,ha⟩ := h.water_order
  obtain ⟨b,hb⟩ := k.water_order
  exact ⟨rfl,rfl,
    fan_unique (c := fun j => -cw j) h.water_join ha h.water_waves k.water_join hb k.water_waves,
    fan_unique (c := sound) h.solid_join h.solid_order h.solid_waves
      k.solid_join k.solid_order k.solid_waves⟩

end Kasumi.Release
end
#print axioms Kasumi.Release.empty_wave
#print axioms Kasumi.Release.fan_unique
#print axioms Kasumi.Release.water_relation
#print axioms Kasumi.Release.solid_relation
#print axioms Kasumi.Release.pressure_le
#print axioms Kasumi.Release.selection
