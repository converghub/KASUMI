import WindowGauge

/-! The extra cost of realizability, as a rational function of a window width. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Condition.RealCenter Fiber
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {w x y k l u : ℚ}

def premiumAt (v : ℚ) := 243*(2+v)/(488-v)

def factor (w : ℚ) := max 1 (premiumAt (notch w))

theorem factor_price (hw : w∈Set.Icc (1:ℚ) 2) (K : ℝ) :
    (Attain D g y₀ α L hL (FromRaw (a:=pairRange) D g y₀ α tripleData (nested w))
       [tripleData.t] K ↔ 2/2205≤K) ∧
    (Physical D g y₀ α L hL (FromRaw (a:=pairRange) D g y₀ α tripleData (nested w))
       [tripleData.t] K ↔ (factor w:ℝ)*(2/2205)≤K) := by
  obtain ⟨h,h'⟩ := nested_price D g y₀ α L hL hw K
  have hb : (notch w:ℝ)≤2 := by exact_mod_cast (notch_range hw.1).2
  have hd : (0:ℝ)<488-notch w := by linarith only [hb]
  refine ⟨h,?_⟩
  rw [h',factor,Rat.cast_max,Rat.cast_one,max_mul_of_nonneg _ _ (by norm_num : (0:ℝ)≤2/2205),
    one_mul]
  have he : (premiumAt (notch w):ℝ)*(2/2205)=108/(488-(notch w:ℝ))-108/490 := by
    simp only [premiumAt,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
    field_simp
    ring
  rw [he]

theorem factor_gap (hw : 1≤w) (hk : 1<k) :
    factor w = k ↔ 3*w-w^3=RealCenter.gap k := by
  have hd : 0<488-notch w := by linarith only [(notch_range hw).2]
  have hk' : 0<243+k := by linarith only [hk]
  have hg : 0<RealCenter.gap k := div_pos (by linarith only [hk]) hk'
  have he : premiumAt (notch w)=k ↔ notch w=RealCenter.gap k := by
    rw [premiumAt,div_eq_iff hd.ne',RealCenter.gap,eq_div_iff hk'.ne']
    constructor <;> intro h <;> linarith only [h]
  unfold factor
  constructor
  · intro h
    have h' : premiumAt (notch w)=k := by
      rcases le_total 1 (premiumAt (notch w)) with hl|hl
      · rwa [max_eq_right hl] at h
      rw [max_eq_left hl] at h
      exact (hk.ne h).elim
    have hn := he.mp h'
    have hp : 0<notch w := hn.symm ▸ hg
    rw [notch,lt_max_iff] at hp
    rw [notch,max_eq_right (hp.resolve_left (lt_irrefl _)).le] at hn
    exact hn
  intro h
  have hn : notch w=RealCenter.gap k := by rw [notch,h,max_eq_right hg.le]
  rw [he.mpr hn,max_eq_right hk.le]

theorem width_difference (hl : 1≤l) (hu : u≤2) (hle : l≤u) :
    notch u≤notch l ∧ notch l-notch u≤9*(u-l) := by
  have hn : 0≤l := by linarith only [hl]
  have hm : 0≤u := hn.trans hle
  have h₀ : 3≤l^2+l*u+u^2 := by
    have h := mul_le_mul hl (hl.trans hle) (by norm_num) hn
    nlinarith only [h,hl,hl.trans hle]
  have h₁ : l^2+l*u+u^2≤12 := by
    have h := mul_le_mul (hle.trans hu) hu hm (by norm_num)
    nlinarith only [h,hu,hle.trans hu,hn,hm]
  have he : (3*l-l^3)-(3*u-u^3)=(u-l)*(l^2+l*u+u^2-3) := by ring
  have hs : 3*u-u^3≤3*l-l^3 := sub_nonneg.mp (he.symm ▸
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h₀))
  refine ⟨max_le_max_left _ hs,?_⟩
  have hd : (3*l-l^3)-(3*u-u^3)≤9*(u-l) := by
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁]) (sub_nonneg.mpr hle)
  rw [sub_le_iff_le_add,notch,notch,max_le_iff]
  have hv := le_max_left (0:ℚ) (3*u-u^3)
  have hw := le_max_right (0:ℚ) (3*u-u^3)
  constructor <;> linarith only [hle,hd,hv,hw]

theorem price_difference (hx : x≤y) (hy : y≤2) :
    premiumAt x≤premiumAt y ∧ premiumAt y-premiumAt x≤5/9*(y-x) := by
  have ha : 0<488-x := by linarith only [hx,hy]
  have hb : 0<488-y := by linarith only [hy]
  have hd : 486*486≤(488-x)*(488-y) :=
    mul_le_mul (by linarith only [hx,hy]) (by linarith only [hy]) (by norm_num) ha.le
  have he : premiumAt y-premiumAt x=119070*(y-x)/((488-x)*(488-y)) := by
    unfold premiumAt
    field_simp
    ring
  have hp := sub_nonneg.mpr hx
  refine ⟨sub_nonneg.mp ?_,?_⟩
  · rw [he]
    exact div_nonneg (mul_nonneg (by norm_num) hp) (mul_pos ha hb).le
  rw [he,div_le_iff₀ (mul_pos ha hb),mul_right_comm (5/9:ℚ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd]) hp

theorem factor_difference (hl : 1≤l) (hu : u≤2) (hle : l≤u) :
    factor u≤factor l ∧ factor l-factor u≤5*(u-l) := by
  obtain ⟨ha,hb⟩ := width_difference hl hu hle
  obtain ⟨hc,hd⟩ := price_difference ha (notch_range hl).2
  refine ⟨max_le_max_left _ hc,?_⟩
  rw [sub_le_iff_le_add,factor,factor,max_le_iff]
  have hv := le_max_left (1:ℚ) (premiumAt (notch u))
  have hw := le_max_right (1:ℚ) (premiumAt (notch u))
  constructor <;> linarith only [hle,hb,hd,hv,hw]

theorem factor_range (hw : w∈Set.Icc (1:ℚ) 2) :
    factor w∈Set.Icc (1:ℚ) 2 := by
  refine ⟨le_max_left _ _,(factor_difference le_rfl hw.2 hw.1).1.trans ?_⟩
  norm_num [factor,premiumAt,notch]

theorem real_notches :
    (fun x : ℝ => max 0 (3*x-x^3)) '' Set.Icc 1 2 = Set.Icc 0 2 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
    linarith only [mul_nonneg (show 0≤x+2 by linarith only [hx.1]) (sq_nonneg (x-1))]
  have hc : Continuous (fun x : ℝ => max 0 (3*x-x^3)) :=
    continuous_const.max ((continuous_const.mul continuous_id).sub (continuous_id.pow 3))
  have hi := intermediate_value_Icc' (by norm_num : (1:ℝ)≤2) hc.continuousOn
  norm_num at hi
  exact hi

end Kasumi.Window
#print axioms Kasumi.Window.factor_price
#print axioms Kasumi.Window.factor_gap
#print axioms Kasumi.Window.width_difference
#print axioms Kasumi.Window.price_difference
#print axioms Kasumi.Window.factor_difference
#print axioms Kasumi.Window.factor_range
#print axioms Kasumi.Window.real_notches
