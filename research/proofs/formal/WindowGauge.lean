import WindowNested
import WindowOrdered

/-! A sixth-order measurement can be reproduced with three interval
observations at first order. Both uncertainty models use the same history. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Condition.RealCenter Fiber
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {w k : ℚ} {p q r x y z c u K : ℝ}

def notch (w : ℚ) := max 0 (3*w-w^3)

theorem notch_range (hw : 1≤w) : notch w∈Set.Icc (0:ℚ) 2 := by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  linarith only [mul_nonneg (show 0≤w+2 by linarith) (sq_nonneg (w-1))]

theorem nested_condition (h : Fixed D g y₀ α A) (hw : w∈Set.Icc (1:ℚ) 2) :
    Compatible A.points (nested w) ↔ (notch w:ℝ)≤|deviation A| := by
  obtain ⟨x,y,z,hp,hx,hy,hz,h₁,h₂⟩ := in_order D g y₀ α h
  have he := left_or_right hx.2 hz.1 (show (1:ℝ)≤w by exact_mod_cast hw.1) h₁ h₂
  rw [notch,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    max_le_iff,and_iff_right (abs_nonneg _),←he]
  constructor
  · rintro ⟨V,hv,hq⟩
    exact needs_two hw ⟨V,hv.trans hp.symm,hq⟩
  intro hh
  obtain ⟨V,hv,hq⟩ := two_suffice hw.1 hx hy hz hh
  exact ⟨V,hv.trans hp,hq⟩

theorem gauge_same (hw : w∈Set.Icc (1:ℚ) 2) :
    FromRaw (a:=pairRange) D g y₀ α tripleData (nested w) =
    MeasuredPrefix D g y₀ α tripleData [gauge (notch w)] := by
  funext A
  apply propext
  simp only [FromRaw,MeasuredPrefix,List.forall_mem_singleton]
  apply and_congr_right
  intro hn
  apply and_congr_right
  intro hg
  have hf : Fixed D g y₀ α A := ⟨hn,hg⟩
  exact (nested_condition D g y₀ α hf hw).trans
    (gauge_match D g y₀ α hf (notch_range hw.1).1).symm

theorem nested_price (hw : w∈Set.Icc (1:ℚ) 2) (K : ℝ) :
    (Attain D g y₀ α L hL (FromRaw (a:=pairRange) D g y₀ α tripleData (nested w))
       [tripleData.t] K ↔ 2/2205≤K) ∧
    (Physical D g y₀ α L hL (FromRaw (a:=pairRange) D g y₀ α tripleData (nested w))
       [tripleData.t] K ↔ max (2/2205) (108/(488-(notch w:ℝ))-108/490)≤K) := by
  rw [gauge_same D g y₀ α hw]
  exact ⟨ordinary D g y₀ α L hL (notch_range hw.1) K,
    restricted D g y₀ α L hL (notch_range hw.1) K⟩

end Kasumi.Window
#print axioms Kasumi.Window.notch_range
#print axioms Kasumi.Window.nested_condition
#print axioms Kasumi.Window.gauge_same
#print axioms Kasumi.Window.nested_price
