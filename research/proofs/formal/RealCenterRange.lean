import RealCenterExtremal

/-! Sharp comparison for any admissible observation and time. The one-fold and two-fold costs have exact geometric criteria. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K R c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)

include h he w
theorem exact_range :
    ∃ J, (∀ K, Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S) H K ↔ J≤K) ∧
      risk o a H.sum l u≤J ∧ J≤2*risk o a H.sum l u ∧
      (0<slopeAt o a H.sum →
        (J=risk o a H.sum l u ↔ Legal (matrices o) S (limitsQ o) (harmonic l u)) ∧
        (J=2*risk o a H.sum l u ↔
          ∀ y, Legal (matrices o) S (limitsQ o) y → y=l ∨ y=u)) := by
  obtain ⟨hl,hv⟩ := broad_factor h he (allowed_time w).1
  obtain ⟨x,hx,hp⟩ := optimal_train D g y₀ α L hL h he w
  have hh := between_extrema he hx
  have hn := loss_bounds hl hh hv
  refine ⟨_,hp,hn.1,hn.2,fun hc => ?_⟩
  have hu := hl.trans_le (ordered he)
  have hm : ∀ y, Legal (matrices o) S (limitsQ o) y →
      price o a H.sum l u x≤price o a H.sum l u y := fun y hy =>
    (hp _).mp ((feasible_cost D g y₀ α L hL h he w _).mpr ⟨y,hy,le_rfl⟩)
  constructor
  · constructor
    · intro hq
      rwa [←(mean_eq hl hu (hl.trans_le hh.1) hc).mp hq]
    intro hy
    have hy₀ := hl.trans_le (between_extrema he hy).1
    exact le_antisymm ((hm _ hy).trans ((mean_eq hl hu hy₀ hc).mpr rfl).le) hn.1
  constructor
  · intro hq y hy
    have hb := between_extrema he hy
    have hw : ¬y∈Set.Ioo l u :=
      fun hs => (not_lt.mpr (hq.ge.trans (hm _ hy))) ((loss_strict hl hb hc).mpr hs)
    exact or_iff_not_imp_left.mpr fun h₁ =>
      le_antisymm hb.2 (not_lt.mp fun h₂ => hw ⟨lt_of_le_of_ne hb.1 (Ne.symm h₁),h₂⟩)
  intro hy
  exact le_antisymm hn.2 (not_lt.mp fun h₁ =>
    (hy _ hx).elim (fun heq => ((loss_strict hl hh hc).mp h₁).1.ne heq.symm)
      (fun heq => ((loss_strict hl hh hc).mp h₁).2.ne heq))

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.exact_range
