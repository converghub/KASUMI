import ExtraLowerCaps

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
namespace Design
variable {D : Design} {d e : ℝ} {p : ℕ}
variable (K : Fleet D d) (A : Finset Tile) (J : Controls K A)
variable (v : D.Valid)
  (S : ∀ j, Survey (K j).H (D.L.guide j) D.L.n e)
  (hb : Layout.bill K A < 1) (hs : ∀ j, (S j).invoice A < 1)
  (hz : |drift 128 64 A.card| ≤ D.L.z)


def rowFlux (y x : ℕ) := smoothH K A J y (min x (2*512-x))
def colFlux (y x : ℕ) := if x < 512 then smoothV K A J y x else -smoothV K A J y (2*512-1-x)

include v
theorem observation {y x : ℕ} (hy : y < 1024) (hx : x < 512) :
    |D.L.obs A y x| ≤ 1 := by
  rw [Layout.obs,abs_mul,abs_mul,abs_of_nonneg (ypos v y),abs_of_nonneg (amp_pos v x)]
  have hn : |signs A ((y:Fin 128),(x:Fin 64))| = 1 := by unfold signs; split <;> simp
  rw [hn,mul_one]
  exact mul_le_one₀ (v.scanY y hy.le).1 (amp_pos v x) (v.scanX x hx.le).small

include J hb hs hz in
theorem eligible : Input (unitGrid (2*512) (2*512)) (D.L.reports A) := by
  have hu (y : ℕ) (_ : y < 2*512) :
      rowFlux K A J y 0 = 0 ∧ rowFlux K A J y (2*512) = 0 := by
    simp [rowFlux,west K A J v]
  have hv (x : ℕ) (_ : x < 2*512) :
      colFlux K A J 0 x = 0 ∧ colFlux K A J (2*512) x = 0 := by
    simp [colFlux,(ends K A J v _).1,(ends K A J v _).2]
  refine ⟨⟨Cone.field (rowFlux K A J) (colFlux K A J),?_,?_⟩,?_⟩
  · rintro (⟨y,x⟩|⟨y,x⟩)
    · exact capH K A J v S hb hs hz y.isLt
        (show min (x.val+1) (2*512-(x.val+1)) ≤ 512 by omega)
    change |colFlux K A J (y.val+1) x.val| ≤ 1
    unfold colFlux
    split
    · exact capV K A J v hz y.isLt (by omega)
    rw [abs_neg]
    exact capV K A J v hz y.isLt (by omega)
  · funext i
    rw [Cone.field_div _ _ hu hv]
    simp only [rowFlux,colFlux,Layout.reports,mirror,halfMap]
    by_cases h : i.2.val < 512
    · rw [min_eq_left (show i.2.val+1 ≤ 2*512-(i.2.val+1) by omega),
        min_eq_left (show i.2.val ≤ 2*512-i.2.val by omega),
        min_eq_left (show i.2.val ≤ 2*512-1-i.2.val by omega)]
      simp only [if_pos h,flow_step K A J v]
    have hi := i.2.isLt
    rw [min_eq_right (show 2*512-(i.2.val+1) ≤ i.2.val+1 by omega),
      min_eq_right (show 2*512-i.2.val ≤ i.2.val by omega),
      min_eq_right (show 2*512-1-i.2.val ≤ i.2.val by omega),
      show 2*512-(i.2.val+1) = 2*512-1-i.2.val by omega,
      show 2*512-i.2.val = 2*512-1-i.2.val+1 by omega]
    simp only [if_neg h,← flow_step K A J v]
    ring
  intro i
  have h := observation A v (halfMap i).1.isLt (halfMap i).2.isLt
  unfold Layout.reports mirror
  split
  · exact h
  rwa [abs_neg]

include K in
theorem goal :
    total (slab (2*512) (2*512) 512) (D.L.reports A) = D.L.goal A.card := by
  rw [Layout.reports,mirror_total (by decide : 0 < 512),Fintype.sum_prod_type]
  simp only [← Layout.field_step K A,sum_add_distrib]
  have hr (y : Fin (2*512)) :
      (∑ x : Fin 512, (Layout.H K A y.val (x.val+1) - Layout.H K A y.val x.val)) =
        D.L.η*drift 128 64 A.card*D.L.path 512 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => Layout.H K A y.val (x+1) -
      Layout.H K A y.val x),sum_range_sub]
    have ht (j : Bool) :
        Window.lift (D.L.X j) (Layout.row K A j y.val) 512 = 0 := by
      norm_num [Window.lift,flow,start,prior,v.X8]
    have h0 : D.L.path 0 = 0 := sum_eq_zero fun j _ => primitive_zero (v.X0 j)
    simp [Layout.H,ht,h0,Window.lift_zero (v.X0 _)]
  have hc (x : Fin 512) :
      (∑ y : Fin (2*512), (Layout.V K A (y.val+1) x.val - Layout.V K A y.val x.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun y => Layout.V K A (y+1) x.val - Layout.V K A y x.val),
      sum_range_sub (fun y => Layout.V K A y x.val)]
    have hy : D.L.Y 0 = 0 := by rw [v.rim]; rfl
    have hl (j : Bool) : Window.lift D.L.Y (Layout.col K A j x.val) 1024 = 0 := by
      rw [v.rim,← Rim.basic (f:=Layout.col K A j x.val) ((K j).col A _),Rim.last]
    have h0 : D.L.deviation 0 = 0 := by simp [Layout.deviation,primitive_zero hy]
    simp [Layout.V,h0,hl,v.finalY,Window.lift_zero hy]
  simp only [hr,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [sum_comm]
  simp only [hc,sum_const_zero,add_zero,Layout.goal,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Design

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Design.eligible
#print axioms Kasumi.Grid.Extra.Design.goal
