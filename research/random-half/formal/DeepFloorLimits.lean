import DeepFloorTally

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Cert
namespace Slate
variable (E : Slate)


set_option maxRecDepth 4000
variable (hs : 0 < E.S) (hd : 0 < E.D)
include hs hd

theorem value_eq (x : ℕ) : E.plan.F x = (E.value x:ℝ)/E.Z := by
  simp only [plan,value,Z,Nat.cast_mul]
  field_simp
  ring

theorem wall_eq {x : ℕ} (h : E.down x ≤ E.up x) (hz : 2*E.value x ≤ E.z*E.area x) :
    E.plan.wall x = 7*(E.rim x:ℝ)/(2*E.Z) := by
  rw [Plan.wall,E.value_eq hs hd,E.path_eq h,rim,Nat.cast_sub hz]
  simp only [plan,Z,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem span_eq {x : ℕ} (hx : E.live (x+1) = true) :
    |E.plan.weight x| = (E.span x:ℝ)/E.Z := by
  rw [Plan.weight,E.value_eq hs hd,E.value_eq hs hd,E.amp_eq hx,span,delta_cast]
  rw [← Nat.abs_cast E.Z,← abs_div]
  congr 1
  simp only [Nat.abs_cast]
  simp only [plan,Z,Nat.cast_mul,Nat.cast_add]
  field_simp
  ring

set_option maxHeartbeats 650000 in
theorem clear (x : ℕ) (hc : E.testX x = true) :
    E.plan.Clear E.pressure x ∧ 8*|E.plan.weight x| * (791/16) + E.plan.V x ≤ 1 := by
  simp only [testX,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hq⟩,hr⟩,ha⟩,hb⟩,hz⟩,hi⟩,hj⟩,hl⟩,hm⟩,hk⟩ := hc
  have hu : (0:ℝ) < E.Z := Nat.cast_pos.mpr (Nat.mul_pos hd hs)
  have h1 := (Nat.cast_le (α:=ℝ)).mpr hb
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hi
  have h3 := (Nat.cast_le (α:=ℝ)).mpr hj
  have h4 := (Nat.cast_le (α:=ℝ)).mpr hl
  have h5 := (Nat.cast_le (α:=ℝ)).mpr hm
  have h6 := (Nat.cast_le (α:=ℝ)).mpr hk
  push_cast at h1 h2 h3 h4 h5 h6
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro j
    rw [E.edge_eq hp]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [E.amp_eq hq]
    exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr ha)
  · rw [E.value_eq hs hd,E.H_eq hp,← add_div,div_le_one hu]
    exact h1
  · rw [E.wall_eq hs hd hr hz]
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_pos (by norm_num) hu).le
  · rw [E.wall_eq hs hd hr hz,E.U_eq hp]
    rw [show _+_=(224*(E.rim x:ℝ)+E.U x)/(64*E.Z) by ring,div_le_one (by positivity)]
    exact h2
  · rw [E.wall_eq hs hd hr hz,E.value_eq hs hd,E.H_eq hp,E.U_eq hp]
    rw [show _+_=(112*(E.rim x:ℝ)+32*(E.value x+E.H x:ℝ)+E.U x)/(32*E.Z) by ring,
      div_le_iff₀ (by positivity)]
    linarith only [h3]
  · rw [E.L_eq hp,E.value_eq hs hd,E.H_eq hp]
    rw [show _+_=(2*(E.L x:ℝ)-(E.value x:ℝ)+E.H x)/E.Z by ring,div_le_one hu]
    linarith only [h4]
  · rw [E.wall_eq hs hd hr hz,E.L_eq hp,E.value_eq hs hd,E.H_eq hp,E.U_eq hp]
    rw [show _+_=(112*(E.rim x:ℝ)+32*(2*(E.L x:ℝ)-E.value x+E.H x)+E.U x)/(32*E.Z) by ring,
      div_le_iff₀ (by positivity)]
    linarith only [h5]
  rw [E.span_eq hs hd hq,E.V_eq hq]
  rw [show _+_=(791*(E.span x:ℝ)+2*E.V x)/(2*E.Z) by ring,div_le_one (by positivity)]
  exact h6

theorem valid (hz : 0 < E.z) (h0 : E.F 0 = 0)
    (hc : every E.testX 513 = true) : E.plan.Valid E.pressure := by
  refine ⟨?_,?_,?_,fun x hx => (E.clear hs hd x (test hc x (by omega))).1,
    fun x hx => (E.clear hs hd x (test hc x (by omega))).2⟩
  · simp only [plan]; positivity
  · intro j; simp only [plan]; positivity
  simp [plan,h0]

end Slate

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Slate.valid
