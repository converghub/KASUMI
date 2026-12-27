import BandPivotShared

/-! If the special direction is observable the common solve removes one
physical dimension. If invisible the physical iterates already coincide. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}
variable (hs : Split P.S P.C A D T) (hb : Base A P.H P.m z) (he : project P.m z (A P.e)=0)
    (hr : ∀ v, project P.m z (A v)=0 → ∃ t : ℝ, v=t•P.e)
    (hl : P.pinnedAt l) (hw : P.C w=P.e) (hd : P.pivot β≠0)
    (hα : P.alpha≠0)
open Module FullKrylov
variable (hm : P.m z≠0) (h0 : P.m (load P.S b P.e c₀)=0)
    (hS : Function.Injective P.S) (hC : Function.Injective P.C)
    {j : W →ₗ[ℝ] ℝ} (ha : j (P.axis T)≠0) (hu : j (T w)≠0)
variable {f : V →ₗ[ℝ] ℝ}

include hs hb he hr hl hw hα hm hS hC in
theorem common_row (h : P.F z D (T w)≠0) :
    ∃ f : V →ₗ[ℝ] ℝ, f (P.F z D (T w))≠0 ∧ f (P.F z D (P.axis T))≠0 :=
  visible_row (pair_injective hs hb he hr hα hm hS hC)
    (pair_direction hs hb he hr hl hw hα hm) h

include hs hb he hr hl hw hd hα hm h0 hS in
theorem invisible (h : P.F z D (T w)=0) (y : W) :
    P.pressure D β b y=P.scaledPressure D b c₀ y := by
  have hx := pair_direction hs hb he hr hl hw hα hm
  rw [expand,h,map_zero,add_zero] at hx
  have hz : P.F z D (P.axis T)=0 := hx ▸ h
  apply hS
  apply sub_left_injective (b:=b)
  dsimp only
  rw [scaled_error hs hb he hα h0,residual_at hs hb he hd,affine]
  change P.F z D (_-_) = _
  rw [rank_one hd hα,moved_rhs hs hb hr hl hw hd hα h0,
    map_sub,map_sub,map_add,map_add,map_smul,map_smul,hz,smul_zero,smul_zero,add_zero,add_zero]

include hs hb he hr hl hw hd hα hm h0 hS ha in
theorem restored_pressure (hk : β+l w≠0) (y : W) :
    let x := restore j (P.axis T) (T w) (P.scaled D T) (P.centerRhs D T b c₀) 1 y
    let xβ := restore j (P.axis T) (T w) (P.R D T β) (P.rhs D T β b) (P.theta β (l w)) y
    P.pressure D β b xβ = P.scaledPressure D b c₀ x := by
  dsimp only
  apply hS
  apply sub_left_injective (b:=b)
  dsimp only
  rw [scaled_error hs hb he hα h0,residual_at hs hb he hd,affine,
    shared_scaled hs hb he hr hl hw hα hm ha,shared_pivot hs hb he hr hl hw hd hα hm h0 ha hk]
  rfl

include hs hb he hr hl hw hd hα hm h0 ha in
theorem restored_solve (hk : β+l w≠0) (y : W) :
    let xβ := restore j (P.axis T) (T w) (P.R D T β) (P.rhs D T β b) (P.theta β (l w)) y
    P.S (P.pressure D β b xβ)=b ↔ P.F z D (P.sharedResidual D T z j b c₀ y)=0 := by
  dsimp only
  rw [criterion hs hb he hd,shared_pivot hs hb he hr hl hw hd hα hm h0 ha hk]
  rfl

include hs hb he hr hl hw hd hα hm h0 hS hC in
theorem physical_gain [FiniteDimensional ℝ V]
    (hf : f (P.F z D (P.axis T))≠0) (ht : f (P.F z D (T w))≠0)
    (hk : β+l w≠0) (y : W) (n : ℕ) (hn : finrank ℝ (LinearMap.range (P.F z D))≤n+1)
    (h : V → ℝ) (hz : h 0=0) (hp : ∀ v, v≠0 → 0<h v) :
    let j := f.comp (P.F z D)
    let J := project j (P.axis T)
    let s := J (P.centerRhs D T b c₀)
    let L := P.common D T z j
    let Z := (P.F z D).comp J
    let M := Minimizes L s y n (h ∘ Z)
    (∃ d, M d) ∧ (∀ d, M d →
      P.S (P.pressure D β b
        (restore j (P.axis T) (T w) (P.R D T β) (P.rhs D T β b) (P.theta β (l w)) (y+d)))=b) := by
  let j := f.comp (P.F z D)
  have hj : j (P.axis T)≠0 := hf
  have hi := common_injective hs hb he hr hl hw hα hm hS hC hj ht
  have hn' := Nat.le_of_add_le_add_right ((observed_dimension hf).le.trans hn)
  obtain ⟨hx,he'⟩ := at_rank hi (project j (P.axis T) (P.centerRhs D T b c₀)) y n hn' h hz hp
  exact ⟨hx,fun d hd' => (restored_solve hs hb he hr hl hw hd hα hm h0 hj hk (y+d)).mpr
    (he' d hd')⟩

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.common_row
#print axioms Kasumi.BandPivot.invisible
#print axioms Kasumi.BandPivot.restored_pressure
#print axioms Kasumi.BandPivot.restored_solve
#print axioms Kasumi.BandPivot.physical_gain
