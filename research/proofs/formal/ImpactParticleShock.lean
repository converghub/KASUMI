import ImpactParticleDerivative

/-! Every material point crosses the shock once. At that instant the
two traces of the derivative with respect to time disagree. The same
failure of differentiability holds in the reference configuration. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set

variable (p : ParticleData) (t : ℝ) (Y : Vec)

theorem split_derivatives {u : ℝ → Vec} {x : ℝ} {l r : Vec}
    (hl : HasDerivWithinAt u l (Iic x) x) (hr : HasDerivWithinAt u r (Ici x) x)
    (h : l ≠ r) : ¬ DifferentiableAt ℝ u x := by
  intro hd
  have h₁ := uniqueDiffOn_Iic x x (mem_Iic.mpr le_rfl)
  have h₂ := uniqueDiffOn_Ici x x (mem_Ici.mpr le_rfl)
  apply h
  exact (hl.derivWithin h₁).symm.trans
    ((hd.hasDerivAt.hasDerivWithinAt.derivWithin h₁).trans
      ((hd.hasDerivAt.hasDerivWithinAt.derivWithin h₂).symm.trans (hr.derivWithin h₂)))

theorem track_velocity_drop (v : ℝ) :
    trackVelocity p true Y v 0 < trackVelocity p false Y v 0 := by
  change p.D + p.m⁻¹ * p.A (Y 1) < p.D + 1 * p.A (Y 1)
  exact add_lt_add_left (mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ p.compression)
    (p.positive _)) _

theorem track_time_jump {v : ℝ} (h : crossingLabel p t Y = 0)
    (ht : HasDerivAt (fun s => p.H s (Y 1)) v t) :
    HasDerivWithinAt (fun s => track p s Y) (trackVelocity p false Y v) (Iic t) t ∧
    HasDerivWithinAt (fun s => track p s Y) (trackVelocity p true Y v) (Ici t) t ∧
    ¬ DifferentiableAt ℝ (fun s => track p s Y) t := by
  have hl : HasDerivWithinAt (fun s => track p s Y) (trackVelocity p false Y v) (Iic t) t := by
    refine (branch_derivative p false t Y ht).hasDerivWithinAt.congr
      (fun s hs => track_left p s Y ?_) (track_left p t Y h.le)
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (mem_Iic.mp hs)
      (p.positive (Y 1)).le) (Y 0)).trans h.le
  have hr : HasDerivWithinAt (fun s => track p s Y) (trackVelocity p true Y v) (Ici t) t := by
    refine (branch_derivative p true t Y ht).hasDerivWithinAt.congr
      (fun s hs => track_right p s Y ?_) (track_right p t Y h.ge)
    exact h.ge.trans (add_le_add_left (mul_le_mul_of_nonneg_left (mem_Ici.mp hs)
      (p.positive (Y 1)).le) (Y 0))
  exact ⟨hl,hr,split_derivatives hl hr fun e => (track_velocity_drop p Y v).ne' (congrFun e 0)⟩

theorem track_material_traces {a g : ℝ} (h : crossingLabel p t Y = 0)
    (ha : HasDerivAt p.A a (Y 1)) (hg : HasDerivAt (p.H t) g (Y 1)) :
    HasFDerivWithinAt (track p t) (trackLinear 1 t a g)
      {Z | crossingLabel p t Z ≤ 0} Y ∧
    HasFDerivWithinAt (track p t) (trackLinear p.m⁻¹ t a g)
      {Z | 0 ≤ crossingLabel p t Z} Y :=
  ⟨(branch_fderivative p false t Y ha hg).hasFDerivWithinAt.congr
    (fun Z hz => track_left p t Z hz) (track_left p t Y h.le),
   (branch_fderivative p true t Y ha hg).hasFDerivWithinAt.congr
    (fun Z hz => track_right p t Z hz) (track_right p t Y h.ge)⟩

theorem track_material_corner (h : crossingLabel p t Y = 0) :
    ¬ DifferentiableAt ℝ (track p t) Y := by
  let line : ℝ → Vec := fun s => ![Y 0 + s,Y 1,Y 2]
  have at0 : line 0 = Y := by
    funext i
    fin_cases i <;> simp [line]
  have he (s : ℝ) : crossingLabel p t (line s) = s := by
    change Y 0 + s + p.A (Y 1) * t = s
    unfold crossingLabel at h
    linarith only [h]
  have hb (j : Bool) : HasDerivAt (fun s => trackBranch p j t (line s))
      (axial (branchScale p j) 0) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun s => p.D * t + branchScale p j * crossingLabel p t (line s))
        (branchScale p j) 0
      simp only [he]
      simpa only [mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).const_mul (branchScale p j)).const_add (p.D * t)
    · exact hasDerivAt_const _ (Y 1)
    exact hasDerivAt_const _ (Y 2 + p.H t (Y 1))
  have hl : HasDerivWithinAt (track p t ∘ line) (axial 1 0) (Iic 0) 0 :=
    (hb false).hasDerivWithinAt.congr
      (fun s hs => track_left p t _ ((he s).le.trans (mem_Iic.mp hs)))
      (track_left p t _ (he 0).le)
  have hr : HasDerivWithinAt (track p t ∘ line) (axial p.m⁻¹ 0) (Ici 0) 0 :=
    (hb true).hasDerivWithinAt.congr
      (fun s hs => track_right p t _ ((mem_Ici.mp hs).trans (he s).ge))
      (track_right p t _ (he 0).ge)
  have hn : axial 1 0 ≠ axial p.m⁻¹ 0 :=
    fun e => (inv_lt_one_of_one_lt₀ p.compression).ne' (congrFun e 0)
  have hd : DifferentiableAt ℝ line 0 := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [line]
    fun_prop
  intro hD
  exact split_derivatives hl hr hn ((show DifferentiableAt ℝ (track p t) (line 0)
    from at0.symm ▸ hD).comp 0 hd)

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.split_derivatives
#print axioms Kasumi.Impact.Atlas.Rail.track_velocity_drop
#print axioms Kasumi.Impact.Atlas.Rail.track_time_jump
#print axioms Kasumi.Impact.Atlas.Rail.track_material_traces
#print axioms Kasumi.Impact.Atlas.Rail.track_material_corner
