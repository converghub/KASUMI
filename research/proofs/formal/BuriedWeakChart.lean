import BuriedWeakPull

/-! Reynolds transport in a moving interval. Both the time derivative of the Jacobian and the advection of the field cancel inside the divergence. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
structure Wall where
  pos : ℝ → ℝ
  speed : ℝ
  moves : ∀ t, HasDerivAt pos speed t

variable {J : Set ℝ} (l r : Wall) (t z : ℝ)

def wallJet (w : Wall) : Jet J :=
  timeOnly w.pos (fun _ => w.speed) (fun t _ => w.moves t) (fun _ _ => continuousAt_const)
def span := wallJet (J:=J) r-wallJet l
def chart := wallJet (J:=J) l + span l r*space
def moving : Jet J := con l.speed+con (r.speed-l.speed)*space

theorem val_span : (span (J:=J) l r).val t z = r.pos t-l.pos t := rfl
theorem dt_span : (span (J:=J) l r).dt t z = r.speed-l.speed := rfl
theorem val_chart :
    (chart (J:=J) l r).val t z = l.pos t+(r.pos t-l.pos t)*z := rfl
theorem val_moving :
    (moving (J:=J) l r).val t z = l.speed+(r.speed-l.speed)*z := rfl

theorem dt_chart : (chart (J:=J) l r).dt t z = (moving (J:=J) l r).val t z := by
  change l.speed+((r.speed-l.speed)*z + (r.pos t-l.pos t)*0)=_
  rw [mul_zero,add_zero,val_moving]

theorem dx_chart : (chart (J:=J) l r).dx t z = (span (J:=J) l r).val t z := by
  change 0+((0-0)*z+(r.pos t-l.pos t)*1)=_
  simp [val_span]

theorem dx_moving : (moving (J:=J) l r).dx t z = (span (J:=J) l r).dt t z := by
  change (0+(0*z+(r.speed-l.speed)*1) : ℝ) = _
  simp [dt_span]

def swept (A : Jet J) : Jet J :=
  span l r * pull (Subset.refl J) A (chart l r)
def transported (A B : Jet J) : Jet J :=
  pull (Subset.refl J) B (chart l r) - moving l r*pull (Subset.refl J) A (chart l r)

theorem cancellation (A B : Jet J) :
    (swept l r A).dt t z+(transported l r A B).dx t z =
      (A.dt t ((chart (J:=J) l r).val t z)+B.dx t ((chart (J:=J) l r).val t z))*
        (r.pos t-l.pos t) := by
  rw [swept,transported,dt_mul,pull_val,pull_dt,dx_sub,dx_mul,pull_val,pull_dx,pull_dx,
    dt_chart,dx_chart,dx_moving,val_span]
  ring

theorem chart_change (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z in (0:ℝ)..1, f ((chart (J:=J) l r).val t z)*(r.pos t-l.pos t)) =
      ∫ x in l.pos t..r.pos t, f x := by
  let g : ℝ → ℝ := fun z => l.pos t+(r.pos t-l.pos t)*z
  have h : ∀ z, HasDerivAt g (r.pos t-l.pos t) z := by
    intro z
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (r.pos t-l.pos t)).const_add (l.pos t)
  have he := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1) (f:=g)
    (f':=fun _ => r.pos t-l.pos t) (fun z _ => h z) continuousOn_const hf
  rw [show g 0 = l.pos t by unfold g; ring,show g 1 = r.pos t by unfold g; ring] at he
  exact he

theorem swept_change (A : Jet J) (ht : t ∈ J) :
    (∫ z in (0:ℝ)..1, (swept l r A).val t z) = ∫ x in l.pos t..r.pos t, A.val t x := by
  rw [←chart_change (J:=J) l r t (A.val t) (horizontal A.cv ht)]
  apply intervalIntegral.integral_congr
  intro z _
  rw [swept,val_mul,pull_val,val_span,mul_comm]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.val_span
#print axioms Kasumi.BuriedWeak.dt_span
#print axioms Kasumi.BuriedWeak.val_chart
#print axioms Kasumi.BuriedWeak.val_moving
#print axioms Kasumi.BuriedWeak.dt_chart
#print axioms Kasumi.BuriedWeak.dx_chart
#print axioms Kasumi.BuriedWeak.dx_moving
#print axioms Kasumi.BuriedWeak.cancellation
#print axioms Kasumi.BuriedWeak.chart_change
#print axioms Kasumi.BuriedWeak.swept_change
