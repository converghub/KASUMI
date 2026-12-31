import quad_window_sheet

/-! Integrate bulk terms on the two open cells. Reflection in time and
the first spatial coordinate reverses the side while preserving both
transverse coordinates. It cancels the geometric crease in the tested
growth term. -/
noncomputable section

namespace Kasumi.Drive.Window
open General Coupled Set Metric MeasureTheory Validation.Moving

variable {R x : ℝ} (M : ℝ)

theorem bulk_integrable {ψ f : Scalar} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (hf : Continuous f) : Integrable (fun z => f z * ψ z) :=
  (hf.mul hψ).integrable_of_hasCompactSupport hs.mul_left

theorem body_add {ψ : Scalar} {f g : Bool → Scalar} (x : ℝ)
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (hf : ∀ c, Continuous (f c)) (hg : ∀ c, Continuous (g c)) :
    (Heating.shape M x).body ψ (fun c z => f c z + g c z) =
      (Heating.shape M x).body ψ f + (Heating.shape M x).body ψ g := by
  unfold Geometry.body
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    simp only [add_mul]
    exact integral_add (bulk_integrable hψ hs (hf c)).integrableOn
      (bulk_integrable hψ hs (hg c)).integrableOn

theorem full_cells (hx : 1 < x) {f : Scalar} (hf : Continuous f)
    (hs : HasCompactSupport f) :
    (∑ c, ∫ p in (Heating.shape M x).cell c, f p) = ∫ p, f p := by
  have hw : IsCompact (tsupport f) := hs
  have ha : Represents (tsupport f) (Heating.shape M x).cell ((chart M hw).pattern x) :=
    classified M 0 0 hw hx 0 0
  have hz (p : X) (hp : p ∉ tsupport f) : f p = 0 := by
    by_contra h
    exact hp (subset_tsupport f h)
  have e := (Heating.assemble_integral M hw x (fun _ => f) (fun _ => hf) (fun _ => hz)).2
  rw [← e,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine integral_congr_ae ?_
  filter_upwards [ha.cover] with p hp
  obtain ⟨c,hc⟩ := hp.exists
  exact assemble_eq (U := fun _ => f) hp hc

theorem full_body {ψ f : Scalar} (hx : 1 < x)
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) (hf : Continuous f) :
    (Heating.shape M x).body ψ (fun _ => f) = ∫ p, f p * ψ p :=
  full_cells M hx (hf.mul hψ) hs.mul_left

def reflectAxis (i : Slot) : ℝ ≃ᵐ ℝ :=
  if i = 0 ∨ i = 1 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl _

def reflect : X ≃ᵐ X := MeasurableEquiv.piCongrRight reflectAxis

theorem reflect_volume : MeasurePreserving reflect := by
  have h (i : Slot) : MeasurePreserving (reflectAxis i) := by
    unfold reflectAxis
    split
    · exact Measure.measurePreserving_neg volume
    exact MeasurePreserving.id volume
  exact measurePreserving_pi (fun _ : Slot => (volume : Measure ℝ))
    (fun _ : Slot => (volume : Measure ℝ)) h

theorem reflect_axes (p : X) :
    reflect p 0 = -p 0 ∧ reflect p 1 = -p 1 ∧ reflect p 2 = p 2 ∧ reflect p 3 = p 3 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem reflect_cells (x : ℝ) :
    reflect ⁻¹' (Heating.shape M x).cell true = (Heating.shape M x).cell false := by
  ext p
  change 0 < (1:ℝ) * (reflect p 1 - (M-(wave x).Q)*reflect p 0) ↔
    0 < (-1:ℝ) * (p 1 - (M-(wave x).Q)*p 0)
  rw [(reflect_axes p).1,(reflect_axes p).2.1]
  ring_nf

theorem bump_even (R x : ℝ) : bump R (-x) = bump R x := by
  simp [bump,neg_div]

theorem reflect_test (R : ℝ) (p : X) : test R (reflect p) = test R p := by
  obtain ⟨a,b,c,d⟩ := reflect_axes p
  simp only [test, Fin.prod_univ_four,a,b,c,d,bump_even]

theorem reflect_time (R : ℝ) (p : X) : dx 0 (test R) (reflect p) = -dx 0 (test R) p := by
  have h (t : ℝ) : rate R (-t) = -rate R t := by
    simp [rate,neg_div]
  obtain ⟨a,b,c,d⟩ := reflect_axes p
  simp only [test_dx,spatial,a,b,c,d,h,bump_even,neg_mul]

theorem odd_integral {f : Scalar} (h : ∀ p, f (reflect p) = -f p) : (∫ p, f p) = 0 := by
  have k := reflect_volume.integral_comp' f
  simp only [h,integral_neg] at k
  linarith

theorem cells_halve (hx : 1 < x) {f : Scalar} (hf : Continuous f)
    (hs : HasCompactSupport f) (h : ∀ p, f (reflect p) = f p) (c : Bool) :
    (∫ p in (Heating.shape M x).cell c, f p) = (∫ p, f p) / 2 := by
  have k := reflect_volume.setIntegral_preimage_emb reflect.measurableEmbedding f
    ((Heating.shape M x).cell true)
  rw [reflect_cells M x] at k
  simp only [h] at k
  have e := full_cells M hx hf hs
  rw [Fintype.sum_bool] at e
  cases c <;> linarith only [k,e]

theorem even_body (hr : 0 < R) (hx : 1 < x)
    {f : Bool → Scalar} (hf : ∀ c, Continuous (f c)) (h : ∀ c p, f c (reflect p) = f c p) :
    (Heating.shape M x).body (test R) f =
      (∫ p, f true p * test R p) / 2 + (∫ p, f false p * test R p) / 2 := by
  have e (c : Bool) := cells_halve M hx ((hf c).mul (test_smooth R).continuous)
    (admissible hr).compact.mul_left (fun p => by simp only [h,reflect_test]) c
  rw [Geometry.body,Fintype.sum_bool]
  exact congrArg₂ (· + ·) (e true) (e false)

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.bulk_integrable
#print axioms Kasumi.Drive.Window.body_add
#print axioms Kasumi.Drive.Window.full_cells
#print axioms Kasumi.Drive.Window.full_body
#print axioms Kasumi.Drive.Window.reflect_volume
#print axioms Kasumi.Drive.Window.reflect_axes
#print axioms Kasumi.Drive.Window.reflect_cells
#print axioms Kasumi.Drive.Window.bump_even
#print axioms Kasumi.Drive.Window.reflect_test
#print axioms Kasumi.Drive.Window.reflect_time
#print axioms Kasumi.Drive.Window.odd_integral
#print axioms Kasumi.Drive.Window.cells_halve
#print axioms Kasumi.Drive.Window.even_body
