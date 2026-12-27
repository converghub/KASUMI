import GrainExchangeOptimal

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! A family attaining every diagonal lower bound. Every grain translates
by the same velocity, the load-to-mass ratio is spatially constant, and
all faces are free. No separation of the supports is required. -/

def translation (v : V) : Motion := (v,0)
def stream (v : V) (f : F) := v (a.grid.dir f)
def together (v : V) (q : Point B) := nodeMass a.body q • v
def uniformRatio (k : ℝ) := ∀ i, load a.map (nodeMass a.body) i = k * a.cell i

theorem rigid_translation (g : Grain) (v : V) (q : Slot) :
    rigid g (translation v) q = v := by
  simp [translation,rigid,cross,funext_iff]

theorem response_translation (g : Grain) (v : V) :
    response g (fun _ => massNode g • v) = translation v := by
  symm
  apply (response_unique _ _ _).mp
  have torque : (∑ q, cross (arm g q) (massNode g • v)) = 0 := by
    simp only [cross_rs,← smul_sum,← sum_cross,six_mean]
    simp [cross,funext_iff]
  rw [resultant,torque,← sum_smul,six_mass,gauge,translation]
  simp [inertia,dot_zero_vec]

omit [Fintype B] in
theorem all_free (hf : ∀ f, a.grid.free f = true) (v : V) : Closed a.grid (stream a v) := by
  intro f h
  rw [hf] at h
  contradiction

omit [Fintype B] in
theorem plug_slip (v : V) (q : Point B) :
    misfit a (stream a v) 0 q = v := by
  rw [misfit]
  have hc : cellVelocity a.grid (stream a v) = fun _ => v :=
    funext fun i => constant_faces a.grid i v
  rw [hc,gather_constant]
  change v - rigid (a.body q.1) (translation 0) q.2 = _
  rw [rigid_translation,sub_zero]

theorem plug_factor {k : ℝ} (h : uniformRatio a k) (q : Point B) :
    factor a q = 1+k := by
  simp only [factor,diagonal,crowd,h _,mul_div_cancel_right₀ _ (a.pos _).ne',
    ← sum_mul,a.map.partition,one_mul]

theorem plug_trial {k : ℝ} (h : uniformRatio a k) (v : V) (θ : ℝ) :
    trial a (stream a v) 0 (factor a) θ = together a ((θ/(1+k)) • v) := by
  funext q
  rw [trial,scaled,plug_factor _ h,plug_slip,together,smul_smul]

omit [Fintype B] in
theorem together_packet (v : V) (b : B) :
    collect (together a v) b = fun _ => massNode (a.body b) • v := rfl

theorem together_rigid (v : V) : populationGap a.body (together a v) = 0 := by
  apply (population_gap_zero _ _).mpr
  intro b q
  rw [together_packet,response_translation,rigid_translation]
  rfl

theorem together_cells (v : V) : mixing a (together a v) = 0 := by
  apply (cell_gap_zero _ _ _ (point_positive _) a.pos _).mpr
  intro i q r _ _
  simp only [specific,together,smul_smul,inv_mul_cancel₀ (point_positive a.body _).ne',one_smul]

theorem together_spread (v : V) (i : C) :
    spread a.map (together a v) i = load a.map (nodeMass a.body) i • v := by
  simp only [spread,together,smul_smul,load,weights,sum_smul]

theorem together_faces (hf : ∀ f, a.grid.free f = true) {k : ℝ} (h : uniformRatio a k)
    (v : V) : clamping a (together a v) = 0 := by
  apply (face_gap_zero _ _ _ a.pos).mpr
  intro f
  refine ⟨?_,by simp [hf]⟩
  intro i j _ _
  rw [together_spread a v i,together_spread a v j,h i,h j]
  change k*a.cell i*v (a.grid.dir f) / a.cell i = k*a.cell j*v (a.grid.dir f) / a.cell j
  rw [mul_right_comm k (a.cell i),mul_right_comm k (a.cell j),
    mul_div_cancel_right₀ _ (a.pos i).ne',mul_div_cancel_right₀ _ (a.pos j).ne']

theorem plug_sharp (hf : ∀ f, a.grid.free f = true) {k : ℝ} (h : uniformRatio a k)
    (v : V) (θ : ℝ) :
    reduction a (stream a v) 0 (trial a (stream a v) 0 (factor a) θ) =
      floorPay a (stream a v) 0 (factor a) θ := by
  rw [simultaneous _ _ _ (all_free a hf v),plug_trial a h,together_rigid,together_cells,
    together_faces a hf h,add_zero,add_zero,add_zero]

theorem plug_drop (hf : ∀ f, a.grid.free f = true) {k : ℝ} (h : uniformRatio a k)
    (v : V) (θ : ℝ) :
    reduction a (stream a v) 0 (trial a (stream a v) 0 (factor a) θ) =
      (∑ b, (a.body b).M) * (θ/(1+k)) * (2-θ) * dot v v := by
  rw [plug_sharp a hf h]
  have ht : (∑ q, nodeMass a.body q) = ∑ b, (a.body b).M := by
    rw [Fintype.sum_prod_type]
    simp only [nodeMass,six_mass]
  simp only [floorPay,plug_factor a h,plug_slip,← sum_mul,ht]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.rigid_translation
#print axioms Kasumi.GrainExchange.response_translation
#print axioms Kasumi.GrainExchange.all_free
#print axioms Kasumi.GrainExchange.plug_slip
#print axioms Kasumi.GrainExchange.plug_factor
#print axioms Kasumi.GrainExchange.plug_trial
#print axioms Kasumi.GrainExchange.together_packet
#print axioms Kasumi.GrainExchange.together_rigid
#print axioms Kasumi.GrainExchange.together_cells
#print axioms Kasumi.GrainExchange.together_spread
#print axioms Kasumi.GrainExchange.together_faces
#print axioms Kasumi.GrainExchange.plug_sharp
#print axioms Kasumi.GrainExchange.plug_drop
