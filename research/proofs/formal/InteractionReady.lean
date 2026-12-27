import InteractionRegions
import InteractionSlipJet

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord


structure RegularLayer (a : Range) (w : Fan.Field) : Prop where
  base : BuriedWeak.Ready a w.base
  globalBase : Global w.base
  slip : Continuous (Function.uncurry w.a)
  jet : ∃ J : Jet (times a), J.val = w.a
  solves : ∀ t ∈ times a, ∀ x, Fan.Local w t x
  recovery : ∀ t ∈ times a, Recovered w t

variable {a : Range} {p t x : ℝ} (h : Admits a p) (α r : ℝ) (hr : r^2 = 1)

theorem jet_frozen {w : Buried.Field} {θ : ℝ} (hl : 0 < θ) (hu : θ ≤ ceiling a) :
    ∀ _ : Admits a p, ∃ J : Jet (times a), J.val = (frozen w a p r θ).a := by
  intro ha
  have hp (t : ℝ) (ht : t ∈ times a) (x : ℝ) : 0 < (calmJet a p θ).val t x := by
    rw [calm_val,calm_same a p θ ht.1]
    linarith only [cold_floor ha ht hl hu]
  exact ⟨con r*squareRoot _ hp,rfl⟩

theorem global_frozen (w : Buried.Field) (a : Range) (p θ : ℝ) :
    Continuous (Function.uncurry (frozen w a p r θ).a) :=
  continuous_const.mul ((calm_cont a p θ).comp continuous_fst).sqrt

include hr

theorem regular_rear : RegularLayer a (rear h α r) := by
  refine ⟨middle_ready h α,global_middle h α,?_,?_,fun _ ht => rear_local h ht α r hr,
    fun _ ht => middle_scale h ht α r⟩
  · exact continuous_const.mul ((wake_cont a p).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).sqrt
  have hp (t : ℝ) (ht : t ∈ times a) (x : ℝ) : 0 < (wakeJet a p r).val t x := by
    rw [wake_val]
    linarith only [wake_floor h ht (r*x)]
  exact ⟨con r*squareRoot _ hp,rfl⟩

theorem regular_fore : RegularLayer a (fore h α r) :=
  ⟨inlet_ready h α r,global_inlet h α r,global_frozen ..,
   jet_frozen r (preT_pos h) (preT_bound h) h,fun _ ht => fore_local h ht α r hr,
   fun _ ht => inlet_scale h ht α r⟩

include h in
theorem regular_mid : RegularLayer a (mid a p α r) :=
  ⟨buffer_ready (a:=a) α r,global_buffer a α r,global_frozen ..,
   jet_frozen r (θ_guard a) (guard_bound a) h,fun _ ht => mid_local h ht α r hr,
   fun _ ht => buffer_scale ht α r p⟩

theorem regular_far (a : Range) : RegularLayer a (outerLayer r) := by
  refine ⟨exterior_ready a r,global_ambient r,?_,?_,fun _ ht => outer_local ht r hr,
    fun _ ht => outer_scale ht r⟩
  · exact continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_fst)).sqrt
  let E : Jet (times a) := con 1 - con 12 * clock
  have hp (t : ℝ) (ht : t ∈ times a) (_ : ℝ) : 0 < E.val t 0 := by
    change 0 < edge t
    linarith only [(edge_bound ht).1]
  exact ⟨con r*squareRoot E (fun t ht x => hp t ht x),rfl⟩

omit hr

theorem gas_jet {w : Fan.Field} (hw : RegularLayer a w) (D B z : ℝ) (i : I) :
    ∃ R : GasJet (times a), Matches R (fun t x => value D B z w t x i) := by
  obtain ⟨R,X,Y,_,hR,hX,hY,_⟩ := hw.base.smooth
  obtain ⟨Z,hZ⟩ := hw.jet
  refine ⟨⟨con (j i)*(R*spread a),con (j i)*(con w.base.p*spread a),
    ![con D+X,con B+con (s i)*Z,(con z+Y)*spread a]⟩,?_⟩
  intro t x
  refine ⟨?_,rfl,?_⟩
  · simp [value,state,val_mul,val_const,hR,density,spread,timeOnly]
  intro k
  fin_cases k <;> simp [value,state,val_add,val_mul,val_const,hX,hY,hZ,spread,timeOnly]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.jet_frozen
#print axioms Kasumi.Interaction.global_frozen
#print axioms Kasumi.Interaction.regular_rear
#print axioms Kasumi.Interaction.regular_fore
#print axioms Kasumi.Interaction.regular_mid
#print axioms Kasumi.Interaction.regular_far
#print axioms Kasumi.Interaction.gas_jet
