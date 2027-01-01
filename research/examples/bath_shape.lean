import bath_crossing

/-! A relative opening of the two faces, affine across the water layer.
Vorticity is measured with respect to the new spatial coordinate. -/
noncomputable section
namespace Kasumi.Bath
open Set Filter Kasumi.Release Kasumi.Transmission Kasumi.Antiplane
open scoped Topology

def shape (X : ℝ) := max (-1:ℝ) (min 1 (1+4*X))
def axis (d : Branch) (a t X : ℝ) := trajectory d t X + a * shape X
def advanced (d : Branch) (u : Flow) (a t : ℝ) :=
  layered (axis d a t) (displacement (tangent u) t) 1

theorem axis_strict (d : Branch) {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ slab) :
    StrictMono (axis d a t) := by
  have hm : StrictMono (trajectory d t) := by
    unfold trajectory
    split
    · next h => exact (previous d ⟨ht.1,h⟩).2.1
    · exact monotone_after d ⟨by linarith,by linarith only [ht.2]⟩
  intro X Y h
  exact add_lt_add_of_lt_of_le (hm h) (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min le_rfl (by linarith only [h]))) ha)

theorem advanced_motion (d : Branch) (u : Flow) {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ slab) :
    Function.Injective (advanced d u a t) ∧ axis d a t edge = surfaceAt d t - a ∧
    axis d a t 0 = trajectory d t 0 + a := by
  refine ⟨layered_injective (axis_strict d ha ht) _ _,?_,?_⟩
  · rw [axis,material_surface d ht,show shape edge = -1 by norm_num [shape,edge]]
    ring
  · rw [axis,show shape 0 = 1 by norm_num [shape],mul_one]

def ShiftedCurl (d : Branch) (u : Flow) (a : ℝ) : Prop :=
  let X := originX d
  let s := deriv (sectionV u) X
  let Y := axis d a (1/16) X
  let V := fun y => tangent u (1/16) (Function.invFun (axis d a (1/16)) y)
  HasDerivWithinAt V (s/(1+4*a)) (Iic Y) Y ∧
  HasDerivWithinAt V (s/(J water (contactP d)+4*a)) (Ici Y) Y ∧
  s/(J water (contactP d)+4*a) < s/(1+4*a) ∧ s ≤ -1/16

theorem shape_traces (d : Branch) {a t X s : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc 0 (hit d))
    (hx : X ∈ Ioo edge 0) (hf : X = point (back d) t) {W V : ℝ → ℝ}
    (hv : HasDerivAt W s X) (hw : ∀ Z ∈ Ioo edge 0, V Z = W Z) :
    let Y := axis d a t X
    let U := fun y => V (Function.invFun (axis d a t) y)
    HasDerivWithinAt U (s/(1+4*a)) (Iic Y) Y ∧
    HasDerivWithinAt U (s/(J water (contactP d)+4*a)) (Ici Y) Y := by
  have hj := (stretch_spec water (post (bracket d)).2.1.le).1.1
  have he : trajectory d t = column d t := if_pos ht.2
  have hi : Function.Injective (axis d a t) :=
    (axis_strict d ha ⟨ht.1,by linarith only [ht.2,(arrival d).1.2]⟩).injective
  let Y := axis d a t X
  have hu (y Z : ℝ) (hz : Z ∈ Ioo edge 0) (hy : axis d a t Z = y) :
      V (Function.invFun (axis d a t) y) = W Z := by
    rw [← hy,Function.leftInverse_invFun hi Z,hw _ hz]
  have hs (Z : ℝ) (hz : Z ∈ Ioo edge 0) : shape Z = 1+4*Z := by
    unfold edge at hz
    rw [shape,min_eq_right (by linarith only [hz.2]),max_eq_right (by linarith only [hz.1])]
  have hc (j : ℝ) : ∀ᶠ y in 𝓝 Y, X+(y-Y)/j ∈ Ioo edge 0 :=
    (show Continuous (fun y => X+(y-Y)/j) by fun_prop).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa using hx))
  constructor
  · have hl : 0 < 1+4*a := by positivity
    apply (curl_trace (x := Y) hv hl).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _
      (show Y ∈ Iic Y from le_refl Y)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hc (1+4*a))] with y hy hq
    have hle : X+(y-Y)/(1+4*a) ≤ point (back d) t :=
      (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hl.le)).trans hf.le
    apply hu y _ hq
    rw [axis,he,hs _ hq,upstream_position d ht hle]
    have hY : Y = X+a*(1+4*X) := by
      rw [show Y = axis d a t X by rfl,axis,he,hs _ hx,upstream_position d ht hf.le]
    field_simp
    rw [hY]
    ring
  · have hr : 0 < J water (contactP d)+4*a := by positivity
    apply (curl_trace (x := Y) hv hr).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _
      (le_refl Y)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hc (J water (contactP d)+4*a))] with y hy hq
    have hge : point (back d) t ≤ X+(y-Y)/(J water (contactP d)+4*a) :=
      hf.ge.trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hy) hr.le))
    apply hu y _ hq
    rw [axis,he,hs _ hq,water_position d ht ⟨hge,hq.2.le⟩]
    have hY : Y = J water (contactP d)*X + contactU d*t + a*(1+4*X) := by
      rw [show Y = axis d a t X by rfl,axis,he,hs _ hx,water_position d ht ⟨hf.ge,hx.2.le⟩]
    field_simp
    rw [hY]
    ring

theorem shifted_curl {d : Branch} {u : Flow} {a β : ℝ} {A : ℝ → ℝ}
    (hβ : β ∈ slab) (h : PacketRun d β A u) (ha : 0 ≤ a) : ShiftedCurl d u a := by
  let X := originX d
  have hx : 1+2*X ∈ Ioo (0.87:ℝ) 0.925 := inside_packet d
  have hz : X ∈ Ioo edge 0 := by
    unfold edge
    constructor <;> linarith only [hx.1,hx.2]
  have ht : (1:ℝ)/16 ∈ Icc 0 (hit d) := ⟨by norm_num,by linarith only [(arrival d).1.1]⟩
  obtain ⟨hu,_⟩ := slope_limit hx (exact_quartic hβ h)
    (fun _ _ hy hw => water_slope hβ h hy hw)
  have hm : HasDerivAt (fun x : ℝ => 1+2*x) 2 X := by
    simpa using ((hasDerivAt_id' X).const_mul 2).const_add 1
  have hv : HasDerivAt (sectionV u) (deriv (waterV u (1/16)) (1+2*X)*2) X := hu.comp X hm
  have hs : deriv (sectionV u) X ≤ -1/16 := (thermal_curl hβ h).2.2.2.2.2
  have hw (Z : ℝ) (hZ : Z ∈ Ioo edge 0) : tangent u (1/16) Z = sectionV u Z := by
    unfold edge at hZ
    have hZ' : Z ∈ Icc (-2.5:ℝ) 1 := ⟨by linarith only [hZ.1],hZ.2.le.trans zero_le_one⟩
    simp only [tangent,if_pos hZ',label,if_neg (not_lt_of_ge hZ.1.le),if_pos hZ.2,
      unclip (show (1:ℝ)/16 ∈ slab by norm_num [slab])]
    rfl
  obtain ⟨hl,hr⟩ := shape_traces d ha ht hz rfl hv.differentiableAt.hasDerivAt hw
  have hp : 1 < contactP d := (post (bracket d)).2.1
  have hj := (stretch_spec water hp.le).1.1
  have hk : J water (contactP d) < 1 := by
    simpa only [J_base] using J_falls water (le_refl (1:ℝ)) hp.le hp
  refine ⟨hl,hr,(div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,hs⟩
  exact mul_lt_mul_of_neg_left (add_lt_add_right hk _) (by linarith only [hs])

end Kasumi.Bath
end
#print axioms Kasumi.Bath.axis_strict
#print axioms Kasumi.Bath.advanced_motion
#print axioms Kasumi.Bath.shape_traces
#print axioms Kasumi.Bath.shifted_curl
