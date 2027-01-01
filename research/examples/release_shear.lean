import release_solution
import release_arrival

/-! Equal transverse velocity data, different vorticity. The three-dimensional
motion is a layered shear. In the compressed water the transverse velocity
as a function of current position is obtained by inverting the same axial
placement, with no prescribed Eulerian stretch. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set Filter
open Coupled hiding stretch
open scoped Topology

def column (b : Branch) := place gasState (pattern b edge)
def sheet (b : Branch) (V : ℝ → ℝ) (t : ℝ) := layered (column b t) V t

theorem sheet_injective (b : Branch) (V : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (hit b)) :
    Function.Injective (sheet b V t) :=
  layered_injective (increasing (connected b edge) (time_order b ht)) V t

theorem water_position (b : Branch) {t X : ℝ} (ht : t ∈ Icc 0 (hit b))
    (hX : X ∈ Icc (point (back b) t) 0) :
    column b t X = J water (contactP b)*X + contactU b*t := by
  have hs : ramp X (point (interface b) t) = 0 :=
    ramp_off (by simpa [point,interface,contact] using hX.2)
  have hr : ramp X (point (retreat b) t) = 0 :=
    ramp_off (hX.2.trans ((mul_nonneg (wave_speeds b).2.2.1.le ht.1).trans_eq (zero_add _).symm))
  have hu : ramp X (point (back b) t) = X-(back b).d*t := by
    rw [ramp_on hX.1,point,show (back b).origin = 0 from rfl,zero_add]
  have hj := (back_ok b).1.kin
  rw [(seams b).1] at hj
  change -contactU b + 0 = (back b).d * (J water (contactP b) - J water 1) at hj
  rw [J_base] at hj
  have he : weighted stretch (ramp X) (tailWaves b) t = 0 := by
    unfold tailWaves
    split
    · rfl
    · next h =>
      have hd : 0 < (leading b).d := by linarith only [(wave_speeds b).2.2.2.2 h]
      have ha : ramp X (point (leading b) t) = 0 :=
        ramp_off (hX.2.trans ((mul_nonneg hd.le ht.1).trans_eq (zero_add _).symm))
      simp [weighted,ha]
  unfold weighted at he
  simp only [column,place,gasState,pattern,weighted,List.map_cons,List.sum_cons,
    he,hu,hs,hr,(seams b).1]
  simp only [stretch,surface,contact,interface,J_base,show (back b).l = lake from rfl,lake]
  linear_combination t * hj

theorem contact_position (b : Branch) {t : ℝ} (ht : t ∈ Icc 0 (hit b)) :
    column b t 0 = contactU b*t := by
  have h : point (back b) t ≤ 0 :=
    (zero_add _).trans_le (mul_nonpos_of_nonpos_of_nonneg (wave_speeds b).2.1.le ht.1)
  simpa using water_position b ht (X := 0) ⟨h,le_rfl⟩

theorem covered (b : Branch) {t X : ℝ} (ht : t ∈ Ioc (0:ℝ) 0.5)
    (hX : X ∈ Ioo (-0.5*t) 0) :
    t ∈ Icc (0:ℝ) (hit b) ∧ point (back b) t < X := by
  have hp := (post (bracket b)).2
  have hc : 0.5 < cw 1 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs : (back b).d < -0.5 := neg_lt_neg (hc.trans (water_lax hp.1 hp.2).1)
  exact ⟨⟨ht.1.le,ht.2.trans (arrival b).1.1.le⟩,
    (zero_add _).trans_lt ((mul_lt_mul_of_pos_right hs ht.1).trans hX.1)⟩

theorem compressed_water (b : Branch) {t X : ℝ} (ht : t ∈ Ioc (0:ℝ) 0.5)
    (hX : X ∈ Ioo (-0.5*t) 0) :
    atLabel t X gasState (pattern b edge) = ⟨water,contactP b,contactU b⟩ ∧
    HasDerivAt (fun τ => column b τ X) (contactU b) t ∧
    HasDerivAt (column b t) (J water (contactP b)) X := by
  obtain ⟨hm,hb⟩ := covered b ht hX
  have ho := time_order b hm
  have hg : point (surface edge) t < X := ho.2.1.trans_lt hb
  have hi : X < point (interface b) t := by simpa [point,interface,contact] using hX.2
  have hl : atLabel t X gasState (pattern b edge) = (interface b).l := by
    simp only [pattern,atLabel,if_pos hg,if_pos hb,if_neg (not_lt_of_ge hi.le),(seams b).1]
  have hr := hi.trans_le ho.2.2.2.1
  have hv : ∀ f ∈ pattern b edge, point f t ≠ X := by
    simp only [pattern,List.forall_mem_cons]
    refine ⟨hg.ne,hb.ne,hi.ne',hr.ne',?_⟩
    have h := ho.2.2.2.2
    unfold tailWaves at h ⊢
    split at h
    · next e => simp [e]
    · next e => simp [e,(hr.trans_le h.1).ne']
  have ha := actual_motion (connected b edge) ho (compatible b edge) hv
  rw [hl] at ha
  exact ⟨hl,ha⟩

def lateral (b : Branch) (V : ℝ → ℝ) (t y : ℝ) :=
  V (Function.invFun (column b t) y)

theorem lateral_material (b : Branch) (V : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (hit b)) (X : Vec) :
    HasDerivAt (fun τ => sheet b V τ X 1) (lateral b V t (sheet b V t X 0)) t := by
  have hp : Function.Injective (column b t) := (increasing (connected b edge) (time_order b ht)).injective
  have he : sheet b V t X 0 = column b t (X 0) := by simp [sheet,layered,Pi.single_apply]
  rw [he,lateral,Function.leftInverse_invFun hp (X 0)]
  simpa [sheet,layered,Pi.single_apply] using (transverse_time 4 (X 1) (V (X 0)) 0 t).1

theorem water_gradient (b : Branch) {V : ℝ → ℝ} {t s : ℝ} {X : Vec}
    (ht : t ∈ Ioc (0:ℝ) 0.5) (hX : X 0 ∈ Ioo (-0.5*t) 0)
    (hv : HasDerivAt V s (X 0)) :
    HasDerivAt (fun τ => sheet b V τ X 0) (contactU b) t ∧
    FreeBoundary.spatial (sheet b V t) X = triangular (J water (contactP b)) (t*s) ∧
    jac (FreeBoundary.spatial (sheet b V t) X) = J water (contactP b) := by
  obtain ⟨_,hu,hj⟩ := compressed_water b ht hX
  have he := layered_gradient (X := X) hj hv t
  refine ⟨?_,he,?_⟩
  · simpa [sheet,layered,Pi.single_apply] using hu
  · rw [sheet,he]
    exact (normal_response water _ _ (Or.inl rfl)).1

theorem water_curl (b : Branch) {V : ℝ → ℝ} {t X s : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 0.5) (hX : X ∈ Ioo (-0.5*t) 0)
    (hv : HasDerivAt V s X) :
    HasDerivAt (lateral b V t) (s/J water (contactP b)) (column b t X) := by
  obtain ⟨hm,hb⟩ := covered b ht hX
  have hj : 0 < J water (contactP b) := (stretch_spec water (post (bracket b)).2.1.le).1.1
  have hp : Function.Injective (column b t) := (increasing (connected b edge) (time_order b hm)).injective
  let Q (y : ℝ) := X + (y-column b t X)/J water (contactP b)
  have hc : Continuous Q := by unfold Q; fun_prop
  have h : ∀ᶠ y in 𝓝 (column b t X), Q y ∈ Ioo (point (back b) t) 0 :=
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa [Q] using
      (show X ∈ Ioo (point (back b) t) 0 from ⟨hb,hX.2⟩)))
  apply (curl_trace (x := column b t X) hv hj).congr_of_eventuallyEq
  filter_upwards [h] with y hy
  have hq : column b t (Q y) = y := by
    rw [water_position b hm (Ioo_subset_Icc_self hy)]
    unfold Q
    rw [water_position b hm ⟨hb.le,hX.2.le⟩]
    field_simp
    ring
  have hi : Function.invFun (column b t) y = Q y :=
    (congrArg (Function.invFun (column b t)) hq.symm).trans (Function.leftInverse_invFun hp (Q y))
  exact congrArg V hi

theorem curl_strict {a b : Branch} (hab : a < b) {s : ℝ} (hs : s ≠ 0) :
    |s/J water (contactP b)| < |s/J water (contactP a)| :=
  curl_gain water (post (bracket b)).2.1.le (pressure_strict hab) hs

end Kasumi.Release
end
#print axioms Kasumi.Release.sheet_injective
#print axioms Kasumi.Release.water_position
#print axioms Kasumi.Release.contact_position
#print axioms Kasumi.Release.covered
#print axioms Kasumi.Release.compressed_water
#print axioms Kasumi.Release.lateral_material
#print axioms Kasumi.Release.water_gradient
#print axioms Kasumi.Release.water_curl
#print axioms Kasumi.Release.curl_strict
