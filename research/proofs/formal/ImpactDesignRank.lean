import ImpactDesignMinimax

/-! Adaptive rank obstruction. Normalize a direction in the kernel of the observations chosen along one noiseless path. Two admissible experiments then follow the same path. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

variable {x : Heat}

def route (T p : ℝ) (x : Heat) (tree : Survey Channel l) : Heat →ₗ[ℝ] Fin l → ℝ :=
  LinearMap.pi (fun i => scalar T p (visited (response T p x) .flat tree i))

theorem kernel_vector {A : Heat →ₗ[ℝ] Fin l → ℝ} (h : ¬ Function.Injective A) :
    ∃ z : Heat, ∃ j, z j = 1 ∧ (∀ i, |z i| ≤ 1) ∧ A z = 0 := by
  rw [Function.Injective] at h
  push_neg at h
  obtain ⟨x,w,he,hx⟩ := h
  let y := x-w
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have ha : A y = 0 := by rw [show y=x-w from rfl,map_sub,he,sub_self]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) Finset.univ_nonempty
  have hu (k) : |y k| ≤ |y i| := hi k (Finset.mem_univ _)
  have hp : y i ≠ 0 := by
    intro h
    exact hy (funext fun j => by simpa [h] using hu j)
  refine ⟨(y i)⁻¹ • y,i,inv_mul_cancel₀ hp,fun k => ?_,by rw [map_smul,ha,smul_zero]⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hp),mul_one]
  exact hu k

theorem short_path (hl : l < 5) (A : Heat →ₗ[ℝ] Fin l → ℝ) :
    ¬Function.Injective A := by
  intro h
  have hh := LinearMap.finrank_le_finrank_of_injective h
  simp [Heat] at hh
  omega

theorem first_heat (hb : Band c a b) (w : Case r f c v T) (d : Grid) (i : Fin 5) :
    full f v a b w d (i.castLE (by decide)) = heatOf f v a b w i := by
  rw [matched_full f v hb]
  fin_cases i <;> rfl

def performs (r : Rig) (f : Profile) (c : Arc) (v : Vec) (hp : 0 < p)
    (T a b : ℝ) (d : Grid) (tree : Survey Channel l) (e : Channel → ℝ) (B : ℝ) :=
  ∀ (w : Case r f c v T) (y : Channel → ℝ),
    (∀ i, |y i-record f v hp a b w i| ≤ e i) →
      ∀ i, |surveyRun y tree i-full f v a b w d i| ≤ B

theorem deficient (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l (tree : Survey Channel l) d e B, 0 ≤ e →
    performs r f c v hp T a b d tree e B →
    (¬ Function.Injective (route T p (physicalChannels (report r f c v T a b)) tree)) →
      δ ≤ B := by
  obtain ⟨δ,hδ,hw⟩ := unit_window f v hr hb
  refine ⟨δ,hδ,fun l tree d e B he ht h => ?_⟩
  obtain ⟨z,j,hj,hz,ha⟩ := kernel_vector h
  let x := physicalChannels (report r f c v T a b)
  let y := response T p x
  let k := j.castLE (by decide : 5 ≤ 8)
  have H (t : ℝ) (hx : |t| ≤ δ) : |surveyRun y tree k-(x j+t)| ≤ B := by
    obtain ⟨q,g,hq,hg⟩ := hw z hz t hx
    let w : Case r f c v T := ⟨(q,g),hq⟩
    have hg' : heatOf f v a b w = x+t • z := hg
    let u := record f v hp a b w
    have hh : surveyRun y tree = surveyRun u tree := by
      apply common_answers _ _ .flat
      intro i
      let L := scalar T p (visited y .flat tree i)
      have hL : L z = 0 := congrFun ha i
      unfold u
      rw [matched_record f v hp hb,hg']
      change L x = L (x+t • z)
      rw [map_add,map_smul,hL,smul_zero,add_zero]
    have hf := ht w u (fun i => by simp only [u,sub_self,abs_zero]; exact he i) k
    rw [first_heat f v hb w d j,hg',Pi.add_apply,Pi.smul_apply,smul_eq_mul,hj,mul_one]
      at hf
    rw [hh]
    exact hf
  linarith only [(abs_le.mp (H δ (abs_of_pos hδ).le)).1,
    (abs_le.mp (H (-δ) (by rw [abs_neg,abs_of_pos hδ]))).2]

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.kernel_vector
#print axioms Kasumi.Impact.Port.Design.short_path
#print axioms Kasumi.Impact.Port.Design.first_heat
#print axioms Kasumi.Impact.Port.Design.deficient
