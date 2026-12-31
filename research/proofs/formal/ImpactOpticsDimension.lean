import ImpactOpticsKnown

/-! An adaptive strategy that knows the exact initial drag amplitude still incurs a fixed positive error with fewer than four scalar thermal readings. The obstruction is independent of all grids and all noise levels. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

open Design (Grid)
open Filter


def finiteKnown (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (d : Grid) (l : ℕ) (B : ℝ) :=
  ∃ s : ℝ → Survey (View c p a b) l, Port.calibrated r f c v p T a b ε
    (target c v T a b d.m d.n d.j) (fun u y => surveyRun y (s u)) B

theorem unit_fixed (c : Arc) (hl : l < 4) (S : Fin l → Lens) :
    ∃ z : Heat, ∃ j, z j = 1 ∧ (∀ i, |z i| ≤ 1) ∧ z 1 = 0 ∧ lensDesign c S z = 0 := by
  obtain ⟨y,hy,h₁,he⟩ := null_fixed c hl S
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|) Finset.univ_nonempty
  have hm (i) : |y i| ≤ |y j| := hj i (Finset.mem_univ _)
  have hp : y j ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa [h] using hm i
  refine ⟨(y j)⁻¹ • y,j,inv_mul_cancel₀ hp,fun i => ?_,by simp [h₁],by
    rw [map_smul,he,smul_zero]⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hp),mul_one]
  exact hm i

theorem known_dimension (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ∀ d l B, l < 4 →
      finiteKnown r f c v p T a b ε d l B → δ ≤ B := by
  obtain ⟨δ,hδ,hd⟩ := unit_window f v hr hb
  refine ⟨δ,hδ,?_⟩
  rintro ε he d l B hl ⟨s,hs⟩
  let y := scan r f c p T a b
  let u := amplitude r a b
  let w := fourth v hp hb 0
  let S := visited y w (s u)
  let x := physicalChannels (report r f c v T a b)
  obtain ⟨z,j,hj,hz,h₁,hk⟩ := unit_fixed c hl fun i => (S i).chamber
  let k := j.castLE (by decide : 5 ≤ 8)
  have h (t : ℝ) (ht : |t| ≤ δ) : |surveyRun y (s u) k-(x j+t)| ≤ B := by
    obtain ⟨q,g,hq,hg⟩ := hd z hz t ht
    have ha : amplitude q a b = u :=
      same_amplitude f v hr hb (g:=g) hq.admissible
        (by simpa [h₁,physicalChannels] using congrFun hg 1)
    have hu : surveyRun y (s u) = surveyRun (scan q g c p T a b) (s u) := by
      apply common_answers _ _ w
      intro i
      change scan r f c p T a b (S i) = scan q g c p T a b (S i)
      rw [scan_law f v hr hb,scan_law g v hq.admissible hb,hg,map_add,map_smul,
        show lensForm c (S i).chamber z = 0 from congrFun hk i,smul_zero,add_zero]
    have hh := hq.admissible
    have hv := hs q g hq (scan q g c p T a b) (fun _ => by simpa using he) k
    have hq' : target c v T a b d.m d.n d.j q g k = x j+t := by
      rw [target,band_lift g v hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _))
        d.layers d.steps]
      rw [hg]
      have heq : ∀ a : Heat, lift (meshStep T d.n) d.m d.n d.j a k = a j :=
        fun _ => by unfold k; fin_cases j <;> rfl
      rw [heq,Pi.add_apply,Pi.smul_apply,hj,smul_eq_mul,mul_one]
    rw [hq',ha] at hv
    rw [hu]
    exact hv
  have h₀ := (abs_le.mp (h δ (abs_of_pos hδ).le)).1
  have h₂ := (abs_le.mp (h (-δ) (by rw [abs_neg,abs_of_pos hδ]))).2
  linarith only [h₀,h₂]

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.unit_fixed
#print axioms Kasumi.Impact.Port.Optics.known_dimension
