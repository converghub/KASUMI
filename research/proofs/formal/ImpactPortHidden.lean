import ImpactPortBand
import ImpactPortRoot

/-! All admissible interior experiments allow retuning the relative drift without changing the gas measurements or net mechanical fluxes. Positive drag is a free coordinate on this curve. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

def drive (r : Rig) (W : ℝ) (hw : 0 < W) : Atlas.Rail.Drive :=
  {r.d with W := W, drift := hw}

theorem freely (hr : InteriorRun r c T) (hb : Band c a b) {D : ℝ} (hd : 0 < D) :
    ∃ q g, Alternative r f c v T q g ∧
      physicalChannels (report q g c v T a b) =
      ![(report r f c v T a b).front,D,(report r f c v T a b).fluid,
        (report r f c v T a b).solid,(report r f c v T a b).slip] := by
  have hm := block_positive r hb.ordered
  have hk := fade_pos hr.start
  let W := Real.sqrt (D/(blockMass r a b * fade T))
  have hw : 0 < W := Real.sqrt_pos.mpr (div_pos hd (mul_pos hm hk))
  let d := drive r W hw
  let q := {r with d := d}
  let g := varied f 0 (by norm_num)
  have hq : InteriorRun q c T := ⟨hr.fixed,hr.start,hr.duration,hr.order,hr.pressure⟩
  refine ⟨q,g,adjusted_alternative f v hr d rfl hq 0 (by norm_num),?_⟩
  obtain ⟨_,hf,hs,hl⟩ := chamber_laws f c v hr.fixed hb.ordered hr.start
  obtain ⟨hd',hf',hs',hl'⟩ := chamber_laws g c v hq.fixed hb.ordered hr.start
  funext i
  fin_cases i
  · simpa only [zero_mul,add_zero] using profiled_front (T:=T) (a:=a) (b:=b) f c v hr.fixed
      0 (by norm_num) d
  · apply hd'.trans
    change blockMass r a b * fade T * Real.sqrt (D/(blockMass r a b * fade T))^2 = D
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (mul_pos hm hk).ne']
  · exact hf'.trans hf.symm
  · exact hs'.trans hs.symm
  exact hl'.trans hl.symm

theorem shear_pos (hr : InteriorRun r c T) (hb : Band c a b) :
    let d := report r f c v T a b
    0 < d.fluid ∧ 0 < d.solid ∧ d.solid ≤ 7*d.fluid := by
  have h := hr.duration.le.trans (min_le_left _ _)
  have hk := r.d.stiffness
  have ht := hr.start
  have hν := r.d.viscosity
  have hu := r.d.shear
  have hm := block_positive r hb.ordered
  have hc : T*r.d.k ≤ r.d.ν := (le_div_iff₀ hk).mp h
  have he : 0 < r.d.ν*T-r.d.k*T^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hc ht.le,mul_pos hν ht]
  obtain ⟨_,hf,hs,_⟩ := chamber_laws f c v hr.fixed hb.ordered hr.start
  dsimp only
  rw [hf,hs]
  refine ⟨by positivity,by positivity,?_⟩
  linarith only [show 0 ≤ blockMass r a b*r.d.k*T^2*r.d.α^2 by positivity]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.freely
#print axioms Kasumi.Impact.Port.shear_pos
