import BandPivotResidual

/-! An interval extension for uncertain totals, and a check on the
scalar defect that can be added to the measured interface residual. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}
variable (hs : Split P.S P.C A D T) (hb : Base A P.H P.m z) (he : project P.m z (A P.e)=0)
    (hr : ∀ v, project P.m z (A v)=0 → ∃ t : ℝ, v=t•P.e)
    (hl : P.pinnedAt l) (hw : P.C w=P.e) (hd : P.pivot β≠0)
    (hα : P.alpha≠0)

def robust (B₀ a₀ t₁ E γ : ℝ) := least (B₀-t₁-E) a₀ B₀ γ

theorem envelope {B₀ a₀ t₁ E γ : ℝ} (ha : 0<a₀) (hg : γ≤1) (hE : 0≤E) :
    robust B₀ a₀ t₁ E γ ≤ β ↔
      0≤β ∧ ∀ (B a t r : ℝ), B₀≤B → a₀≤a → t≤t₁ → |r|≤E → γ*B≤B-t+a*β+r := by
  rw [robust,minimal ha]
  constructor
  · rintro ⟨hb,hd'⟩
    refine ⟨hb,fun B a t r hB ha' ht hr' => ?_⟩
    have hL := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hg)
    have hR := mul_le_mul_of_nonneg_right ha' hb
    linarith only [hd',hL,hR,ht,(abs_le.mp hr').1]
  rintro ⟨hb,h⟩
  have hx := h B₀ a₀ t₁ (-E) le_rfl le_rfl le_rfl (by rw [abs_neg,abs_of_nonneg hE])
  exact ⟨hb,by linarith only [hx]⟩

def Scheme.defect (P : Scheme V) (β : ℝ) (b v : V) (c : ℝ) :=
  c*P.pivot β-(P.m b-P.eta v)

theorem defect_total (P : Scheme V) (β : ℝ) (b v : V) (c : ℝ) :
    P.m (residual P.S P.C b P.e c (v-c•P.aux β))=P.defect β b v c := by
  rw [total_residual,map_sub,map_smul,smul_eq_mul,Scheme.defect,pivot_response]
  ring

include hs hb he in
theorem perturbed (β : ℝ) (b : V) (y : W) (c : ℝ) :
    let v := state P.H D b y
    let q := v-c•P.aux β
    P.S (P.C q+c•P.e)-b =
      project P.m z (D (T q-y))+(P.defect β b v c/P.m z)•z := by
  dsimp only
  change residual P.S P.C b P.e c _ = _
  rw [ledger hs b P.e z P.m c _ y,base_projection hb he,defect_total,zero_add]

theorem defect_bound (P : Scheme V) (β : ℝ) (b v : V) {c d' E L : ℝ}
    (hd' : |P.pivot β-d'|≤E) (hc : |c*d'-(P.m b-P.eta v)|≤L) :
    |P.defect β b v c|≤|c| * E+L := by
  have ht : P.defect β b v c=c*(P.pivot β-d')+(c*d'-(P.m b-P.eta v)) := by
    rw [Scheme.defect]; ring
  rw [ht]
  refine (abs_add_le ..).trans (add_le_add ?_ hc)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hd' (abs_nonneg _)

theorem offset_bound (P : Scheme V) (β : ℝ) (b v : V) {c γ E : ℝ}
    (hf : γ*P.mass≤P.pivot β) (hg : 0<γ*P.mass) (h : |P.defect β b v c|≤E) :
    |c-P.offset β b v|≤E/(γ*P.mass) := by
  have hpos := hg.trans_le hf
  have ht : P.defect β b v c=(c-P.offset β b v)*P.pivot β := by
    rw [Scheme.defect,Scheme.offset,sub_mul,div_mul_cancel₀ _ hpos.ne']
  rw [ht,abs_mul,abs_of_pos hpos] at h
  exact (le_div_iff₀ hg).mpr ((mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans h)

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.envelope
#print axioms Kasumi.BandPivot.defect_total
#print axioms Kasumi.BandPivot.perturbed
#print axioms Kasumi.BandPivot.defect_bound
#print axioms Kasumi.BandPivot.offset_bound
