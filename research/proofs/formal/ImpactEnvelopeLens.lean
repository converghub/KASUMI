import ImpactEnvelopeWindow
import ImpactEnvelopeInsert
import ImpactHessianJets

/-! Exact feasibility at one hidden point by two explicit inequalities per measurement. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {t u P T : ℝ}


theorem penalty_eq (a b : ℝ) :
    t/2 * ‖slope P T - slope a b‖^2 = penalty t P T a b := by
  rw [hessian_dual_norm]
  simp only [ContinuousLinearMap.sub_apply,slope_apply,fst,snd,penalty]
  ring

theorem tight_table {ι : Type*} [Finite ι] [Nonempty ι] {A : ι → Reading}
    (ht : 0 < t) (h : FitsTable t A) :
    ∃ F, BoundedLaw t F ∧ Reads A F := by
  apply finite_capped (site ∘ A) (fun i => (A i).U) (gradient ∘ A)
    cone_open cone_convex ht (fun i => (slope_mem _ _).mpr (h.1 i).2)
  intro i j hij
  simp only [Function.comp_apply,supports]
  simp only [gradient,penalty_eq,site,fst,snd]
  exact h.2 i j hij

theorem allows_iff (x : Plane) :
    Allows t p u P T f x ↔
    tangent f x p + t/2 * ‖slope P T - fderiv ℝ f x‖^2 < u ∧
      u + slope P T (x-p) + t/2 * ‖fderiv ℝ f x - slope P T‖^2 < f x := by
  have he : fderiv ℝ f x = slope (pval f x) (tval f x) := slope_full _
  rw [Allows,tangent_plane, norm_sub_rev (fderiv ℝ f x),he,penalty_eq,slope_apply,
    PiLp.sub_apply,PiLp.sub_apply]
  constructor <;> rintro ⟨h,g⟩ <;> exact ⟨h,by linarith⟩

theorem allows_of_fit (ht : 0 < t) (hF : BoundedLaw t F)
    (he : Fits f F S) (hn : p ∉ S) :
    ∀ x ∈ S, Allows t p (F p) (pval F p) (tval F p) f x := by
  intro x hx
  have hd : fderiv ℝ F p = slope (pval F p) (tval F p) := slope_full _
  have hne : x ≠ p := fun h => hn (h ▸ hx)
  rw [allows_iff,←hd,← tangent_congr (he x hx),←(he x hx).fderiv_eq,←(he x hx).eq_of_nhds]
  exact ⟨strict_gap ht hF hne, strict_gap ht hF hne.symm⟩

theorem window_iff (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f) (hn : p ∉ S) :
    u ∈ Window t p f S ↔ ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ x ∈ S, Allows t p u P T f x := by
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    exact ⟨_,_,neg_pos.mpr (hF p).1.gradient.1,(hF p).1.gradient.2,allows_of_fit ht hF he hn⟩
  · rintro ⟨a,b,ha,hb,h⟩
    obtain ⟨G,hG,he,hp,_⟩ := insert_capped cone_open cone_convex ht hs hf (u := u)
      (p := p) ((slope_mem a b).mpr ⟨ha,hb⟩) (fun x hx => (allows_iff x).mp (h x hx))
    exact ⟨G,hG,he,hp⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.penalty_eq
#print axioms Kasumi.Impact.Envelope.tight_table
#print axioms Kasumi.Impact.Envelope.allows_iff
#print axioms Kasumi.Impact.Envelope.allows_of_fit
#print axioms Kasumi.Impact.Envelope.window_iff
