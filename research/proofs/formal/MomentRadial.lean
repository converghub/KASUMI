import MomentZoom

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {r t : ℝ}

theorem grid_affine (ha : a.lo=affine x t b.lo) (hb : a.hi=affine x t b.hi)
    (N : ℕ) (ψ : ℝ) (E : Jet) :
    testSum (ringTrain b N ψ).points (zoom E x t 0) =
    testSum (ringTrain a N ψ).points (E 0) := by
  simp only [ringTrain,grid_sum,zoom,pow_zero,one_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (E 0)
  rw [midpoint,midpoint,span,span,ha,hb]
  unfold affine
  ring

theorem scale_amplitude (ha : a.lo=affine x t b.lo) (hb : a.hi=affine x t b.hi)
    (N : ℕ) : amplitude a N=t^N*amplitude b N := by
  have he : span a/2=t*(span b/2) := by
    rw [span,span,ha,hb];unfold affine;ring
  rw [amplitude,amplitude,he,mul_pow]
  ring

variable (h : Smooth a (N+1) D)
include h

theorem radius_eq {c : Range} (hl : a.lo ≤ c.lo) (hh : c.hi ≤ a.hi)
    (he : c.lo=affine x t b.lo) (hf : c.hi=affine x t b.hi) :
    extremum b N (zoom (extend a D (N+1)) x t) = extremum c N D := by
  have hv (S : Train c) : testSum S.points (extend a D (N+1) 0) = testSum S.points (D 0) :=
    congrArg List.sum (List.map_congr_left fun _ hp => original h (by omega)
      ⟨hl.trans (S.valid _ hp).1,(S.valid _ hp).2.trans hh⟩)
  rw [extremum,extremum,diff,diff,grid_affine he hf,grid_affine he hf,hv,hv]

theorem ratio_at (hn : 2≤N) (hb : b.lo<b.hi) (hx : x=b.lo ∨ x=b.hi)
    (ht : 0<t) :
    ∃ z, Admits a z ∧ velocity b N (extend a D (N+1)) x t=
      N*t^(N-1)*amplitude b N*D N z := by
  obtain ⟨w,_,he⟩ := differential (zoom_smooth h b x t) hn le_rfl hb le_rfl hx
  refine ⟨atEdge a (affine x t w),on_edge a _,?_⟩
  apply mul_left_cancel₀ ht.ne'
  rw [velocity_eq,he]
  simp only [zoom,extend,Nat.add_sub_cancel,Nat.sub_self,continued]
  have hv : t^N=t^(N-1)*t := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hv]
  ring

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.grid_affine
#print axioms Kasumi.Buried.Moment.scale_amplitude
#print axioms Kasumi.Buried.Moment.radius_eq
#print axioms Kasumi.Buried.Moment.ratio_at
