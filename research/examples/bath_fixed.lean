import bath_memory

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open scoped NNReal
abbrev Square := slab × slab
abbrev Block := C(Square, Values)
def clipAt (x : ℝ) : slab := ⟨clip x,clipped x⟩
def readBlock (w : Block) : Flow := fun i t x => w (clipAt t,clipAt x) i
def safe (w : Block) : Flow := fun i t x => cap (readBlock w i t x)

variable {u v : Flow} {b β : ℝ} {A : ℝ → ℝ} {g : Profile}

theorem clipAt_cont : Continuous clipAt := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

theorem read_cont (w : Block) (i : Idx) : Cts (readBlock w i) :=
  (continuous_apply i).comp (w.continuous.comp ((clipAt_cont.comp continuous_fst).prodMk
    (clipAt_cont.comp continuous_snd)))

theorem read_at (w : Block) (a : Square) (i : Idx) :
    readBlock w i a.1 a.2 = w a i := by
  have h (x : slab) : clipAt x = x := Subtype.ext
    (show clip x = x by rw [clip,min_eq_right x.property.2,max_eq_right x.property.1])
  rw [readBlock,h,h]

theorem safe_cont (w : Block) (i : Idx) : Cts (safe w i) :=
  continuous_const.max (continuous_const.min (read_cont w i))

theorem safe_size (w : Block) : Controlled (safe w) 1 := fun _ _ _ _ _ => capped _

theorem block_near (w z : Block) : Near (safe w) (safe z) (dist w z) := by
  intro i t _ x _
  refine (clip_error (-1) _ _).trans ?_
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (w (clipAt t,clipAt x)) (z (clipAt t,clipAt x)) i).trans
    (ContinuousMap.dist_apply_le_dist _)

theorem energy_continuous (hu : ∀ i, Cts (u i)) : Continuous (storeE u) := by
  apply continuous_finset_sum
  intro i _
  have hc : Continuous (Function.uncurry (fun t x => (u i t x)^2/2)) :=
    ((hu i).pow 2).div_const 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_const

theorem rate_continuous (β : ℝ) (ha : Continuous A) (g : Profile) (hu : ∀ i, Cts (u i)) :
    Continuous (rateK β A g u) := by
  have he := energy_continuous hu
  unfold rateK clip heatIn
  fun_prop

theorem drive_cont (β : ℝ) (ha : Continuous A) (g : Profile) (hu : ∀ i, Cts (u i))
    (i : Idx) : Cts (drive β A g u i) :=
  ((rate_continuous β ha g hu).comp continuous_fst).mul
    ((Continuous.comp (hu (flipRay i))
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))).sub (hu i))

def readOn (u : Flow) (hc : ∀ i, Box 0 1 1 (u i)) : Block where
  toFun a i := u i a.1 a.2
  continuous_toFun := continuous_pi fun i => (hc i).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun a => ⟨a.1.property,a.2.property⟩)

def step (β : ℝ) (ha : Continuous A) (hg : Initial b g) (w : Block) : Block :=
  readOn (run b g (drive β A g (safe w)))
    (fun i => (run_cont hg (drive_cont β ha g (safe_cont w)) i).continuousOn)

theorem step_size (hβ : β ∈ slab) (hb : b ∈ slab) (ha : Continuous A)
    (hg : Initial b g) (w : Block) :
    Controlled (run b g (drive β A g (safe w))) 1 :=
  run_size hb hg (drive_cont β ha g (safe_cont w)) (drive_size hβ A g (safe_size w))

theorem contraction (hβ : β ∈ slab) (hb : b ∈ slab) (ha : Continuous A)
    (hg : Initial b g) : ContractingWith (1/2) (step β ha hg) := by
  refine ⟨half_lt_self one_pos,LipschitzWith.of_dist_le_mul (fun w z => ?_)⟩
  have he := drive_error hβ A g (fun i => (safe_cont w i).continuousOn)
    (fun i => (safe_cont z i).continuousOn) (safe_size w) (safe_size z) (block_near w z)
  have hr := run_error hb g (drive_cont β ha g (safe_cont w))
    (drive_cont β ha g (safe_cont z)) he
  have hd : 0 ≤ dist w z/2 := by positivity
  rw [show ((1/2:ℝ≥0):ℝ) * dist w z = dist w z/2 by push_cast; ring,ContinuousMap.dist_le hd]
  intro a
  rw [dist_pi_le_iff hd]
  intro i
  rw [Real.dist_eq]
  exact hr i _ a.1.property _ a.2.property

theorem block_exists (hβ : β ∈ slab) (hb : b ∈ slab) (ha : Continuous A)
    (hg : Initial b g) : ∃! w, step β ha hg w = w := by
  have hc := contraction hβ hb ha hg
  exact ⟨_,hc.fixedPoint_isFixedPt,fun _ hx => hc.fixedPoint_unique hx⟩

end Kasumi.Bath
end
#print axioms Kasumi.Bath.clipAt_cont
#print axioms Kasumi.Bath.read_cont
#print axioms Kasumi.Bath.read_at
#print axioms Kasumi.Bath.safe_cont
#print axioms Kasumi.Bath.safe_size
#print axioms Kasumi.Bath.block_near
#print axioms Kasumi.Bath.energy_continuous
#print axioms Kasumi.Bath.rate_continuous
#print axioms Kasumi.Bath.drive_cont
#print axioms Kasumi.Bath.step_size
#print axioms Kasumi.Bath.contraction
#print axioms Kasumi.Bath.block_exists
