import ImpactCoarseRows

/-! A constructive maximizer. Choose the square-root cut at the
shock, tile the rest on each side, then split each slab into equally
high rows. Both mesh extents apply even to cells far from the wave. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory Finset

def Narrow (H : ℝ) (μ : Measure Vec) : Prop :=
  ∃ l r : ℝ, l ≤ r ∧ r-l ≤ H ∧ μ = slab l r

variable {μ : Measure Vec} {H l r x a b : ℝ} {D : Front} {f : Frame}

theorem narrow_tiling (hh : 0 < H) (hl : l ≤ r) :
    ∃ (n : ℕ) (m : Fin n → Measure Vec), slab l r = ∑ j, m j ∧ ∀ j, Narrow H (m j) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-l)/H)
  let δ := (r-l) * dy n
  have hd : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr hl) (dy_pos n).le
  have he : ((n:ℝ)+1)*δ = r-l := by unfold δ; rw [mul_left_comm,dy_span,mul_one]
  have hw : δ ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
    linarith only [he,hh,(div_lt_iff₀ hh).mp hn]
  refine ⟨n+1,fun j => strip l δ j,?_,?_⟩
  · rw [strips_span l hd,Nat.cast_succ,he,add_sub_cancel]
  intro j
  refine ⟨l+j.val*δ,l+(j.val+1)*δ,?_,?_,rfl⟩ <;> linarith only [hw,hd]

theorem narrow_focus (hh : 0 < H) (ha : l ≤ a) (hb : b ≤ r) (hw : b-a = H) :
    ∃ (p q : ℕ) (m : Option (Fin p ⊕ Fin q) → Measure Vec), slab l r = ∑ j, m j ∧
      (∀ j, Narrow H (m j)) ∧ m none = slab a b := by
  obtain ⟨p,u,hp,hu⟩ := narrow_tiling hh ha
  obtain ⟨q,v,hq,hv⟩ := narrow_tiling hh hb
  let m : Option (Fin p ⊕ Fin q) → Measure Vec := fun j => j.elim (slab a b) (Sum.elim u v)
  have hab := (sub_pos.mp (hw.symm ▸ hh : 0 < b-a)).le
  refine ⟨p,q,m,?_,?_,rfl⟩
  · rw [Fintype.sum_option,Fintype.sum_sum_type]
    change slab l r = slab a b + ((∑ j, u j) + ∑ j, v j)
    rw [←hp,←hq,←add_assoc,add_comm (slab a b),
      ←slab_join ha hab,←slab_join (ha.trans hab) hb]
  rintro (_|j)
  · exact ⟨a,b,hab,hw.le,rfl⟩
  cases j with
  | inl i => exact hu i
  | inr i => exact hv i

theorem row_middle (n : ℕ) (j : Fin (n+1)) (hh : 0 < H)
    (ha : x-a = leftOpt D H) (hb : b-x = rightOpt D H)
    (hm : Moments f (rows n j (slab a b)))
    (hc : Cut f (rows n j (slab a b)) 0 D (Plane x)) :
    variance f (rows n j (slab a b)) 0 = peak D * (H * dy n) := by
  obtain ⟨hl,hr,_,_⟩ := optimal_split D H hh
  have hx : a ≤ x := (sub_pos.mp (ha.symm ▸ hl : 0 < x-a)).le
  have hy : x ≤ b := (sub_pos.mp (hb.symm ▸ hr : 0 < b-x)).le
  have hv := box_split_volume (rowBase n j) hx hy
  rw [cut_variance hm hc,row_restrict,hv.1,hv.2,row_area,ha,hb,
    show leftOpt D H * dy n = leftOpt D (H*dy n) by unfold leftOpt; ring,
    show rightOpt D H * dy n = rightOpt D (H*dy n) by unfold rightOpt; ring]
  exact peak_attained D (mul_pos hh (dy_pos n))

variable {C : Type} [Fintype C] {m : C → Measure Vec}

def subdivide (m : C → Measure Vec) (n : ℕ) (j : C × Fin (n+1)) := rows n j.2 (m j.1)

theorem row_grid (hp : slab l r = ∑ j, m j) (hw : ∀ j, Narrow H (m j)) (n : ℕ) :
    slab l r = ∑ j, subdivide m n j ∧ ∀ j, UniformRows H (dy n) (subdivide m n j) := by
  constructor
  · rw [Fintype.sum_prod_type,hp]
    apply sum_congr rfl
    intro j _
    obtain ⟨a,b,_,_,he⟩ := hw j
    simp only [subdivide,he]
    exact row_partition n a b
  rintro ⟨i,j⟩
  obtain ⟨a,b,hab,hb,he⟩ := hw i
  exact ⟨rowBase n j,a,b,hab,hb,row_height n j,by rw [subdivide,he,row_restrict]⟩

theorem row_maximum (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hp : slab l r = ∑ j, m j) (hw : ∀ j, Narrow H (m j)) (hh : 0 < H) (i : C)
    (hi : m i = slab (x-leftOpt D H) (x+rightOpt D H)) (n : ℕ) :
    (∑ j, variance f (subdivide m n j) 0) = peak D * H := by
  obtain ⟨hs,hu⟩ := row_grid hp hw n
  refine le_antisymm (slice_bound h hc hs hh.le (fun j => cartesian_slice x (row_box (hu j)))) ?_
  rw [Fintype.sum_prod_type]
  have he (j : Fin (n+1)) : variance f (subdivide m n (i,j)) 0 = peak D * (H*dy n) := by
    have hm := moments_piece h hs (i,j)
    have hg := cut_mono hc (piece_le hs (i,j))
    simp only [subdivide,hi] at hm hg ⊢
    exact row_middle n j hh (sub_sub_cancel _ _) (add_sub_cancel_left _ _) hm hg
  refine le_trans ?_ (single_le_sum
    (f := fun k => ∑ j, variance f (subdivide m n (k,j)) 0)
    (fun _ _ => sum_nonneg fun _ _ => variance_nonneg (moments_piece h hs _) _) (mem_univ i))
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  rw [mul_left_comm,mul_left_comm _ H,dy_span,mul_one]

theorem optimal_grid (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hh : 0 < H) (hl : H ≤ x-l) (hr : H ≤ r-x) (n : ℕ) :
    ∃ (k : ℕ) (m : Fin k → Measure Vec), slab l r = ∑ j, m j ∧
      (∀ j, UniformRows H (dy n) (m j)) ∧ (∑ j, variance f (m j) 0) = peak D * H := by
  obtain ⟨hp,hq,hw,_⟩ := optimal_split D H hh
  have ha : l ≤ x-leftOpt D H := by linarith only [hp,hq,hw,hl]
  have hb : x+rightOpt D H ≤ r := by linarith only [hp,hq,hw,hr]
  obtain ⟨p,q,u,hu,hb',he⟩ := narrow_focus hh ha hb (by linarith only [hw])
  obtain ⟨hm,hy⟩ := row_grid hu hb' n
  let e := (Fintype.equivFin (Option (Fin p ⊕ Fin q) × Fin (n+1))).symm
  refine ⟨_,fun i => subdivide u n (e i),hm.trans (e.sum_comp _).symm,fun i => hy _,?_⟩
  exact (e.sum_comp (fun j => variance f (subdivide u n j) 0)).trans
    (row_maximum h hc hu hb' hh none he n)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.narrow_tiling
#print axioms Kasumi.Impact.Coarse.narrow_focus
#print axioms Kasumi.Impact.Coarse.row_middle
#print axioms Kasumi.Impact.Coarse.row_grid
#print axioms Kasumi.Impact.Coarse.row_maximum
#print axioms Kasumi.Impact.Coarse.optimal_grid
