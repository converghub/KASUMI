import Periodic
import SmoothBase

/-! Alternative periodic extension. Put the section flux on the last
column and retain the unit cap on each of the two periodic fields.
A run of at most m consecutive horizontal shifts touches this seam at
most once. -/

noncomputable section
namespace Kasumi.Grid.Periodic
variable {m : ℕ}

def interior (f : Face (2*m) (2*m) → ℝ) (a x : ℕ) : ℝ :=
  if x = m then 0 else hor f a x

def cropped (f : Face (2*m) (2*m) → ℝ) (i : HalfSite m) : ℝ :=
  interior f i.1.val (i.2.val+1)

def seam (f : Face (2*m) (2*m) → ℝ) (i : HalfSite m) : ℝ :=
  if i.2.val + 1 = m then hor f i.1.val m else 0

theorem cropped_bound {f : Face (2*m) (2*m) → ℝ}
    (hf : Fits (unitGrid (2*m) (2*m)) f) (i : HalfSite m) :
    |cropped f i| ≤ 1 := by
  unfold cropped interior
  split
  · simp
  · exact hor_bound hf _ _

theorem seam_bound {f : Face (2*m) (2*m) → ℝ}
    (hf : Fits (unitGrid (2*m) (2*m)) f) (i : HalfSite m) :
    |seam f i| ≤ 1 := by
  unfold seam
  split
  · exact hor_bound hf _ _
  · simp

theorem cropped_decompose (f : Face (2*m) (2*m) → ℝ) (i : HalfSite m) :
    div (unitGrid (2*m) (2*m)) f (site i) =
      cropped f i - cropped f (left m i) +
        (vertical f i - vertical f (up m i)) + seam f i := by
  have hs := previous (g := interior f i.1.val) (by simp [interior,hor]) i.2
  have hv := previous (g := fun y => ver f y i.2.val) (by simp [ver]) i.1
  rw [stencil]
  change hor f i.1.val (i.2.val+1) - hor f i.1.val i.2.val +
     (ver f (i.1.val+1) i.2.val - ver f i.1.val i.2.val) =
     interior f i.1.val (i.2.val+1) - interior f i.1.val ((prev m i.2).val+1) +
     (ver f (i.1.val+1) i.2.val - ver f ((prev (2*m) i.1).val+1) i.2.val) + seam f i
  rw [hs,hv]
  unfold interior seam
  rw [if_neg i.2.isLt.ne]
  split
  · rename_i h; rw [h]; ring
  · ring

theorem rotated_column (i : HalfSite m) {t : ℕ} (ht : t < m) :
    (((left m : HalfSite m → HalfSite m)^[t] i).2.val) =
      if t ≤ i.2.val then i.2.val - t else i.2.val + m - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have he (p : HalfSite m) : (left m p).2.val =
        if p.2.val = 0 then m-1 else p.2.val-1 := rfl
    rw [he,ih (by omega)]
    split_ifs <;> first | contradiction | omega

theorem seam_unique (f : Face (2*m) (2*m) → ℝ) (i : HalfSite m)
    {a b : ℕ} (ha : a < m) (hb : b < m)
    (h₁ : seam f ((left m : HalfSite m → HalfSite m)^[a] i) ≠ 0)
    (h₂ : seam f ((left m : HalfSite m → HalfSite m)^[b] i) ≠ 0) : a = b := by
  have hl (j : HalfSite m) (hj : seam f j ≠ 0) : j.2.val + 1 = m := by
    by_contra h
    exact hj (if_neg h)
  have hs := hl _ h₁
  have ht := hl _ h₂
  rw [rotated_column _ ha] at hs
  rw [rotated_column _ hb] at ht
  split_ifs at hs ht <;> omega

end Kasumi.Grid.Periodic
#print axioms Kasumi.Grid.Periodic.cropped_decompose
#print axioms Kasumi.Grid.Periodic.seam_unique

namespace Kasumi.Grid.Periodic
open Finset Smooth
variable {m : ℕ}

private theorem sq_at_most_one (s : ℕ) (g : ℕ → ℝ)
    (hu : ∀ a < s, ∀ b < s, g a ≠ 0 → g b ≠ 0 → a = b) :
    (∑ a ∈ range s, g a)^2 = ∑ a ∈ range s, (g a)^2 := by
  rw [sq,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum,sum_eq_single_of_mem a ha,sq]
  intro b hb hba
  by_cases h : g a = 0
  · rw [h,zero_mul]
  have hb0 : g b = 0 := by
    by_contra h'
    exact hba (hu _ (mem_range.mp hb) _ (mem_range.mp ha) h' h)
  rw [hb0,mul_zero]

theorem seam_energy (hm : 0 < m) {f : Face (2*m) (2*m) → ℝ}
    (hf : Fits (unitGrid (2*m) (2*m)) f) : energy (seam f) ≤ 2 * (m:ℝ) := by
  rw [energy,Fintype.sum_prod_type]
  let last : Fin m := ⟨m-1,by omega⟩
  have hs (a : Fin (2*m)) :
      (∑ b : Fin m, (seam f (a,b))^2) ≤ 1 := by
    rw [sum_eq_single_of_mem last (mem_univ _)]
    · have hb := seam_bound hf (a,last)
      simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hb
    intro b _ hne
    have hc : b.val+1 ≠ m := by
      intro he
      apply hne
      apply Fin.ext
      dsimp [last]
      omega
    simp [seam,hc]
  have ht := sum_le_sum (s := univ) fun a _ => hs a
  simpa only [sum_const,card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] using ht

/-- Exact scaling up to one traversal of the horizontal cycle. -/
theorem seam_box (f : Face (2*m) (2*m) → ℝ) (s : ℕ) (hs : 0 < s) (hw : s ≤ m) :
    (s:ℝ) * energy (box (left m) s (seam f)) = energy (seam f) := by
  let g := fun i => (seam f i)^2
  have he (i : HalfSite m) :
      (s:ℝ)*(box (left m) s (seam f) i)^2 = box (left m) s g i := by
    let u (a : ℕ) := seam f ((left m : HalfSite m → HalfSite m)^[a] i)
    have hsq : (∑ a ∈ range s, u a)^2 = ∑ a ∈ range s, (u a)^2 :=
      sq_at_most_one s u (fun _ ha _ hb => seam_unique f i (ha.trans_le hw) (hb.trans_le hw))
    change (s:ℝ) * ((∑ a ∈ range s, u a) / s)^2 = (∑ a ∈ range s, (u a)^2) / s
    rw [div_pow,hsq,sq,mul_div_assoc',← div_div, mul_div_cancel_left₀]
    exact (Nat.cast_pos.mpr hs).ne'
  rw [energy,mul_sum]
  simp_rw [he]
  exact box_total _ hs g

end Kasumi.Grid.Periodic

namespace Kasumi.Grid
open Periodic Smooth

theorem periodic_seam (m : ℕ) (hm : 0 < m) :
    ∃ (site : HalfSite m → Cell (2*m) (2*m)) (P Q : Equiv.Perm (HalfSite m)),
      Function.Commute (P : HalfSite m → HalfSite m) (Q : HalfSite m → HalfSite m) ∧
      (∀ r : Cell (2*m) (2*m) → ℝ,
        (∑ i, r (site i)) = total (slab (2*m) (2*m) m) r) ∧
      ∀ r, Input (unitGrid (2*m) (2*m)) r → ∃ h v z : HalfSite m → ℝ,
        (∀ i, r (site i) = h i - h (P i) + (v i - v (Q i)) + z i) ∧
        (∀ i, |h i| ≤ 1) ∧ (∀ i, |v i| ≤ 1) ∧
        ∀ s : ℕ, 0 < s → s ≤ m → (s:ℝ) * energy (box P s z) ≤ 2 * (m:ℝ) := by
  refine ⟨site,left m,up m,left_up m,site_sum,?_⟩
  rintro _ ⟨⟨f,hf,rfl⟩,_⟩
  refine ⟨cropped f,vertical f,seam f,cropped_decompose f,cropped_bound hf,
    fun _ => ver_bound hf _ _,fun s hs hw => ?_⟩
  rw [seam_box _ _ hs hw]
  exact seam_energy hm hf

end Kasumi.Grid
#print axioms Kasumi.Grid.Periodic.seam_box
#print axioms Kasumi.Grid.periodic_seam
