import medium_vf_grid_base

/-! A uniform partition of the reference volume. The wall carries the
annular load alone. Interior nodal masses equal the mesh width. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
open Driven

theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step
  positivity

theorem node_pos {n : ℕ} (i : Fin (n+1)) : 0 < node i :=
  mul_pos (by positivity) (step_pos n)

theorem node_last (n : ℕ) : node (Fin.last n) = 1/2 := by
  simp only [node, Fin.val_last, step]
  field_simp
  ring

theorem node_le {n : ℕ} (i : Fin (n+1)) : node i ≤ 1/2 := by
  rw [← node_last n]
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact mul_le_mul_of_nonneg_right (add_le_add_right hi 1) (step_pos n).le

theorem exterior_smooth {d : LoadModel} {c : ℝ} (hd : ShellPositive d) (hc : 0 < c)
    (a κ : ℝ) : ContDiff ℝ 1 (exterior d c a κ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have k (v : ℝ) : ContDiffAt ℝ 1 (fun _ : ℝ => v) t := contDiffAt_const
  have u : ContDiffAt ℝ 1 (fun r : ℝ => r) t := contDiffAt_id
  have v : ContDiffAt ℝ 1 (scale c) t := (k 1).add ((k c).mul (u.pow 2))
  have w : ContDiffAt ℝ 1 (fun r => invariant c a κ r (1/2)) t :=
    (k _).add (((k _).mul (u.pow 3)).div_const 3)
  have hv := (scale_pos hc t).ne'
  have e : ContDiffAt ℝ 1 (fun r => effective c a κ r (1/2)) t :=
    (w.div (v.pow 2) (pow_ne_zero 2 hv)).sub
      (((k κ).mul ((k (2*c)).mul u)).div v hv)
  let J : ℝ → Jet := fun r => (r,scale c r,c*r)
  have j : ContDiffAt ℝ 1 J t := u.prodMk (v.prodMk ((k c).mul u))
  obtain ⟨m,f⟩ := load_smooth hd.hL hd.hA (show J t ∈ loadDomain from scale_pos hc t)
  exact e.sub (((m.comp t j).mul (k c)).add (f.comp t j))

def model (n : ℕ) {d : LoadModel} {c κ : ℝ} (hd : ShellPositive d) (hb : 0 < d.b)
    (hc : 0 < c) (hk : 0 ≤ κ) (a : ℝ) : Model n where
  d := d
  good := hd
  ref := hb
  m i := if i = Fin.last n then 0 else step n
  interior i hi := by rw [if_neg hi]; exact step_pos n
  wall := if_pos rfl
  κ _ := κ
  bulk _ := hk
  p := exterior d c a κ
  regular := exterior_smooth hd hc a κ

variable (n : ℕ)

theorem sample_q (c a κ t : ℝ) : q (sample n c a κ t) = scale c t := by
  simp only [q, Q, sample, node_last]
  ring

theorem sample_h (c a κ t : ℝ) : h (sample n c a κ t) = c*t := by
  simp only [h, H, sample, node_last]
  ring

theorem sample_v (c a κ t : ℝ) (i : Fin (n+1)) :
    V (sample n c a κ t) i = step n * scale c t := by
  cases i using Fin.cases <;> simp [V, Q, sample, jump, node] <;> ring

theorem sample_d (c a κ t : ℝ) (i : Fin (n+1)) :
    D (sample n c a κ t) i = step n * (2*c*t) := by
  cases i using Fin.cases <;> simp [D, H, sample, jump, node] <;> ring

theorem sample_good {c a κ t : ℝ} (hc : 0 < c) (ha : c/2 < a) (hk : 0 ≤ κ)
    (ht : 0 ≤ t) : sample n c a κ t ∈ admissible n := by
  intro i
  have h₀ : 0 < a - c*node i := sub_pos.mpr
    ((mul_le_mul_of_nonneg_left (node_le i) hc.le).trans_lt (by linarith))
  have h₁ : 0 < invariant c a κ t (node i) := add_pos_of_pos_of_nonneg h₀ (by positivity)
  rw [sample_v]
  exact ⟨mul_pos (step_pos n) (scale_pos hc t), mul_pos h₁ (pow_pos (step_pos n) 2)⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.step_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.node_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.node_last
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.node_le
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.exterior_smooth
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_q
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_h
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_v
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_d
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_good
