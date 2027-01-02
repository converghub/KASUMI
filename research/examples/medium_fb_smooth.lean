import medium_fb_model

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) {z : Phase n}

theorem smooth_jump {f : Phase n → Row n}
    (hf : ∀ i, ContDiff ℝ 1 (fun y => f y i)) (i : Fin (n+1)) :
    ContDiff ℝ 1 (fun y => jump (f y) i) := by
  unfold jump
  split_ifs
  · exact (hf i).sub (hf _)
  · exact (hf i).sub contDiff_const

theorem smooth_v (i : Fin (n+1)) : ContDiff ℝ 1 (fun y : Phase n => V y i) :=
  (smooth_jump (f := Q) (fun j =>
    (contDiff_apply ℝ ℝ j).comp contDiff_snd.fst) i).div_const 2

theorem smooth_k (i : Fin (n+1)) : ContDiff ℝ 1 (fun y : Phase n => K y i) :=
  (contDiff_apply ℝ ℝ i).comp contDiff_snd.snd.snd

theorem open_domain : IsOpen (admissible n) := by
  simp only [admissible,setOf_forall]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt continuous_const (smooth_v i).continuous).inter
      (isOpen_lt continuous_const (smooth_k i).continuous))

theorem smooth (hz : z ∈ admissible n) : ContDiffAt ℝ 1 (flow S) z := by
  have c (a : ℝ) : ContDiffAt ℝ 1 (fun _ : Phase n => a) z := contDiffAt_const
  have g (i : Fin (n+1)) : ContDiff ℝ 1 (fun y : Phase n => H y i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd.snd.fst
  have a (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun y : Phase n => Q y i) z :=
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd.fst).contDiffAt
  have b (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun y : Phase n => D y i) z :=
    (smooth_jump (f := H) g i).contDiffAt
  have pr (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun y => pressure S y i) z := by
    have v := (smooth_v i).contDiffAt (x := z)
    have v0 := (hz i).1.ne'
    exact ((smooth_k i).contDiffAt.div (v.pow 2) (pow_ne_zero 2 v0)).sub
      (((c _).mul (b i)).div v v0)
  have j : ContDiffAt ℝ 1 (fun y : Phase n => (y.1,q y,h y)) z :=
    contDiffAt_fst.prodMk ((a _).prodMk (g _).contDiffAt)
  have hq : 0 < q z := q_pos hz _
  obtain ⟨mi,re⟩ := load_smooth S.good.hL S.good.hA
    (show (z.1,q z,h z) ∈ loadDomain from hq)
  let J : Phase n → Jet := fun y => (y.1,q y,h y)
  have cr : ContDiffAt ℝ 1 (fun y : Phase n => resistance S.d (q y) (h y)) z :=
    re.comp (f := J) z j
  have cm : ContDiffAt ℝ 1 (fun y : Phase n => loadMass S.d (q y)) z :=
    mi.comp (f := J) z j
  have ac (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun y => accel S y i) z := by
    unfold accel
    split_ifs with e
    · exact (((pr _).sub (S.regular.comp contDiff_fst).contDiffAt).sub
        cr).div cm (S.good.mass hq).ne'
    have hf : ContDiffAt ℝ 1 (fun y => force (pressure S y) i) z := by
      unfold force
      split_ifs
      · exact (pr i).sub (pr _)
      · exact (pr i).sub (c _)
    exact (((g i).contDiffAt.pow 2).div (a i) (q_pos hz i).ne').add
      (((a i).div_const _).mul hf)
  exact (c 1).prodMk ((contDiffAt_pi.mpr (fun i => (c 2).mul (g i).contDiffAt)).prodMk
    ((contDiffAt_pi.mpr ac).prodMk (contDiffAt_pi.mpr (fun i => (c _).mul ((b i).pow 2)))))

theorem unique {u : Phase n} {T : ℝ} {x y : ℝ → Phase n}
    (hx : Path (flow S) (admissible n) u T x) (hy : Path (flow S) (admissible n) u T y) :
    EqOn x y (Icc 0 T) := path_unique (fun _ hz => smooth_lip (smooth S hz)) hx hy

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.smooth_jump
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.smooth_v
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.smooth_k
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.open_domain
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.smooth
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.unique
