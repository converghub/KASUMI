import orbit_path

/-! Receiver diagnostics at the exact discrete orbit. A missing face
has zero normal velocity. A missing neighbour is excluded, producing a
one-sided derivative, or zero when neither neighbour is available. -/
noncomputable section
namespace Kasumi.Reaction.Orbit
open Finset

variable {I R C : Type} {u v : I → ℝ} {e n : ℝ}

theorem difference_bound {x y a b d : ℝ} (hx : |x-a| ≤ e) (hy : |y-b| ≤ d) :
    |(x-y)-(a-b)| ≤ e+d := by
  rw [show (x-y)-(a-b) = (x-a)+(b-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx ((abs_sub_comm _ _).le.trans hy))

def face (v : I → ℝ) (i : Option I) := (i.map v).getD 0

def center (v : I → ℝ) (p : Option I × Option I) := (face v p.1 + face v p.2)/2

theorem center_error (he : 0 ≤ e) (hv : ∀ i, |u i-v i| ≤ e) (p : Option I × Option I) :
    |center u p - center v p| ≤ e := by
  have hf (i : Option I) : |face u i - face v i| ≤ e := by
    cases i with
    | none => simpa [face] using he
    | some j => exact hv j
  unfold center
  rw [show (face u p.1 + face u p.2)/2 - (face v p.1 + face v p.2)/2 =
    ((face u p.1 - face v p.1) + (face u p.2 - face v p.2))/2 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hf p.1) (hf p.2)))
    (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith)

structure Stencil (I : Type) where
  here : Option I × Option I
  left : Option (Option I × Option I)
  right : Option (Option I × Option I)

def gradient (n : ℝ) (v : I → ℝ) (p : Stencil I) :=
  n * (center v (p.right.getD p.here) - center v (p.left.getD p.here)) *
    (if p.right.isSome && p.left.isSome then 1/2 else 1)

theorem gradient_error (hn : 0 ≤ n) (he : 0 ≤ e) (hv : ∀ i, |u i-v i| ≤ e) (p : Stencil I) :
    |gradient n u p - gradient n v p| ≤ 2*n*e := by
  rw [gradient,gradient,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hn]
  have hd := difference_bound (center_error he hv (p.right.getD p.here))
    (center_error he hv (p.left.getD p.here))
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    ((mul_le_mul_of_nonneg_left hd hn).trans (by linarith))
  split <;> norm_num [abs_le]

def curl (n : ℝ) (v : I → ℝ) (d : Fin 3 → Stencil I × Stencil I) (j : Fin 3) :=
  gradient n v (d j).1 - gradient n v (d j).2

theorem component_error (hn : 0 ≤ n) (he : 0 ≤ e) (hv : ∀ i, |u i-v i| ≤ e)
    (d : Fin 3 → Stencil I × Stencil I) (j : Fin 3) :
    |curl n u d j - curl n v d j| ≤ 4*n*e :=
  (difference_bound (gradient_error hn he hv (d j).1)
    (gradient_error hn he hv (d j).2)).trans (by linarith)

theorem size_triangle {J : Type} [Fintype J] (f g : J → ℝ) :
    size f ≤ size (f-g) + size g := by
  apply (sq_le_sq₀ (size_nonneg _) (add_nonneg (size_nonneg _) (size_nonneg _))).mp
  rw [add_sq,size_sq,size_sq,size_sq]
  have hb : (∑ j, f j ^ 2) ≤ (∑ j, ((f-g) j)^2) +
      2*(∑ j, |(f-g) j| * |g j|) + (∑ j, g j^2) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← abs_mul,Pi.sub_apply]
    linarith only [le_abs_self ((f j-g j)*g j)]
  linarith only [hb,size_pair (f-g) g]

theorem curl_error (hn : 0 ≤ n) (he : 0 ≤ e) (hv : ∀ i, |u i-v i| ≤ e)
    (d : Fin 3 → Stencil I × Stencil I) :
    |size (curl n u d) - size (curl n v d)| ≤ Real.sqrt (3*(4*n*e)^2) := by
  have aux (f g : Fin 3 → ℝ) (hf : ∀ i, |f i - g i| ≤ 4*n*e) :
      size f - size g ≤ Real.sqrt (3*(4*n*e)^2) := by
    refine (sub_le_iff_le_add.mpr (size_triangle f g)).trans ?_
    apply Real.sqrt_le_sqrt
    have hu (i : Fin 3) : ((f-g) i)^2 ≤ (4*n*e)^2 := by
      rw [Pi.sub_apply,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    rw [Fin.sum_univ_three]
    linarith only [hu 0,hu 1,hu 2]
  exact abs_sub_le_iff.mpr ⟨aux _ _ (component_error hn he hv d),
    aux _ _ fun i => (abs_sub_comm _ _).le.trans (component_error hn he hv d i)⟩

/-- Extrema over any nonempty selection, e.g. gas cells or surface faces. -/
theorem extrema {J : Type} {f g : J → ℝ} {S : Finset J} (hs : S.Nonempty)
    (hf : ∀ j ∈ S, |f j - g j| ≤ e) :
    |S.sup' hs f - S.sup' hs g| ≤ e ∧ |S.inf' hs f - S.inf' hs g| ≤ e ∧
    |S.sup' hs (fun j => |f j|) - S.sup' hs (fun j => |g j|)| ≤ e := by
  have high (a b : J → ℝ) (hab : ∀ j ∈ S, a j-b j ≤ e) :
      S.sup' hs a - S.sup' hs b ≤ e := by
    apply sub_le_iff_le_add.mpr
    exact (Finset.sup'_le_iff hs _).mpr fun j hj => (sub_le_iff_le_add.mp (hab j hj)).trans
      (add_le_add_left (Finset.le_sup' b hj) e)
  have low (a b : J → ℝ) (hab : ∀ j ∈ S, a j-b j ≤ e) :
      S.inf' hs a - S.inf' hs b ≤ e := by
    apply sub_le_comm.mpr
    exact (Finset.le_inf'_iff hs _).mpr fun j hj => sub_le_comm.mp
      ((sub_le_sub_right (Finset.inf'_le a hj) _).trans (hab j hj))
  have left := fun j hj => (abs_sub_le_iff.mp (hf j hj)).1
  have right := fun j hj => (abs_sub_le_iff.mp (hf j hj)).2
  exact ⟨abs_sub_le_iff.mpr ⟨high _ _ left,high _ _ right⟩,
    abs_sub_le_iff.mpr ⟨low _ _ left,low _ _ right⟩,
    abs_sub_le_iff.mpr ⟨high _ _ fun j hj => (abs_sub_abs_le_abs_sub _ _).trans (hf j hj),
      high _ _ fun j hj => (abs_sub_abs_le_abs_sub _ _).trans
        ((abs_sub_comm _ _).le.trans (hf j hj))⟩⟩

/-- Apply twice for extrema over sites within a step and then over steps.
There is no requirement that extremizers agree across the enclosure. -/
theorem extrema_interval {J : Type} {lo f hi : J → ℝ} {S : Finset J}
    (hs : S.Nonempty) (hf : ∀ j ∈ S, f j ∈ Set.Icc (lo j) (hi j)) :
    S.sup' hs f ∈ Set.Icc (S.sup' hs lo) (S.sup' hs hi) ∧
    S.inf' hs f ∈ Set.Icc (S.inf' hs lo) (S.inf' hs hi) :=
  ⟨⟨(Finset.sup'_le_iff hs _).mpr fun j hj => (hf j hj).1.trans (Finset.le_sup' f hj),
     (Finset.sup'_le_iff hs _).mpr fun j hj => (hf j hj).2.trans (Finset.le_sup' hi hj)⟩,
   ⟨(Finset.le_inf'_iff hs _).mpr fun j hj => (Finset.inf'_le lo hj).trans (hf j hj).1,
     (Finset.le_inf'_iff hs _).mpr fun j hj => (Finset.inf'_le f hj).trans (hf j hj).2⟩⟩

variable [Fintype I] [Fintype R] [Fintype C] {a : Coupling I R C} {h : ℝ}
  {hh : 0 < h} {b : ℕ → Record I C} {p : ℕ → State I C} {N m : ℕ}

def ratio (g : Grid I R) (n : ℝ) (x : I → ℝ) (j : R) := 1+n*g.applyB x j

def pressure (g : Grid I R) (n κ : ℝ) (x : I → ℝ) (j : R) :=
  -κ * (ratio g n x j - 1)

theorem row_strain (hc : Certified a hh b p N) (hm : m ≤ N)
    {j : R} (hk : 0 < (a.g.law j).k) :
    |a.g.applyB (p m).x j - a.g.applyB (b m).trial.x j| ≤
      (b m).error / Real.sqrt (a.g.law j).k :=
  (strain a.g (p m) (b m).trial j hk).trans
    (div_le_div_of_nonneg_right (hc.state m hm).mechanical (Real.sqrt_nonneg _))

theorem surface (hc : Certified a hh b p N) (hm : m ≤ N)
    {j : R} (hk : 0 < (a.g.law j).k) (i : I) (hr : ∀ x, a.g.applyB x j = x i) :
    |(p m).x i - (b m).trial.x i| ≤
      min (b m).position ((b m).error / Real.sqrt (a.g.law j).k) := by
  have he := row_strain hc hm hk
  rw [hr,hr] at he
  exact le_min ((hc.state m hm).displacement i) he

def volumeError (g : Grid I R) (n : ℝ) (r : Record I C) (j : R) :=
  min (6*n*r.position) (n*r.error / Real.sqrt (g.law j).k)

/-- The volume ratio is linearized. The constitutive pressure excludes
the inlet jump. Only the divergence rows need the six-face bound. -/
theorem volume_pressure [Nonempty I] (hc : Certified a hh b p N) (hm : m ≤ N)
    (hn : 0 ≤ n) {j : R} (hrow : (∑ i, |a.g.B j i|) ≤ 6)
    (hk : 0 < (a.g.law j).k) (κ : ℝ) :
    |ratio a.g n (p m).x j - ratio a.g n (b m).trial.x j| ≤ volumeError a.g n (b m) j ∧
    |pressure a.g n κ (p m).x j - pressure a.g n κ (b m).trial.x j| ≤
      |κ| * volumeError a.g n (b m) j := by
  have hx := a.g.row_error (hc.state m hm).displacement j
  have hd : 0 ≤ (b m).position :=
    (abs_nonneg _).trans ((hc.state m hm).displacement (Classical.arbitrary I))
  have he : |ratio a.g n (p m).x j - ratio a.g n (b m).trial.x j| ≤
      volumeError a.g n (b m) j := by
    rw [ratio,ratio,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hn]
    refine le_min ((mul_le_mul_of_nonneg_left
      (hx.trans (mul_le_mul_of_nonneg_right hrow hd)) hn).trans (by linarith)) ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (row_strain hc hm hk) hn
  refine ⟨he,?_⟩
  rw [pressure,pressure,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

/-- Per-cell curl magnitude at a certified endpoint, including centres
touching a physical wall or a material boundary. -/
theorem gas_curl (hc : Certified a hh b p N) (hm : m ≤ N) (hn : 0 ≤ n)
    (d : Fin 3 → Stencil I × Stencil I) :
    |size (curl n (p m).v d) - size (curl n (b m).trial.v d)| ≤
      Real.sqrt (3*(4*n*((b m).error / Real.sqrt a.g.lower))^2) :=
  curl_error hn (div_nonneg ((nonneg _ _ _).trans (hc.state m hm).mechanical)
    (Real.sqrt_nonneg _)) (hc.endpoint m hm) d

/-- Inlet rows have orientation minus the corresponding face velocity.
Here U is the prescribed incoming speed. The interval may straddle zero. -/
theorem inlet_jump (hc : Certified a hh b p N) (hm : m < N) (U : ℝ) (i : I) :
    push (U + trueMid a hh (p m) i) ∈ Set.Icc
      (push (U + (b m).mid i - (b m).speed)) (push (U + (b m).mid i + (b m).speed)) := by
  obtain ⟨hl,hu⟩ := abs_sub_le_iff.mp (hc.midpoint m hm i)
  exact ⟨push_mono (by linarith),push_mono (by linarith)⟩

theorem jump_error (hc : Certified a hh b p N) (hm : m < N) (U : ℝ) (i : I) :
    let r := U + (b m).mid i
    |push (U + trueMid a hh (p m) i) - push r| ≤
      max (push r - push (r-(b m).speed)) (push (r+(b m).speed) - push r) := by
  obtain ⟨hl,hu⟩ := inlet_jump hc hm U i
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_sub_right hu _).trans (le_max_right _ _),
     (sub_le_sub_left hl _).trans (le_max_left _ _)⟩

end Kasumi.Reaction.Orbit
end
#print axioms Kasumi.Reaction.Orbit.difference_bound
#print axioms Kasumi.Reaction.Orbit.center_error
#print axioms Kasumi.Reaction.Orbit.gradient_error
#print axioms Kasumi.Reaction.Orbit.component_error
#print axioms Kasumi.Reaction.Orbit.size_triangle
#print axioms Kasumi.Reaction.Orbit.curl_error
#print axioms Kasumi.Reaction.Orbit.extrema
#print axioms Kasumi.Reaction.Orbit.extrema_interval
#print axioms Kasumi.Reaction.Orbit.row_strain
#print axioms Kasumi.Reaction.Orbit.surface
#print axioms Kasumi.Reaction.Orbit.volume_pressure
#print axioms Kasumi.Reaction.Orbit.gas_curl
#print axioms Kasumi.Reaction.Orbit.inlet_jump
#print axioms Kasumi.Reaction.Orbit.jump_error
