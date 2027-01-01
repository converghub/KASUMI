import sweep_run

/-! A posteriori transport of enclosures through a prescribed finite schedule.
The sets may include the full heat ledger, needed by the next damping law.
All interval operations and bounds supplied by an evaluator must enclose
the indicated real functions. This does not assume a reference trajectory. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable {M : Mesh ι κ} {s t : Frame ι} {b : Node ι} {w B : ℝ}

/-- Check the trial on every admissible predecessor in the input set.
Here w is the proposed midpoint velocity and B bounds the momentum residual. -/
def Trial (M : Mesh ι κ) (b : Node ι) (w B : ℝ) (s : Frame ι) : Prop :=
  ∀ h : Valid M s.q, Safe (patch h b.a) (b.dt*w) ∧
    |2*M.mass b.a*(w-s.s.velocity b.a) + b.dt*
      ((∑ i, force (patch h b.a i) (b.dt*w)) - b.area*Reaction.push (b.wind-w))| ≤ B

def window (M : Mesh ι κ) (b : Node ι) (w B : ℝ) :=
  Icc (w-B/(2*M.mass b.a)) (w+B/(2*M.mass b.a))

theorem node_window (h : Advances M s t (.node b)) (hT : Trial M b w B s) :
    ∃ u ∈ window M b w B, t = update s b (b.dt*u) := by
  obtain ⟨hv,x,hx,rfl⟩ := h
  have hw : |w-x/b.dt| ≤ B/(2*M.mass b.a) :=
    (interval_update (w := w) (B := B) hx (hT hv).1 (hT hv).2).1
  refine ⟨x/b.dt,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hw
    exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
  · rw [mul_div_cancel₀ _ b.step.ne']

/-- The updated component and all the untouched components of both fields.
The incoming values can themselves range over intervals. -/
theorem component_box (h : Advances M s t (.node b)) (hT : Trial M b w B s) :
    t.q b.a ∈ Icc (s.q b.a + b.dt*(w-B/(2*M.mass b.a)))
                    (s.q b.a + b.dt*(w+B/(2*M.mass b.a))) ∧
    t.s.velocity b.a ∈ Icc (2*w - s.s.velocity b.a - B/M.mass b.a)
                             (2*w - s.s.velocity b.a + B/M.mass b.a) ∧
    ∀ j, j ≠ b.a → t.q j = s.q j ∧ t.s.velocity j = s.s.velocity j := by
  obtain ⟨u,⟨hl,hr⟩,rfl⟩ := node_window h hT
  simp only [update,move,Function.update_self,mul_div_cancel_left₀ _ b.step.ne']
  refine ⟨⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hl b.step.le),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hr b.step.le)⟩,?_,?_⟩
  · have hd : B/M.mass b.a = 2*(B/(2*M.mass b.a)) := by
      have hm := M.hm b.a
      field_simp
      ring
    rw [hd]
    exact ⟨by linarith only [hl],by linarith only [hr]⟩
  · intro j hj
    simp only [Function.update_of_ne hj,and_self]

/-- The node image is evaluated on the entire computed midpoint interval.
The edge image uses the explicit algebraic formula for the implicit link. -/
def Covers (M : Mesh ι κ) (X Y : Set (Frame ι)) : Stage ι → Prop
  | .node b => ∃ w B, (∀ s ∈ X, Trial M b w B s) ∧
      ∀ s ∈ X, ∀ u ∈ window M b w B, update s b (b.dt*u) ∈ Y
  | .edge e => ∀ s ∈ X, Nonnegative s.s.book →
      (⟨s.q,exchange M.mass e s.s⟩ : Frame ι) ∈ Y

def Tube (M : Mesh ι κ) : List (Stage ι) → Set (Frame ι) → Set (Frame ι) → Prop
  | [],X,Y => X ⊆ Y
  | c::cs,X,Y => ∃ Z, Covers M X Z c ∧ Tube M cs Z Y

variable {X Y : Set (Frame ι)} {a : ℝ}

theorem advance_mem {c : Stage ι} (h : Advances M s t c) (hn : Nonnegative s.s.book)
    (hs : s ∈ X) (hc : Covers M X Y c) : t ∈ Y := by
  cases c with
  | node b =>
    obtain ⟨w,B,hT,hy⟩ := hc
    obtain ⟨u,hu,rfl⟩ := node_window h (hT s hs)
    exact hy s hs u hu
  | edge e =>
    obtain ⟨ht,he⟩ := h
    have he' := (link_iff _ M.hm e hn).mp he
    have ht' : t = ⟨s.q,exchange M.mass e s.s⟩ := by rw [← ht,← he']
    rw [ht']
    exact hc s hs hn

theorem run_mem {cs : List (Stage ι)} (h : Run M cs s t) (ha : Certified M a s)
    (hs : s ∈ X) (hc : Tube M cs X Y) : t ∈ Y := by
  induction cs generalizing X s with
  | nil =>
    change t = s at h
    rw [h]
    exact hc hs
  | cons c cs ih =>
    obtain ⟨u,hu,ht⟩ := h
    obtain ⟨Z,hZ,hY⟩ := hc
    exact ih ht (conserve ha hu) (advance_mem hu ha.2.1 hs hZ) hY

/-- A barycentric interpolant inherits the same componentwise radius.
Weights refer to fixed material coordinates, including boundary faces. -/
theorem interpolate_bound {α : Type*} [Fintype α] (p q weight : α → ℝ) (R : ℝ)
    (hp : ∀ i, |p i - q i| ≤ R) (hw : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1) :
    |(∑ i, weight i*p i) - (∑ i, weight i*q i)| ≤ R := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, weight i*R := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hp i) (hw i)
    _ = R := by rw [← Finset.sum_mul,hs,one_mul]

/-- Simultaneous enclosure at any material point of a reference tetrahedron.
The index picks one scalar component from each vertex. -/
theorem field_bound {cs : List (Stage ι)} (h : Run M cs s t) (ha : Certified M a s)
    (hs : s ∈ X) (hc : Tube M cs X Y) (q v : ι → ℝ) (R S : ℝ)
    (hy : ∀ y ∈ Y, ∀ i, |y.q i - q i| ≤ R ∧ |y.s.velocity i - v i| ≤ S)
    (index : Fin 4 → ι) (weight : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1) :
    |(∑ i, weight i*t.q (index i)) - (∑ i, weight i*q (index i))| ≤ R ∧
    |(∑ i, weight i*t.s.velocity (index i)) - (∑ i, weight i*v (index i))| ≤ S := by
  have ht := hy t (run_mem h ha hs hc)
  exact ⟨interpolate_bound (t.q ∘ index) (q ∘ index) weight R
      (fun i => (ht (index i)).1) hw hsum,
    interpolate_bound (t.s.velocity ∘ index) (v ∘ index) weight S
      (fun i => (ht (index i)).2) hw hsum⟩

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.node_window
#print axioms Kasumi.FreeBoundary.Material.Sweep.component_box
#print axioms Kasumi.FreeBoundary.Material.Sweep.advance_mem
#print axioms Kasumi.FreeBoundary.Material.Sweep.run_mem
#print axioms Kasumi.FreeBoundary.Material.Sweep.interpolate_bound
#print axioms Kasumi.FreeBoundary.Material.Sweep.field_bound
