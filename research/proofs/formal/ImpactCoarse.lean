import ImpactCoarseGasGrid

/-! One and the same finite-thickness solution realizes the prescribed
Mach data and incoming curl, five strictly positive heating processes,
and both signs of the projection error. Spatial projections alone
converge to the exact integrated heating. There is no time integration
or iterative solve in the projected reading. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter
open scoped Topology

variable (d : Setup) {S : Stack} (w : Window S)

def totalHeating := ∑ j, Solution.heating d w ones j

def reading {C : Type*} [Fintype C] (N : Mesh C) :=
  let m := Solution.ledger d w
  let cells := pieces N (domain w)
  coarseStorage d w cells w.finish - coarseStorage d w cells w.start + m.exterior - m.work

theorem reading_error (h : S.Oriented) {C : Type*} [Fintype C] (N : Mesh C) :
    reading d w N - totalHeating d w = shift d w (pieces N (domain w)) := by
  rw [reading,totalHeating,heat_reading d w _ h (partition N (domain w)),add_sub_cancel_left]

theorem bracket (h : S.Oriented) (hs : separated w) :
    (∃ n : ℕ, ∃ N : Mesh (Option (Fin n)), reading d w N < totalHeating d w) ∧
    (∃ n : ℕ, ∃ N : Mesh (Option (Fin n)), totalHeating d w < reading d w N) := by
  obtain ⟨⟨_,⟨n,N,rfl⟩,hn⟩,⟨_,⟨m,M,rfl⟩,hm⟩⟩ := two_signs d w h hs
  rw [←reading_error d w h] at hn hm
  exact ⟨⟨n,N,sub_neg.mp hn⟩,⟨m,M,sub_pos.mp hm⟩⟩

theorem recover_reading (h : S.Oriented) :
    ∃ n : ℕ → ℕ, ∃ G : ∀ m, Mesh (Fin (n m)),
      Shrinks G (domain w) ∧ Tendsto (fun j => reading d w (G j)) atTop (𝓝 (totalHeating d w)) := by
  obtain ⟨n,G,ht,hg⟩ := fine_meshes w
  exact ⟨n,G,hg,heating_limit d w G h ht hg⟩

/-- Heat and resolution conclusions for a single selected field.
The two sign witnesses each use a fixed spatial partition at both
ends of the experiment. The small cells are sampled at time t. -/
structure ProjectionResult (t Ω : ℝ) : Prop where
  closed : Balance.Closed (Solution.ledger d w)
  positive : ∀ j, 0 < Solution.heating d w ones j
  probe_positive : ∀ j, 0 < Solution.heating d w (probe w) j
  production : ∀ j, 0 < Solution.production d w (probe w) j
  entropy : (∫ p in w.box, Solution.entropy d w (probe w) p) < 0
  below : ∃ n : ℕ, ∃ N : Mesh (Option (Fin n)), reading d w N < totalHeating d w
  above : ∃ n : ℕ, ∃ N : Mesh (Option (Fin n)), totalHeating d w < reading d w N
  recover : ∃ n : ℕ → ℕ, ∃ G : ∀ m, Mesh (Fin (n m)),
    Shrinks G (domain w) ∧ Tendsto (fun j => reading d w (G j)) atTop (𝓝 (totalHeating d w))
  leading : ∀ b i : Bool, ∀ Y : ℝ → ℝ, (∀ H, 0 < H → 0 < Y H) →
    Tendsto (fun H => worst (stateAt d w b i t) w.left 0 H (Y H) / H) (𝓝[>] (0:ℝ))
      (𝓝 (pressurePeak S.gas.a S.gas.d))
  vorticity : ∀ b i : Bool, ∀ B : Base, ∀ L R : ℝ, 0 ≤ L → 0 ≤ R →
    Tendsto (fun H => residual (stateAt d w b i t) S.gas B t L R H / H^3)
      (𝓝[>] (0:ℝ)) (𝓝 (cubic S.gas B L R Ω))
  gain : ∀ b i : Bool, ∀ B : Base, 0 < area B → Ω ≠ 0 →
    let F := stateAt d w b i t
    Tendsto (fun H => cellExcess F S.gas B t 1 0 H / cellExcess F S.gas B t 0 1 H)
      (𝓝[>] (0:ℝ)) (𝓝 ((S.gas.a.r S.gas.d)^3))

theorem projected_solution (h : S.Oriented) (hs : separated w) (hd : d.start ≤ w.start)
    {t : ℝ} (ht : w.start < t) (he : t < 0) :
    ProjectionResult d w t (incomingCurl S t) := by
  obtain ⟨hp,hq,hu⟩ := Solution.strict d w h hd
  obtain ⟨hn,hm⟩ := bracket d w h hs
  refine ⟨Solution.five d w h,?_,hp,hq,hu,hn,hm,recover_reading d w h,
    fun b i _ hy => incident_worst d w b i h ht he hy,
    fun b i B _ _ hl hr => vortex_limit d w b i h ht he B hl hr,
    fun b i _ ha hc => amplification d w b i h ht he ha hc⟩
  rw [Solution.totals d w h]
  exact Solution.strictly_positive d w h

/-- The observation window starts sufficiently early for the
incident wave and the reflected gas branch to be separated at the
two readings. The film may be initialized anywhere up to that start.
M is laboratory Mach at the prescribed crossing, N is the incoming
normal shock Mach, and Ω may have either sign or be zero. -/
theorem arbitrary_mach (a : Fluid) (hp : 0 ≤ a.p)
    (A : StiffPhase.EOS) (ha : 0 < a.p + A.pInf)
    {M N ε k m depth gap e : ℝ} (hM : 0 ≤ M) (hN : 1 < N) (hε : 0 < ε)
    (hk : 0 < k) (hm : 0 < m) (hd : 0 < depth) (hc : 0 < gap) (he : 0 < e)
    (Ω : ℝ) {t : ℝ} (ht : t < 0) :
    ∃ S : Stack, ∃ w : Window S,
      S.gas.a = a ∧ S.liquid.g = A ∧ S.depth = depth ∧
      S.liquid.Z S.gas.d = k*S.gas.Z ∧ Solid.impedance S.solid = m*S.water.Z ∧
      S.solid.c = S.speed + gap ∧ S.solid.e = e ∧ S.Oriented ∧
      target S M N Ω ε t ∧ w.start < t ∧ w.finish = S.back ∧ separated w ∧
      (∀ z : X, z 1 = S.gas.s*t → z 0 = t → 0 < z 2 → z 2 < 1 → 0 < z 3 → z 3 < 1 →
        w.inside z) ∧
      ∀ d : Setup, d.start ≤ w.start → ProjectionResult d w t Ω := by
  obtain ⟨g,f,hg,hf,p⟩ := incoming_target a hM hN hε Ω t
  obtain ⟨S,h₁,h₂,ds,ga,kl,ms,vc,ve,ho⟩ :=
    select g (by rw [hg]; exact hp) A (by rw [hg]; exact ha) f hf hk hm hd hc he
  obtain ⟨w,hs,hb,hw⟩ := separate_window S t
  have hz := p S h₁ h₂
  refine ⟨S,w,by rw [h₁,hg],ga,ds,by rw [h₁]; exact kl,ms,vc,ve,ho,hz,hs,hb,hw,?_,?_⟩
  · intro z hx h₀ hy hy' hz hz'
    rw [Window.inside,h₀,hx]
    refine ⟨hs,ht.trans (S.time_pos.trans w.late),w.initial.trans_lt
      (mul_lt_mul_of_pos_left hs S.gas.speed_pos),?_,hy,hy',hz,hz'⟩
    exact (mul_neg_of_pos_of_neg S.gas.speed_pos ht).trans (S.deep.trans w.right_gt)
  intro d hstart
  have hΩ : incomingCurl S t = Ω :=
    (hz.2.2.2 ![t,S.gas.s*t,0,0] rfl rfl).2.1
  rw [←hΩ]
  exact projected_solution d w ho hw hstart hs ht

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.reading_error
#print axioms Kasumi.Impact.Coarse.bracket
#print axioms Kasumi.Impact.Coarse.recover_reading
#print axioms Kasumi.Impact.Coarse.projected_solution
#print axioms Kasumi.Impact.Coarse.arbitrary_mach
