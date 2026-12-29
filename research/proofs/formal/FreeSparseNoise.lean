import FreeSparseFlow

/-! An infinite set of allowed rates contains an infinite subfamily
indistinguishable to finitely many bounded, positive-error sensors.
Consequently these sensors cannot lower the number of exact readings
needed for *zero* worst-case error. No density or spacing of the allowed
set and no smoothness of the additional linear sensors is needed. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine
open StiffPhase (EOS)

variable {B J : Type*} {D : Set ℝ} {s : ℕ} {T : ℝ}
  {A : B → ℝ → ℝ} {δ : B → ℝ} {t ε : J → ℝ}

/-- One record of bounded-error readings is possible for every point in
an infinite subset. Each sensor may have its own tolerance. -/
theorem sensor_cluster [Fintype B] (hD : D.Infinite)
    (hA : ∀ j, ∃ c, ∀ l ∈ D, |A j l| ≤ c) (hδ : ∀ j, 0 < δ j) :
    ∃ E : Set ℝ, E ⊆ D ∧ E.Infinite ∧ ∃ y : B → ℝ,
      ∀ l ∈ E, ∀ j, |y j - A j l| ≤ δ j := by
  classical
  choose c hc using hA
  let U := Set.Icc (-c) c
  let F := fun l j => A j l
  have hF (l) (hl : l ∈ D) : F l ∈ U :=
    ⟨fun j => (abs_le.mp (hc _ _ hl)).1, fun j => (abs_le.mp (hc _ _ hl)).2⟩
  let tol := fun i : Option B => i.elim 1 δ
  obtain ⟨i,_,hi⟩ := exists_min_image univ tol univ_nonempty
  have ht : 0 < tol i := by cases i with
    | none => exact one_pos
    | some j => exact hδ j
  obtain ⟨V,hV,hU⟩ := Metric.totallyBounded_iff.mp
    (show IsCompact U from isCompact_Icc).totallyBounded _ ht
  let E := fun y => D ∩ F ⁻¹' Metric.ball y (tol i)
  have hex : ∃ y ∈ V, (E y).Infinite := by
    by_contra! h
    apply hD
    refine (hV.biUnion (t:=E) (fun i hi => not_not.mp (h i hi))).subset (fun l hl => ?_)
    obtain ⟨y,hy,hly⟩ := Set.mem_iUnion₂.mp (hU (hF l hl))
    exact Set.mem_iUnion₂.mpr ⟨y,hy,hl,hly⟩
  obtain ⟨y,_,hy⟩ := hex
  refine ⟨E y,Set.inter_subset_left,hy,y,fun l hl j => ?_⟩
  have hd := (dist_pi_lt_iff ht).mp (Metric.mem_ball.mp hl.2) j
  rw [Real.dist_eq,abs_sub_comm] at hd
  exact hd.le.trans (hi (some j) (mem_univ _))

/-- The same record works for all mixtures over the selected subset. -/
theorem cluster_mixture {I : Type*} [Fintype I] {p v : I → ℝ} {y r : ℝ}
    (hp : Prob p) (hv : ∀ i, |y - v i| ≤ r) : |y - dot p v| ≤ r := by
  calc
    _ = |∑ i, p i * (y - v i)| := by rw [dot]; simp [mul_sub,sum_sub_distrib,←sum_mul,hp.2]
    _ ≤ ∑ i, |p i * (y - v i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i * r := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hp.1 i)]
      exact mul_le_mul_of_nonneg_left (hv i) (hp.1 i)
    _ = _ := by rw [←sum_mul,hp.2,one_mul]

/-- Exact heat readings plus auxiliary observations linear in the
unknown distribution. The rule can be completely nonlinear. -/
def WithAux (s : ℕ) (D : Set ℝ) (t : J → ℝ) (A : B → ℝ → ℝ) (δ : B → ℝ) (T : ℝ) :=
  ∃ R : (J → ℝ) → (B → ℝ) → ℝ, ∀ L p : Fin s → ℝ, (∀ i, L i ∈ D) → Prob p →
    ∀ y, (∀ j, |y j - dot p (A j ∘ L)| ≤ δ j) → R (signal L p ∘ t) y = signal L p T

theorem auxiliary_threshold [Fintype B] [Fintype J] (hD : D.Infinite)
    (hA : ∀ j, ∃ c, ∀ l ∈ D, |A j l| ≤ c) (hδ : ∀ j, 0 < δ j)
    (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T) :
    WithAux s D t A δ T ↔ T = 0 ∨ T ∈ Set.range t ∨ 2*s ≤ (times t).card + 1 := by
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨E,hED,hE,y,hy⟩ := sensor_cluster hD hA hδ
    have hread : CanRead s E t T := by
      refine ⟨fun w => R w y,?_⟩
      rintro H ⟨L,p,hL,hp,he⟩
      have hobs : H ∘ t = signal L p ∘ t := funext fun j => he _ (ht j)
      rw [hobs,he T hT]
      exact hR L p (fun i => hED (hL i)) hp y
        (fun j => cluster_mixture hp (fun i => hy _ (hL i) j))
    have hc := (sparse_schedule ht hT).mp hread
    simpa only [hE.encard_eq,top_le_iff,ENat.coe_ne_top,or_false] using hc
  · intro h
    obtain ⟨R,hR⟩ := (sparse_schedule (D:=D) (s:=s) ht hT).mpr (by tauto)
    exact ⟨fun z _ => R z,fun L p hL hp _ _ => hR _ ⟨L,p,hL,hp,fun _ _ => rfl⟩⟩

/-- Retain only exact observations. Zero-time placeholders add no rank. -/
def exactTimes (t ε : J → ℝ) (j : J) := if ε j = 0 then t j else 0

def CanReadBox (s : ℕ) (D : Set ℝ) (t ε : J → ℝ) (T : ℝ) :=
  ∃ R : (J → ℝ) → ℝ, ∀ H, Sparse s D H → ∀ y : J → ℝ,
    (∀ j, |y j - H (t j)| ≤ ε j) → R y = H T

theorem sensor_bound (hD : ∀ l ∈ D, 0 ≤ l) (ht : ∀ j, 0 ≤ t j) (j : J) :
    ∃ c, ∀ l ∈ D, |response l (t j)| ≤ c := by
  refine ⟨1,fun l hl => ?_⟩
  have he : Real.exp (-2*l*t j) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (hD l hl)) (ht j))
  rw [response,abs_of_nonneg (sub_nonneg.mpr he)]
  exact sub_le_self _ (Real.exp_pos _).le

/-- For an infinite allowed set, arbitrarily small positive tolerances
still cannot replace any of the exact readings in the zero-error test. -/
theorem noisy_threshold [Fintype J] (hD : D.Infinite) (hL : ∀ l ∈ D, 0 ≤ l)
    (ht : ∀ j, 0 ≤ t j) (hε : ∀ j, 0 ≤ ε j) (hT : 0 ≤ T) :
    CanReadBox s D t ε T ↔ T = 0 ∨ T ∈ Set.range (exactTimes t ε) ∨
      2*s ≤ (times (exactTimes t ε)).card + 1 := by
  have hu (j) : 0 ≤ exactTimes t ε j := by unfold exactTimes; split <;> simp [ht]
  constructor
  · rintro ⟨R,hR⟩
    let δ := fun j => if ε j = 0 then 1 else ε j
    have hδ (j) : 0 < δ j := by
      unfold δ
      split
      · exact one_pos
      · rename_i h
        exact (hε j).lt_of_ne (Ne.symm h)
    apply (auxiliary_threshold hD (sensor_bound hL ht) hδ hu hT).mp
    refine ⟨fun z y => R (fun j => if ε j = 0 then z j else y j),fun L p h h' y hy =>
      hR _ ⟨L,p,h,h',fun _ _ => rfl⟩ _ (fun j => ?_)⟩
    by_cases hj : ε j = 0
    · simp [hj,exactTimes]
    · simpa [δ,hj,signal,Function.comp_def] using hy j
  · intro h
    obtain ⟨R,hR⟩ := (sparse_schedule (D:=D) (s:=s) hu hT).mpr (by tauto)
    refine ⟨fun y => R (exactTimes y ε),fun H hH y hy => ?_⟩
    have h0 : H 0 = 0 := by
      obtain ⟨L,p,_,_,he⟩ := hH
      simp [he 0 le_rfl,signal,dot,response_zero]
    have he : exactTimes y ε = H ∘ exactTimes t ε := by
      funext j
      by_cases hj : ε j = 0
      · have hh := abs_nonpos_iff.mp ((hy j).trans_eq hj)
        simp [exactTimes,hj,sub_eq_zero.mp hh]
      · simp [exactTimes,hj,h0]
    exact (congrArg R he).trans (hR H hH)

/-- A physical witness for failure of the mixed exact/noisy criterion.
A single common record, including the entire WP 22 readout, admits two
solutions differing at *every* positive time not measured exactly. -/
theorem noisy_flows [Fintype J] {m : ℕ} (hD : D.Infinite) (hL : ∀ l ∈ D, 0 < l)
    (ht : ∀ j, 0 ≤ t j) (hε : ∀ j, 0 ≤ ε j)
    (hm : (times (exactTimes t ε)).card = m) (hn : m+2 ≤ 2*s) :
    ∃ L : Fin (m+2) → ℝ, StrictMono L ∧ (∀ i, L i ∈ D) ∧
      ∃ k, Design L k ∧ ∀ (g : Phase (Fin (m+2)) → EOS) (M : ℝ),
      (∀ i, (g i).cv = 1) → 0 ≤ M →
      ∃ u v, ∃ y : J → ℝ, SparseFlow s L g M k u ∧ SparseFlow s L g M k v ∧
        read g u = read g v ∧
        ∀ x, (∀ j, |y j - cumulative k u x (t j)| ≤ ε j ∧
          |y j - cumulative k v x (t j)| ≤ ε j) ∧
          ∀ T : ℝ, 0 < T → T ∉ Set.range (exactTimes t ε) →
            cumulative k u x T ≠ cumulative k v x T := by
  let δ := fun j => if ε j = 0 then 1 else ε j
  have hδ (j) : 0 < δ j := by
    unfold δ
    split
    · exact one_pos
    · rename_i h
      exact (hε j).lt_of_ne (Ne.symm h)
  have hu (j) : 0 ≤ exactTimes t ε j := by unfold exactTimes; split <;> simp [ht]
  obtain ⟨E,hED,hE,z,hz⟩ :=
    sensor_cluster hD (sensor_bound (fun l hl => (hL l hl).le) ht) hδ
  obtain ⟨L,hLE,hl⟩ := catalogue (m:=m) (D:=E) (by rw [hE.encard_eq]; exact ENat.coe_lt_top _)
  obtain ⟨p,q,hp,hq,hp',hq',he,hnew,_⟩ := sparse_schedule_pair
    (fun i => Set.mem_range_self (f:=L) i) hl hn hu hm
  obtain ⟨k,hk⟩ := design L (fun i => hL _ (hED (hLE i)))
  refine ⟨L,hl,fun i => hED (hLE i),k,hk,fun g M hc hM => ?_⟩
  obtain ⟨u,v,hu',hv',hr,hw⟩ := sparse_twins hk hc hM hp' hq'
  let y := fun j => if ε j = 0 then signal L p (t j) else z j
  refine ⟨u,v,y,hu',hv',hr,fun x => ⟨fun j => ?_,fun T hT ht' => ?_⟩⟩
  · rw [(hw x _ (ht j)).1,(hw x _ (ht j)).2]
    by_cases hj : ε j = 0
    · have eq : signal L p (t j) = signal L q (t j) := by simpa [exactTimes,hj] using he j
      simp [y,hj,eq]
    · have hb (i) : |z j - response (L i) (t j)| ≤ ε j := by
        simpa [δ,hj] using hz _ (hLE i) j
      rw [show y j = z j by simp [y,hj]]
      exact ⟨cluster_mixture hp hb,cluster_mixture hq hb⟩
  · rw [(hw x T hT.le).1,(hw x T hT.le).2]
    exact hnew T hT ht'

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.sensor_cluster
#print axioms Kasumi.Thermal.Free.cluster_mixture
#print axioms Kasumi.Thermal.Free.auxiliary_threshold
#print axioms Kasumi.Thermal.Free.sensor_bound
#print axioms Kasumi.Thermal.Free.noisy_threshold
#print axioms Kasumi.Thermal.Free.noisy_flows
