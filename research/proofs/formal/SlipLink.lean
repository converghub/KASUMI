import SlipShock
import EulerRay

/-! Realize the analytic profile in the conservative model and its
moving-front conditions. The constant continuation outside 0 < z < 1
plays no part in the derivatives or in the traces at the shock. -/
noncomputable section
namespace Kasumi.SlipLink
open Finset SlipShock PhaseDrag PhaseAffine
attribute [local simp] SlipShock.final_coord

def g (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) : StiffPhase.EOS :=
  ⟨2,L i,0,1,by norm_num,hL i,by norm_num⟩

def n (D : ℝ) : EulerRay.Axis A := ⟨![1,0],D⟩

def q (r D c z₀ x : ℝ) (i : I) : NormalTrace.State A :=
  if h : (r=1 ∨ r= -1) ∧ 0 < z₀-x ∧ z₀-x < 1 then
    ⟨rho r (z₀-x) i,eff r (z₀-x) i,velocity r D c (z₀-x) i,
      (positive h.1 h.2.1 h.2.2 i).1,(positive h.1 h.2.1 h.2.2 i).2.1⟩
  else ⟨1,1,0,one_pos,one_pos⟩

def rates (r c z₀ x : ℝ) (i : I) : EulerRay.Rates A :=
  ⟨0, ![0,-(j i * (s i*√6))], j i * (3*(z₀-x) - (v i (z₀-x)+c)*(s i*√6)),
    ![-r,-(s i*√6)]⟩

variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D c z₀ x : ℝ)
    {r : ℝ} (hr : r=1 ∨ r= -1) (hz : 0 < z₀-x) (hz' : z₀-x < 1)
include hr hz hz'

theorem unpack (i : I) :
    (q r D c z₀ x i).ρ = rho r (z₀-x) i ∧ (q r D c z₀ x i).p = eff r (z₀-x) i ∧
    (q r D c z₀ x i).v = velocity r D c (z₀-x) i := by
  simp [q,hr,hz,hz']

theorem fluxes (i : I) :
    EulerRay.mass (n D) (q r D c z₀ x i) = mf r (z₀-x) i ∧
    EulerRay.mom (g L hL i) (n D) (q r D c z₀ x i) 0 = nf L r D (z₀-x) i ∧
    EulerRay.mom (g L hL i) (n D) (q r D c z₀ x i) 1 = tf r c (z₀-x) i ∧
    EulerRay.total (g L hL i) (n D) (q r D c z₀ x i) = ef L r D c (z₀-x) i := by
  obtain ⟨ha,hb,hc⟩ := unpack D c z₀ x hr hz hz' i
  have hu : NormalTrace.u (n D).ν (q r D c z₀ x i) = u r (z₀-x)+D := by
    simp [NormalTrace.u,n,Fin.sum_univ_two,hc,velocity]
  have hm : EulerRay.mass (n D) (q r D c z₀ x i) = mf r (z₀-x) i := by
    rw [EulerRay.mass,NormalTrace.j,hu,ha]
    simp [n,mf]
  have hp : FrontHeat.p (g L hL i) (q r D c z₀ x i) = p L r (z₀-x) i := by
    rw [FrontHeat.p,hb]
    rfl
  have he : FrontHeat.E (g L hL i) (q r D c z₀ x i) = E L r D c (z₀-x) i := by
    rw [FrontHeat.E,FrontHeat.U,hb,hc,ha]
    norm_num [g,E]
  refine ⟨hm,?_,?_,?_⟩
  · rw [EulerRay.mom,hm,hp,hc]
    simp [n,nf,velocity]
  · rw [EulerRay.mom,hm,hc]
    simp [n,tf,velocity]
  rw [EulerRay.total,hu,hp,he]
  simp [n,ef]

theorem along (i : I) :
    EulerRay.Along (g L hL i) (n D) (fun y => q r D c z₀ y i) x (rates r c z₀ x i) := by
  have ho : ∀ᶠ y in nhds x, 0 < z₀-y ∧ z₀-y < 1 :=
    (z_deriv z₀ x).continuousAt (Ioo_mem_nhds hz hz')
  obtain ⟨hm,hn,ht,he⟩ := derivative L D c z₀ x hr hz hz' i
  refine ⟨hm.congr_of_eventuallyEq (ho.mono fun y h =>
    (fluxes L hL D c z₀ y hr h.1 h.2 i).1),?_,he.congr_of_eventuallyEq (ho.mono fun y h =>
    (fluxes L hL D c z₀ y hr h.1 h.2 i).2.2.2),?_⟩
  · intro a
    fin_cases a
    · exact hn.congr_of_eventuallyEq (ho.mono fun y h =>
        (fluxes L hL D c z₀ y hr h.1 h.2 i).2.1)
    exact ht.congr_of_eventuallyEq (ho.mono fun y h =>
      (fluxes L hL D c z₀ y hr h.1 h.2 i).2.2.1)
  intro a
  have hvel : ∀ᶠ y in nhds x, (q r D c z₀ y i).v a = velocity r D c (z₀-y) i a :=
    ho.mono fun y h => congrFun (unpack D c z₀ y hr h.1 h.2 i).2.2 a
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun y => velocity r D c (z₀-y) i a) ?_ hvel
  fin_cases a
  · change HasDerivAt (fun y => 2+r*(z₀-y)+D) (-r) x
    simpa using ((((z_deriv z₀ x).const_mul r).const_add 2).add_const D)
  exact v_deriv z₀ x c i

theorem speeds : EulerRay.vel (q r D c z₀ x) = velocity r D c (z₀-x) :=
  funext fun i => (unpack D c z₀ x hr hz hz' i).2.2

theorem temperatures : EulerRay.temp (g L hL) (q r D c z₀ x) = T r (z₀-x) := by
  funext i
  obtain ⟨ha,hb,_⟩ := unpack D c z₀ x hr hz hz' i
  norm_num [EulerRay.temp,g,ha,hb,T]

theorem coupled {h : I → I → ℝ} (hh : Law h) :
    EulerRay.At (g L hL) (fun _ : Unit => n D) (q r D c z₀ x)
      (k (z₀-x)) h (fun _ => rates r c z₀ x) := by
  refine ⟨law hz,hh,fun i => ?_,fun i a => ?_,fun i => ?_⟩
  · simp [rates]
  · rw [speeds D c z₀ x hr hz hz']
    fin_cases a
    · simp [rates,forceN]
    simp [rates,forceT r D c hz]
  · rw [temperatures L hL D c z₀ x hr hz hz',speeds D c z₀ x hr hz hz',
      (unpack D c z₀ x hr hz hz' i).2.2,heating r D c hz,exchange]
    rw [dot,Fin.sum_univ_two,forceN,forceT r D c hz]
    simp [rates,velocity]
    ring

theorem compression :
    EulerRay.compression (g L hL) (fun _ : Unit => n D) (q r D c z₀ x)
      (fun _ => rates r c z₀ x) = r * (4*(1-r*(z₀-x)) - ∑ i,L i) := by
  have hp (i : I) := (unpack D c z₀ x hr hz hz' i).2.1
  simp [EulerRay.compression,FrontHeat.p,dot,Fin.sum_univ_three,Fin.sum_univ_two,n,
    rates,hp,g,eff,j,u]
  ring

theorem friction :
    EulerRay.friction (q r D c z₀ x) (k (z₀-x)) = 12*(z₀-x) := by
  rw [EulerRay.friction,speeds D c z₀ x hr hz hz']
  simp [heating r D c hz,Fin.sum_univ_three,j]
  ring

omit hr hz hz' in
theorem admissible (ha : 0 < z₀) (hb : z₀ < 1) (i : I) :
    FrontHeat.Admissible (g L hL i) (n D).ν D (q 1 D c z₀ 0 i) (q (-1) D c z₀ 0 i) := by
  have hlo : 0 < z₀-0 := by simpa
  have hhi : z₀-0 < 1 := by simpa
  obtain ⟨hm,hn,ht,he,hj,hp⟩ := jump L D c hlo hhi i
  obtain ⟨hl,hnl,htl,hel⟩ := fluxes L hL D c z₀ 0 (r:=1) (.inl rfl) hlo hhi i
  obtain ⟨hr',hnr,htr,her⟩ := fluxes L hL D c z₀ 0 (r:=-1) (.inr rfl) hlo hhi i
  refine ⟨⟨hl.trans (hm.trans hr'.symm),?_,hel.trans (he.trans her.symm)⟩,
    by norm_num [n,Fin.sum_univ_two],Or.inl ⟨?_,lt_of_lt_of_eq hj hl.symm⟩⟩
  · intro a
    fin_cases a
    · exact hnl.trans (hn.trans hnr.symm)
    exact htl.trans (ht.trans htr.symm)
  rw [(unpack D c z₀ 0 (.inl rfl) hlo hhi i).2.1,(unpack D c z₀ 0 (.inr rfl) hlo hhi i).2.1]
  exact (sub_lt_sub_iff_right _).mp hp

theorem mach (i : I) :
    FrontHeat.mach (g L hL i) (q r D c z₀ x i) = √(lab2 r D c (z₀-x) i) := by
  obtain ⟨ha,hb,hc⟩ := unpack D c z₀ x hr hz hz' i
  rw [FrontHeat.mach,ha,hb,hc]
  rfl

theorem normalMach (i : I) :
    let Q := q r D c z₀ x i
    Q.ρ*(NormalTrace.u (n D).ν Q - D)^2 / ((g L hL i).γ * Q.p) = rel2 r (z₀-x) i := by
  obtain ⟨ha,hb,hc⟩ := unpack D c z₀ x hr hz hz' i
  simp [NormalTrace.u,n,Fin.sum_univ_two,ha,hb,hc,g,velocity,rel2]

omit hr hz hz'

theorem steep (ha : 0 < z₀) (hb : z₀ < 1) (i : I) :
    (q 1 D c z₀ 0 i).p < (q (-1) D c z₀ 0 i).p := by
  have hlo : 0 < z₀-0 := by simpa
  have hhi : z₀-0 < 1 := by simpa
  rw [(unpack D c z₀ 0 (.inl rfl) hlo hhi i).2.1,(unpack D c z₀ 0 (.inr rfl) hlo hhi i).2.1]
  simp only [eff,u]
  apply mul_lt_mul_of_pos_left _ (j_pos i)
  linarith only [ha]

theorem genuine (ha : 0 < z₀) (hb : z₀ < 1) (i : I) :
    0 < FrontHeat.shockBoth (g L hL i) (n D).ν D (q 1 D c z₀ 0 i) (q (-1) D c z₀ 0 i) :=
  (FrontHeat.strictBoth (Or.inl (admissible L hL D c z₀ ha hb i))).mpr (steep D c z₀ ha hb i).ne

theorem allMach {N M : ℝ} (hN : 1 < N) (hM : 0 ≤ M) (i : I) :
    ∃ z D c, 0 < z ∧ z < 1 ∧
    (∀ l, let Q := q 1 D c z 0 l
          Q.ρ*(NormalTrace.u (n D).ν Q - D)^2 / ((g L hL l).γ*Q.p) = N^2) ∧
    FrontHeat.mach (g L hL i) (q 1 D c z 0 i) = M ∧
    ∀ l, 0 < FrontHeat.shockBoth (g L hL l) (n D).ν D (q 1 D c z 0 l) (q (-1) D c z 0 l) := by
  obtain ⟨z,d,b,hz,hz',hn,hm⟩ := prescribe hN hM i
  have hlo : 0 < z-0 := by simpa
  have hhi : z-0 < 1 := by simpa
  refine ⟨z,d,b,hz,hz',?_,?_,genuine L hL d b z hz hz'⟩
  · intro l
    simpa only [sub_zero,hn] using normalMach L hL d b z 0 (r:=1) (.inl rfl) hlo hhi l
  simpa only [sub_zero,hm] using mach L hL d b z 0 (r:=1) (.inl rfl) hlo hhi i

/-! Reparametrization by a strictly increasing normal coordinate
multiplies all kinetic rates, including the curl, by its derivative.
In exchange it requires scaling the resistance by that same number. -/
def stretch (w : ℝ) (a : EulerRay.Rates A) : EulerRay.Rates A :=
  ⟨a.dm*w,fun j => a.dp j*w,a.dE*w,fun j => a.dv j*w⟩

def resistance (w z : ℝ) (i l : I) := k z i l * w

theorem scaled_force (v : I → A → ℝ) (w z : ℝ) (i : I) (a : A) :
    force v (resistance w z) i a = force v (k z) i a * w := by
  rw [force,force,lap,lap,sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  unfold resistance; ring

theorem scaled_heat (v : I → A → ℝ) (w z : ℝ) (i : I) :
    heat v (resistance w z) i = heat v (k z) i * w := by
  rw [heat,heat,div_mul_eq_mul_div,sum_mul]
  refine congrArg (fun x : ℝ => x/2) (sum_congr rfl fun _ _ => ?_)
  unfold resistance; ring

theorem scaled_law {w z : ℝ} (hw : 0 < w) (ha : 0 < z) : Law (resistance w z) := by
  have hl := law ha
  exact ⟨fun i l => congrArg (fun x : ℝ => x*w) (hl.1 i l),
    fun i l => mul_nonneg (hl.2 i l) hw.le⟩

theorem reparam {w : ℝ} {f : ℝ → ℝ} (df : HasDerivAt f w x)
    (hs : r=1 ∨ r= -1) (ha : 0 < z₀-f x) (hb : z₀-f x < 1) (i : I) :
    EulerRay.Along (g L hL i) (n D) (fun y => q r D c z₀ (f y) i) x
      (stretch w (rates r c z₀ (f x) i)) := by
  have h := along L hL D c z₀ (f x) hs ha hb i
  exact ⟨h.mass_eq.comp x df,fun a => (h.mom_eq a).comp x df,h.energy_eq.comp x df,
    fun a => (h.vel_eq a).comp x df⟩

theorem scaled_coupling {w : ℝ} (hw : 0 < w) (hs : r=1 ∨ r= -1)
    (ha : 0 < z₀-x) (hb : z₀-x < 1) {h : I → I → ℝ} (hh : Law h) :
    EulerRay.At (g L hL) (fun _ : Unit => n D) (q r D c z₀ x)
      (resistance w (z₀-x)) h (fun _ i => stretch w (rates r c z₀ x i)) := by
  have h0 := coupled L hL D c z₀ x hs ha hb hh
  refine ⟨scaled_law hw ha,hh,fun i => ?_,fun i a => ?_,fun i => ?_⟩
  · simp [stretch,rates]
  · have hm := h0.mom_eq i a
    simp only [Fintype.sum_unique] at hm
    simp only [Fintype.sum_unique,stretch,scaled_force,hm,neg_mul]
  have he := h0.energy_eq i
  have ht : lap h (EulerRay.temp (g L hL) (q r D c z₀ x)) i = 0 := by
    rw [temperatures L hL D c z₀ x hs ha hb,exchange]
  simp only [Fintype.sum_unique,ht,sub_zero] at he
  simp only [Fintype.sum_unique,stretch,he,ht,sub_zero,scaled_heat,dot,scaled_force,sub_mul,sum_mul]
  simp only [mul_assoc]
end Kasumi.SlipLink
#print axioms Kasumi.SlipLink.unpack
#print axioms Kasumi.SlipLink.fluxes
#print axioms Kasumi.SlipLink.along
#print axioms Kasumi.SlipLink.speeds
#print axioms Kasumi.SlipLink.temperatures
#print axioms Kasumi.SlipLink.coupled
#print axioms Kasumi.SlipLink.compression
#print axioms Kasumi.SlipLink.friction
#print axioms Kasumi.SlipLink.admissible
#print axioms Kasumi.SlipLink.mach
#print axioms Kasumi.SlipLink.normalMach
#print axioms Kasumi.SlipLink.steep
#print axioms Kasumi.SlipLink.genuine
#print axioms Kasumi.SlipLink.allMach
#print axioms Kasumi.SlipLink.scaled_force
#print axioms Kasumi.SlipLink.scaled_heat
#print axioms Kasumi.SlipLink.scaled_law
#print axioms Kasumi.SlipLink.reparam
#print axioms Kasumi.SlipLink.scaled_coupling
