import ImpactTune

/-! Independent choices of both impedance ratios. Even after fixing
the incident Mach pair, the vorticity trace and the liquid equation
of state, the two reflected waves remain selectable. -/
noncomputable section
namespace Kasumi.Impact
open Coupled

def tunedFluid (g : StiffPhase.EOS) {p d Z : ℝ} (hp : 0 < p + g.pInf) (hd : 0 < d)
    (hz : 0 < Z) : Fluid :=
  let a : Fluid := ⟨g,1,p,zero_lt_one,hp⟩
  ⟨g,Z^2 / a.K d,p,div_pos (sq_pos_of_pos hz) (a.K_pos hd.le),hp⟩

theorem tuned_impedance (g : StiffPhase.EOS) {p d Z : ℝ} (hp : 0 < p + g.pInf)
    (hd : 0 < d) (hz : 0 < Z) : (tunedFluid g hp hd hz).Z d = Z := by
  let a : Fluid := ⟨g,1,p,zero_lt_one,hp⟩
  change Real.sqrt (Z^2 / a.K d * a.K d) = Z
  rw [div_mul_cancel₀ _ (a.K_pos hd.le).ne',Real.sqrt_sq hz.le]

theorem liquid_reflect (S : Stack) :
    Film.Nonexpanding S ↔ S.water.Z ≤ Solid.impedance S.solid := by
  rw [Film.Nonexpanding,Incident.delta,sub_nonneg,Incident.reflect,Stack.load,Solid.load_Z]

theorem compression_safe (S : Stack) (hz : Film.Nonexpanding S)
    (hc : S.water.v < S.solid.c) : S.Oriented := by
  rw [Stack.Oriented,Stack.speed,S.water.speed_shock S.load hz]
  exact (sub_le_self _ (div_nonneg hz (S.water.post.Z_pos hz).le)).trans_lt hc

theorem select (g : Incident) (hp : 0 ≤ g.a.p) (A : StiffPhase.EOS)
    (ha : 0 < g.a.p + A.pInf) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    {k m depth gap e : ℝ} (hk : 0 < k) (hm : 0 < m) (hd : 0 < depth)
    (hc : 0 < gap) (he : 0 < e) :
    ∃ S : Stack, S.gas = g ∧ S.f = f ∧ S.depth = depth ∧ S.liquid.g = A ∧
      S.liquid.Z g.d = k*g.Z ∧ Solid.impedance S.solid = m*S.water.Z ∧
      S.solid.c = S.speed + gap ∧ S.solid.e = e ∧ S.Oriented := by
  let L := tunedFluid A ha g.strong (mul_pos hk g.Z_pos)
  let w := g.transmit L
  let Z := m*w.Z
  have hZ : 0 < Z := mul_pos hm w.Z_pos
  let B : Load := ⟨Z^2,0,pow_pos hZ _,le_rfl⟩
  let c := w.velocity B + gap
  have hC : 0 < c := add_pos (w.positive B) hc
  let A' : Solid.Material := ⟨Z/c,c,g.a.p,e,div_pos hZ hC,hC,hp,he⟩
  let S : Stack := ⟨g,L,A',depth,hd,rfl,rfl,f,fun _ => 0,hf,contDiff_const⟩
  have ez : Solid.impedance S.solid = m*S.water.Z := div_mul_cancel₀ _ hC.ne'
  have lb : S.load = B := by
    unfold Stack.load Solid.load
    simp only [ez]
    rfl
  have cc : S.solid.c = S.speed + gap := by rw [Stack.speed,lb]; rfl
  exact ⟨S,rfl,rfl,rfl,rfl,tuned_impedance A ha g.strong (mul_pos hk g.Z_pos),
    ez,cc,rfl,by rw [Stack.Oriented,cc]; exact lt_add_of_pos_right _ hc⟩

theorem gas_regime (S : Stack) {k : ℝ} (h : S.liquid.Z S.gas.d = k*S.gas.Z) :
    (S.gas.delta S.liquid.load < 0 ↔ k < 1) ∧
    (S.gas.delta S.liquid.load = 0 ↔ k = 1) ∧
    (0 < S.gas.delta S.liquid.load ↔ 1 < k) := by
  rw [Incident.delta,sub_neg,sub_eq_zero,sub_pos,←not_le,←not_le (a := S.gas.star _),
    Incident.reflect,Incident.matched,Incident.release,Fluid.load_Z,h]
  have hz := S.gas.Z_pos
  simp only [not_le]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro e
  · exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using
      (show k*S.gas.Z < 1*S.gas.Z by simpa using e)) hz.le
  · simpa using mul_lt_mul_of_pos_right e hz
  · exact mul_right_cancel₀ hz.ne' (by simpa using e)
  · rw [e,one_mul]
  · exact lt_of_mul_lt_mul_right (by simpa using e) hz.le
  · simpa using mul_lt_mul_of_pos_right e hz

theorem solid_regime (S : Stack) {m : ℝ} (h : Solid.impedance S.solid = m*S.water.Z) :
    (S.water.delta S.load < 0 ↔ m < 1) ∧
    (S.water.delta S.load = 0 ↔ m = 1) ∧ (0 < S.water.delta S.load ↔ 1 < m) := by
  rw [Incident.delta,sub_neg,sub_eq_zero,sub_pos,←not_le,←not_le (a := S.water.star _),
    Incident.reflect,Incident.matched,Incident.release,Stack.load,Solid.load_Z,h]
  simp only [not_le]
  have hz := S.water.Z_pos
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro e
  · exact lt_of_mul_lt_mul_right (by simpa using e) hz.le
  · simpa using mul_lt_mul_of_pos_right e hz
  · exact mul_right_cancel₀ hz.ne' (by simpa using e)
  · rw [e,one_mul]
  · exact lt_of_mul_lt_mul_right (by simpa using e) hz.le
  · simpa using mul_lt_mul_of_pos_right e hz

end Kasumi.Impact
#print axioms Kasumi.Impact.tuned_impedance
#print axioms Kasumi.Impact.liquid_reflect
#print axioms Kasumi.Impact.compression_safe
#print axioms Kasumi.Impact.select
#print axioms Kasumi.Impact.gas_regime
#print axioms Kasumi.Impact.solid_regime
