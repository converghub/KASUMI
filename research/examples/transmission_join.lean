import transmission_run

/-! Matching at both interaction times. All three balances have the
specified initial trace. No impulse or energy is inserted on rematching. -/
noncomputable section
namespace Kasumi.Transmission
open Set

def incoming (d : Problem) : List Front :=
  [⟨⟨d.gas,d.p,jump d.gas 1 d.p⟩,⟨d.water,1,0⟩,0,0,0⟩,contact d.water d.solid 1 0 d.L]

def weighted (U : Trace → ℝ) (F : ℝ → ℝ) (fs : List Front) (t : ℝ) :=
  (fs.map fun f => (U f.r - U f.l)*F (point f t)).sum

variable {d : Problem} (u : Run d)

theorem initial_trace (U : Trace → ℝ) (F : ℝ → ℝ) :
    weighted U F (early u) 0 = weighted U F (incoming d) 0 := by
  have h := u.first.2
  unfold sumJump at h
  simp only [weighted,early,incoming,gasFront,waterline,surfaceVelocity,reflected,contact,
    forward,point,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mul_zero,add_zero,
    show jump d.gas 1 d.p - jump d.gas d.p u.q = jump d.water 1 u.q by linarith]
  ring

theorem crossing_trace (U : Trace → ℝ) (F : ℝ → ℝ) :
    weighted U F (early u) (crossing u) = weighted U F (late u) 0 := by
  have h := u.second.2
  unfold sumJump at h
  simp only [weighted,early,late,gasFront,waterline,surfaceVelocity,contactVelocity,
    reflected,contact,forward,point,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    mul_zero,add_zero,zero_mul,zero_add,(times u).2.2.1,
    show jump d.water 1 u.q - jump d.water u.q u.r = jump d.solid 1 u.r by linarith]
  ring

theorem weak_across (w : Mix) (z : Probe) (s t : ℝ) :
    (∫ τ in s..crossing u, rate w z (early u) τ) + (∫ τ in (0:ℝ)..t, rate w z (late u) τ) =
      pairing w z (late u) t - pairing w z (early u) s := by
  have he : pairing w z (early u) (crossing u) = pairing w z (late u) 0 :=
    crossing_trace u (value w) (fun x => ∫ y in x..z.upper, z.φ y)
  rw [weak_interval w z (ready u).1,weak_interval w z (ready u).2,he]
  ring

def heatRate (fs : List Front) := (fs.map Front.heat).sum
def released := crossing u * heatRate (early u) + returning u * heatRate (late u)

theorem heat_budget :
    let A := speed d.gas d.p u.q * loss d.gas d.p u.q
    let B := speed d.water 1 u.q * loss d.water 1 u.q
    let C := speed d.water u.q u.r * loss d.water u.q u.r
    let D := speed d.solid 1 u.r * loss d.solid 1 u.r
    released u = crossing u * (A+B) + returning u * (A+C+D) ∧
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D := by
  have hq := d.incident.trans u.first.1
  have h (a : Medium) (hc : 4*a.mu ≤ 3) {p q : ℝ} (hp : 1 ≤ p) (he : p < q) :=
    mul_pos (rankine_hugoniot a hp he).1 (dissipates a hc hp he)
  refine ⟨?_,h _ (gas_mild d) d.incident.le u.first.1,h _ (water_mild d) le_rfl hq,
    h _ (water_mild d) hq.le u.second.1,h _ d.mild le_rfl (hq.trans u.second.1)⟩
  simp [released,heatRate,early,late,gasFront,waterline,reflected,contact,forward,add_assoc]

/-- The data and both output states are fixed by the two incident
compression problems. Competitors are explicitly restricted to this class. -/
structure WeakRun (u : Run d) : Prop where
  order₁ : ∀ t ∈ Icc 0 (crossing u), ordered t (point (gasFront u) t) (early u)
  order₂ : ∀ t ∈ Icc 0 (returning u),
    ordered t (point (gasFront u) (crossing u + t)) (late u)
  jumps : (∀ f ∈ early u, Fits f) ∧ (∀ f ∈ late u, Fits f)
  start : ∀ w z, pairing w z (early u) 0 = pairing w z (incoming d) 0
  weak : ∀ w z, ∀ t ∈ Icc 0 (returning u),
    (∫ τ in (0:ℝ)..crossing u, rate w z (early u) τ) + (∫ τ in (0:ℝ)..t, rate w z (late u) τ) =
      pairing w z (late u) t - pairing w z (incoming d) 0
  irreversible : 0 < released u

theorem solved (d : Problem) : ∃! u : Run d, WeakRun u := by
  obtain ⟨u⟩ := run_exists d
  have h (w : Mix) (z : Probe) : pairing w z (early u) 0 = pairing w z (incoming d) 0 :=
    initial_trace u (value w) (fun x => ∫ y in x..z.upper, z.φ y)
  refine ⟨u,⟨fun _ ht => first_order u ht.1 ht.2, fun _ ht => second_order u ht.1 ht.2,
    ready u,h,fun w z t _ => ?_,?_⟩,fun v _ => run_unique v u⟩
  · rw [weak_across,h]
  · obtain ⟨he,ha,hb,hc,hd⟩ := heat_budget u
    rw [he]
    exact add_pos (mul_pos (times u).1 (add_pos ha hb))
      (mul_pos (times u).2.1 (add_pos (add_pos ha hc) hd))

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.initial_trace
#print axioms Kasumi.Transmission.crossing_trace
#print axioms Kasumi.Transmission.weak_across
#print axioms Kasumi.Transmission.heat_budget
#print axioms Kasumi.Transmission.solved
