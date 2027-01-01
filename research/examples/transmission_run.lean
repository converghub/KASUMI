import transmission_test

/-! The first two scattering events on a gas, water and solid line.
Time in the second list is measured from impact on the solid. -/
noncomputable section
namespace Kasumi.Transmission

structure Problem where
  gas : Medium
  water : Medium
  solid : Medium
  p : ℝ
  L : ℝ
  gw : Harder gas water
  ws : Harder water solid
  incident : 1 < p
  thickness : 0 < L
  mild : 4*solid.mu ≤ 3

theorem water_mild (d : Problem) : 4*d.water.mu ≤ 3 := by
  linarith only [d.ws.shear,d.mild]

theorem gas_mild (d : Problem) : 4*d.gas.mu ≤ 3 := by
  linarith only [d.gw.shear,water_mild d]

structure Run (d : Problem) where
  q : ℝ
  r : ℝ
  first : Matched d.gas d.water d.p q
  second : Matched d.water d.solid q r

theorem run_exists (d : Problem) : Nonempty (Run d) := by
  obtain ⟨q,hq,_⟩ := match_unique d.gw d.incident
  obtain ⟨r,hr,_⟩ := match_unique d.ws (d.incident.trans hq.1)
  exact ⟨q,r,hq,hr⟩

variable {d : Problem} (u : Run d)

theorem run_unique (v : Run d) : u = v := by
  rcases u with ⟨q,r,hq,hr⟩
  rcases v with ⟨q',r',hq',hr'⟩
  obtain rfl := (match_unique d.gw d.incident).unique hq hq'
  obtain rfl := (match_unique d.ws (d.incident.trans hq.1)).unique hr hr'
  rfl

def crossing := d.L / speed d.water 1 u.q
def returning := d.L / speed d.water u.q u.r
def surfaceVelocity := jump d.water 1 u.q
def contactVelocity := jump d.solid 1 u.r
def gasFront := reflected d.gas d.p u.q (jump d.gas 1 d.p) 0
def waterline := contact d.gas d.water u.q (surfaceVelocity u) 0

def early : List Front :=
  [gasFront u,waterline u,forward d.water u.q 0,contact d.water d.solid 1 0 d.L]

def late : List Front :=
  [{ gasFront u with origin := (gasFront u).d * crossing u },
    waterline u,reflected d.water u.q u.r (surfaceVelocity u) d.L,
    contact d.water d.solid u.r (contactVelocity u) d.L,forward d.solid u.r d.L]

def joined (l r : Trace) : List Front → Prop
  | [] => l = r
  | f :: fs => l = f.l ∧ joined f.r r fs

def ordered (t : ℝ) (x : ℝ) : List Front → Prop
  | [] => True
  | f :: fs => x ≤ point f t ∧ ordered t (point f t) fs

theorem velocities : 0 < contactVelocity u ∧ contactVelocity u < surfaceVelocity u ∧
    surfaceVelocity u < jump d.gas 1 d.p := by
  have hq := d.incident.trans u.first.1
  have h := u.first.2
  have k := u.second.2
  unfold sumJump at h k
  unfold contactVelocity surfaceVelocity
  exact ⟨jump_pos d.solid le_rfl (hq.trans u.second.1),
    by linarith only [k,jump_pos d.water hq.le u.second.1],
    by linarith only [h,jump_pos d.gas d.incident.le u.first.1]⟩

theorem times : 0 < crossing u ∧ 0 < returning u ∧
    speed d.water 1 u.q * crossing u = d.L ∧
    speed d.water u.q u.r * returning u = d.L := by
  have hq := d.incident.trans u.first.1
  have hf := (rankine_hugoniot d.water le_rfl hq).1
  have hb := (rankine_hugoniot d.water hq.le u.second.1).1
  exact ⟨div_pos d.thickness hf,div_pos d.thickness hb,
    mul_div_cancel₀ _ hf.ne',mul_div_cancel₀ _ hb.ne'⟩

theorem glued :
    let G := Trace.mk d.gas d.p (jump d.gas 1 d.p)
    let S := Trace.mk d.solid 1 0
    joined G S (early u) ∧ joined G S (late u) := by
  have he := (moving_contact u.first 0).1
  have hf := (moving_contact u.second d.L).1
  simp only [reflected,contact] at he hf
  simp only [early,late,joined,gasFront,waterline,surfaceVelocity,contactVelocity,
    forward,reflected,contact]
  simp [he,hf]

theorem ready : (∀ f ∈ early u, Fits f) ∧ (∀ f ∈ late u, Fits f) := by
  have hq := d.incident.trans u.first.1
  have hg := reflected_fit d.gas (gas_mild d) d.incident.le u.first.1 (jump d.gas 1 d.p)
  have hw := reflected_fit d.water (water_mild d) hq.le u.second.1 (surfaceVelocity u)
  simp only [early,late,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
    and_true,gasFront,waterline]
  exact ⟨⟨hg 0,contact_fit ..,forward_fit _ (water_mild d) hq _,contact_fit ..,fun _ => trivial⟩,
    hg _,contact_fit ..,hw _,contact_fit ..,forward_fit _ d.mild (hq.trans u.second.1) _,fun _ => trivial⟩

theorem first_order {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ crossing u) :
    ordered t (point (gasFront u) t) (early u) := by
  have hg := (rankine_hugoniot d.gas d.incident.le u.first.1).1
  have hw := (rankine_hugoniot d.water le_rfl (d.incident.trans u.first.1)).1
  simp only [ordered,point,early,gasFront,waterline,reflected,contact,forward,zero_mul,
    zero_add,add_zero,neg_mul]
  exact ⟨le_rfl,neg_nonpos.mpr (mul_nonneg hg.le ht),mul_nonneg hw.le ht,
    (mul_le_mul_of_nonneg_left hu hw.le).trans_eq (times u).2.2.1,trivial⟩

theorem second_order {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ returning u) :
    ordered t (point (gasFront u) (crossing u + t)) (late u) := by
  have hq := d.incident.trans u.first.1
  have hg := (rankine_hugoniot d.gas d.incident.le u.first.1).1
  have hw := (rankine_hugoniot d.water hq.le u.second.1).1
  have hs := (rankine_hugoniot d.solid le_rfl (hq.trans u.second.1)).1
  have h := (mul_le_mul_of_nonneg_left hu hw.le).trans_eq (times u).2.2.2
  simp only [ordered,point,late,gasFront,waterline,reflected,contact,forward,zero_mul,
    zero_add,add_zero,neg_mul]
  exact ⟨by linarith only,add_nonpos (neg_nonpos.mpr (mul_nonneg hg.le (times u).1.le))
    (neg_nonpos.mpr (mul_nonneg hg.le ht)),by linarith only [h],
    by linarith only [mul_nonneg hw.le ht],le_add_of_nonneg_right (mul_nonneg hs.le ht),trivial⟩

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.water_mild
#print axioms Kasumi.Transmission.gas_mild
#print axioms Kasumi.Transmission.run_exists
#print axioms Kasumi.Transmission.run_unique
#print axioms Kasumi.Transmission.velocities
#print axioms Kasumi.Transmission.times
#print axioms Kasumi.Transmission.glued
#print axioms Kasumi.Transmission.ready
#print axioms Kasumi.Transmission.first_order
#print axioms Kasumi.Transmission.second_order
