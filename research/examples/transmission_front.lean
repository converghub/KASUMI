import transmission_match

/-! A signed front in a material coordinate. Mechanical dissipation is a
positive measure per unit time on the propagating discontinuity. -/
noncomputable section
namespace Kasumi.Transmission

structure Trace where
  m : Medium
  p : ℝ
  u : ℝ

def stretch (l : Trace) := J l.m l.p
def momentum (l : Trace) := l.m.rho * l.u
def energy (l : Trace) := stored l.m (stretch l) + l.m.rho*l.u^2/2

structure Front where
  l : Trace
  r : Trace
  origin : ℝ
  d : ℝ
  heat : ℝ

def point (f : Front) (t : ℝ) := f.origin + f.d*t

structure Fits (f : Front) : Prop where
  kin : -f.r.u + f.l.u = f.d * (stretch f.r - stretch f.l)
  force : f.r.p - f.l.p = f.d * (momentum f.r - momentum f.l)
  work : f.r.p*f.r.u - f.l.p*f.l.u + f.heat = f.d * (energy f.r - energy f.l)
  entropy : 0 ≤ f.heat

def contact (a b : Medium) (p u x : ℝ) : Front :=
  ⟨⟨a,p,u⟩,⟨b,p,u⟩,x,0,0⟩

def reflected (a : Medium) (p q u x : ℝ) : Front :=
  ⟨⟨a,p,u⟩,⟨a,q,u-jump a p q⟩,x,-speed a p q,speed a p q*loss a p q⟩

def forward (a : Medium) (p x : ℝ) : Front :=
  ⟨⟨a,p,jump a 1 p⟩,⟨a,1,0⟩,x,speed a 1 p,speed a 1 p*loss a 1 p⟩

theorem contact_fit (a b : Medium) (p u x : ℝ) : Fits (contact a b p u x) := by
  constructor <;> simp [contact]

theorem reflected_fit (a : Medium) (hc : 4*a.mu ≤ 3) {p q : ℝ} (hp : 1 ≤ p) (h : p < q) (u x : ℝ) :
    Fits (reflected a p q u x) := by
  obtain ⟨hs,hx,hv⟩ := rankine_hugoniot a hp h
  constructor
  · simp only [reflected,stretch]
    linarith only [hx]
  · simp only [reflected,momentum]
    linarith only [hv]
  · simp only [reflected,energy,stretch,loss]
    linear_combination (p+q)/2 * hx + (u - jump a p q/2) * (-hv)
  · exact (mul_pos hs (dissipates a hc hp h)).le

theorem forward_fit (a : Medium) (hc : 4*a.mu ≤ 3) {p : ℝ} (hp : 1 < p) (x : ℝ) :
    Fits (forward a p x) := by
  obtain ⟨hs,hx,hv⟩ := rankine_hugoniot a le_rfl hp
  constructor
  · simp only [forward,stretch]
    linarith only [hx]
  · simp only [forward,momentum]
    linarith only [hv]
  · simp only [forward,energy,stretch,loss]
    linear_combination (1+p)/2 * hx + jump a 1 p/2 * hv
  · exact (mul_pos hs (dissipates a hc le_rfl hp)).le

theorem moving_contact {a b : Medium} {p q : ℝ} (h : Matched a b p q) (x : ℝ) :
    (reflected a p q (jump a 1 p) x).r = (contact a b q (jump b 1 q) x).l ∧
    (contact a b q (jump b 1 q) x).r = (forward b q x).l := by
  have he := h.2
  unfold sumJump at he
  simp [reflected,forward,contact,show jump a 1 p - jump a p q = jump b 1 q by linarith]

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.contact_fit
#print axioms Kasumi.Transmission.reflected_fit
#print axioms Kasumi.Transmission.forward_fit
#print axioms Kasumi.Transmission.moving_contact
