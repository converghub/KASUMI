import FanScanNoise

/-! The selector fires on the compressed layer and nowhere else. The two integrated allocations are independent of the boost, transverse coordinate and the value of the nonzero shear. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (ha : α ≠ 0)

def strip (t : ℝ) (w : Field) (l u : ℝ) : Band :=
  ⟨l,u,fun x => readings D B z α w t (r*x)⟩
def central (t : ℝ) := strip D B z α r t (middle h α r) 0 (core a p t)
def feeding (t : ℝ) := strip D B z α r t (inlet h α r) (core a p t) (meet a p t)
def guarding (t : ℝ) := strip D B z α r t (buffer a p α r) (meet a p t) (outer t)
def exterior (t : ℝ) := strip D B z α r t (outerLayer r) (outer t) 2
def bands (t : ℝ) := [central h D B z α r t,feeding h D B z α r t,
  guarding (a:=a) (p:=p) D B z α r t,exterior D B z α r t]

theorem flat_zero {b : Band} (hv : ∀ x ∈ Icc b.left b.right, (b.data x).2=0) :
    flat b 0 := by
  intro x hx
  simp [channels,hv x hx,quiet_selector (by norm_num : |(0:ℝ)| ≤ 1/2)]

theorem flat_read_zero {b : Band} (h : b.left ≤ b.right) (hv : flat b 0) : readPair b=0 := by
  simp [flat_value h hv]

include ha ht hr
theorem core_flat : flat (central h D B z α r t) (share (compressed p),residual (compressed p)) := by
  intro x hx
  change x ∈ Icc 0 (core a p t) at hx
  have he : 0 ≤ r*(r*x) := by rw [←mul_assoc,←sq,hr,one_mul];exact hx.1
  have hg := (central_selector h ht D B z α r hr ha hx).2
  simp only [central,strip,channels,hg,one_mul]
  rw [core_read h ht D B z α r hr ha (r*x) he]
  simp only [max_eq_right (rho_post (strong h)).le]

theorem feed_flat : flat (feeding h D B z α r t) 0 := by
  apply flat_zero
  intro x _
  simp [feeding,strip,inlet_read h ht D B z α r hr ha]

include h in
theorem guard_flat : flat (guarding (a:=a) (p:=p) D B z α r t) 0 := by
  apply flat_zero
  intro x _
  simp [guarding,strip,buffer_read h ht D B z α r hr ha]

omit ha in
theorem exterior_flat : flat (exterior D B z α r t) 0 := by
  apply flat_zero
  intro x _
  simp [exterior,strip,outer_read ht D B z α r hr]

theorem bands_regular : ∀ b ∈ bands h D B z α r t, controlled a b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Buried.partition h ht
  intro b hb
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact ⟨h₁.le,fun _ hx => (central_selector h ht D B z α r hr ha hx).1,_,
      core_flat h ht D B z α r hr ha⟩
  · exact ⟨h₂.le,fun x _ => (quiet_readings h ht D B z α r hr ha (r*x)).1,_,
      feed_flat h ht D B z α r hr ha⟩
  · exact ⟨h₃.le,fun x _ => (quiet_readings h ht D B z α r hr ha (r*x)).2.1,_,
      guard_flat h ht D B z α r hr ha⟩
  exact ⟨h₄.le,fun x _ => (quiet_readings h ht D B z α r hr ha (r*x)).2.2,_,
    exterior_flat ht D B z α r hr⟩

theorem bands_read : observePair (bands h D B z α r t) =
    (2*lag a t*rate p,2*lag a t*partner p) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Buried.partition h ht
  simp only [observePair,bands,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    flat_read_zero h₂.le (feed_flat h ht D B z α r hr ha),
    flat_read_zero h₃.le (guard_flat h ht D B z α r hr ha),
    flat_read_zero h₄.le (exterior_flat ht D B z α r hr),add_zero]
  rw [flat_value h₁.le (core_flat h ht D B z α r hr ha)]
  simp only [central,strip,sub_zero,(core_allocation h t).1,(core_allocation h t).2]

end Kasumi.Fan
#print axioms Kasumi.Fan.flat_zero
#print axioms Kasumi.Fan.flat_read_zero
#print axioms Kasumi.Fan.core_flat
#print axioms Kasumi.Fan.feed_flat
#print axioms Kasumi.Fan.guard_flat
#print axioms Kasumi.Fan.exterior_flat
#print axioms Kasumi.Fan.bands_regular
#print axioms Kasumi.Fan.bands_read
