import ImpactEnvelopeCone

/-! Two local constitutive measurements separated by a compressive jump. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


structure Ends where
  L : Plane
  R : Plane
  up : Plane → ℝ
  down : Plane → ℝ
  density : 0 < R 0
  compression : R 0 < L 0
  entropy : L 1 < R 1
  left : Germ cone up L
  right : Germ cone down R
  forward : tangent up L R < down R
  backward : tangent down R L < up L

variable (e : Ends)

def port (i : Bool) : Plane := if i then e.R else e.L
def localLaw (i : Bool) : Plane → ℝ := if i then e.down else e.up
def corner := pair (e.R 0) (e.L 1)
def lower := max (tangent e.up e.L (corner e)) (tangent e.down e.R (corner e))
def room := min (e.down e.R - e.up e.L - pval e.up e.L * (e.L 0-e.R 0))
  (tval e.down e.R * (e.R 1-e.L 1))

theorem end_data : (∀ i, Germ cone (localLaw e i) (port e i)) ∧
    Separated (port e) (localLaw e) := by
  constructor
  · rintro (_|_)
    · exact e.left
    · exact e.right
  · rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact e.forward
    · exact e.backward
    · exact (h rfl).elim

theorem port_positive (i : Bool) : port e i ∈ positive := by
  cases i
  · exact e.density.trans e.compression
  · exact e.density

theorem corner_positive : corner e ∈ positive := e.density

theorem outside (i : Bool) : port e i ≠ corner e := by
  intro h
  cases i
  · have he := congrArg (fun x : Plane => x 0) h
    exact e.compression.ne' he
  · have he := congrArg (fun x : Plane => x 1) h
    exact e.entropy.ne' he

theorem room_eq : room e = e.down e.R - lower e := by
  have flip (a b c : ℝ) : a - max b c = min (a-b) (a-c) := by
    rcases le_total b c with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  rw [lower,flip, tangent_plane e.up, tangent_plane e.down]
  simp only [corner,fst,snd,sub_self,mul_zero,sub_zero,add_zero,room]
  congr 1 <;> ring

theorem room_pos : 0 < room e := by
  have hT : 0 < tval e.down e.R := e.right.self_of_nhds.gradient.2
  have ht : 0 < tval e.up e.L := e.left.self_of_nhds.gradient.2
  have h := e.forward
  rw [tangent_plane] at h
  rw [room,lt_min_iff]
  exact ⟨by linarith [mul_pos ht (sub_pos.mpr e.entropy)], mul_pos hT (sub_pos.mpr e.entropy)⟩

def Matches (F : Plane → ℝ) := F =ᶠ[𝓝 e.L] e.up ∧ F =ᶠ[𝓝 e.R] e.down

theorem matches_iff (F : Plane → ℝ) :
    Matches e F ↔ Agrees (port e) (localLaw e) F := by
  constructor
  · rintro ⟨l,r⟩ (_|_)
    · exact l
    · exact r
  · exact fun h => ⟨h false,h true⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.end_data
#print axioms Kasumi.Impact.Envelope.port_positive
#print axioms Kasumi.Impact.Envelope.corner_positive
#print axioms Kasumi.Impact.Envelope.outside
#print axioms Kasumi.Impact.Envelope.room_eq
#print axioms Kasumi.Impact.Envelope.room_pos
#print axioms Kasumi.Impact.Envelope.matches_iff
