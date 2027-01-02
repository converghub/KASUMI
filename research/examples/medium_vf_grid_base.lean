import medium_fb_system

/-! Expanding gas in the reference volume coordinate x ∈ [0,1/2].
The imposed pressure is one function of time shared by every mesh. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial

def scale (c t : ℝ) := 1 + c*t^2

def invariant (c a κ t x : ℝ) := a - c*x + 4*κ*c^2*t^3/3

def effective (c a κ t x : ℝ) :=
  invariant c a κ t x / (scale c t)^2 - κ*(2*c*t)/scale c t

def step (n : ℕ) : ℝ := 1/(2*((n:ℝ)+1))

def node {n : ℕ} (i : Fin (n+1)) := (i.val+1:ℝ)*step n

def exterior (d : LoadModel) (c a κ t : ℝ) :=
  effective c a κ t (1/2) -
    (loadMass d (scale c t)*c + resistance d (scale c t) (c*t))

def sample (n : ℕ) (c a κ t : ℝ) : Phase n :=
  (t, fun i => 2*node i * scale c t, fun i => 2*c*t*node i,
    fun i => invariant c a κ t (node i)*(step n)^2)

theorem scale_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < scale c t := by
  unfold scale
  positivity

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.scale_pos
