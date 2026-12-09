module

public import Mathlib

/-!
# The damped pendulum and its conformal time coordinates

Definitions for the forward and bilateral series in `literature_review/EXACT_SERIES.tex`.
The real and complex state spaces use the product norm, which is the maximum norm.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace Mechanics.ExactSeries

/-- Parameters and initial data in physical time. -/
structure Problem where
  damping : ℝ
  gravity : ℝ
  initialTime : ℝ
  initialAngle : ℝ
  initialVelocity : ℝ
  damping_nonneg : 0 ≤ damping
  gravity_pos : 0 < gravity

/-- Parameters and initial data after scaling time by the square root of the gravity. -/
structure InitialData where
  damping : ℝ
  angle : ℝ
  speed : ℝ
  damping_nonneg : 0 ≤ damping

def Problem.normalized (p : Problem) : InitialData where
  damping := p.damping / Real.sqrt p.gravity
  angle := p.initialAngle
  speed := p.initialVelocity / Real.sqrt p.gravity
  damping_nonneg := div_nonneg p.damping_nonneg (Real.sqrt_nonneg _)

def Problem.normalizedTime (p : Problem) (t : ℝ) : ℝ :=
  Real.sqrt p.gravity * (t - p.initialTime)

def realField (γ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.2, -γ * y.2 - Real.sin y.1)

def complexField (γ : ℝ) (y : ℂ × ℂ) : ℂ × ℂ := (y.2, -(γ : ℂ) * y.2 - Complex.sin y.1)

def complexState (y : ℝ × ℝ) : ℂ × ℂ := ((y.1 : ℂ), (y.2 : ℂ))

@[simp] theorem complexField_complexState (γ : ℝ) (y : ℝ × ℝ) :
    complexField γ (complexState y) = complexState (realField γ y) :=
  Prod.ext (by simp [complexState, complexField, realField])
    (by simp [complexState, complexField, realField])

/-- A global solution of the normalized initial-value problem. -/
structure IsTrajectory (d : InitialData) (y : ℝ → ℝ × ℝ) : Prop where
  initial : y 0 = (d.angle, d.speed)
  hasDeriv (x : ℝ) : HasDerivAt y (realField d.damping (y x)) x

/-- The physical state consists of the lifted angle and its velocity. -/
structure IsPhysicalTrajectory (p : Problem) (y : ℝ → ℝ × ℝ) : Prop where
  initial : y p.initialTime = (p.initialAngle, p.initialVelocity)
  hasDeriv (t : ℝ) :
    HasDerivAt y ((y t).2, -p.damping * (y t).2 - p.gravity * Real.sin (y t).1) t

def fieldBound (γ speedBound : ℝ) : ℝ := (γ + 2) * (speedBound + 2)

def localRadius (γ speedBound : ℝ) : ℝ := 1 / (2 * fieldBound γ speedBound)

def InitialData.forwardSpeed (d : InitialData) : ℝ :=
  Real.sqrt (d.speed ^ 2 + 2 * (1 - Real.cos d.angle))

def InitialData.halfWidth (d : InitialData) : ℝ :=
  localRadius d.damping d.forwardSpeed / 2

def InitialData.forwardRate (d : InitialData) : ℝ := Real.pi / (2 * d.halfWidth)

def baseSinh : ℝ := Real.sinh (Real.pi / 2)

def InitialData.growthRate (d : InitialData) : ℝ := d.damping + 1

def InitialData.stretchedWidth (d : InitialData) : ℝ :=
  d.growthRate * localRadius d.damping |d.speed| / 4

def InitialData.stretchedScale (d : InitialData) : ℝ := 4 * d.stretchedWidth / Real.pi

/-- The two real time domains of the manuscript. -/
inductive Chart
  | forward
  | bilateral
  deriving DecidableEq

def Chart.domain : Chart → InitialData → Set ℝ
  | .forward, d => Ioi (-d.halfWidth)
  | .bilateral, _ => univ

def unitDisk : Set ℂ := ball 0 1

def forwardDomain (d : InitialData) : Set ℂ :=
  {z | -d.halfWidth < z.re ∧ |z.im| < d.halfWidth}

def stretchedDomain (d : InitialData) : Set ℂ := {z | |z.im| < d.stretchedWidth}

def cayley {K : Type*} [Field K] (a w : K) : K := (w - a) / (w + a)

def inverseCayley {K : Type*} [Field K] (a z : K) : K := a * ((1 + z) / (1 - z))

/-- Principal square root, written using Mathlib's principal complex power. -/
def principalSqrt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

/-- Principal inverse hyperbolic sine on the right half-plane and the strip `|im z| < 1`. -/
def complexArsinh (z : ℂ) : ℂ := Complex.log (z + principalSqrt (1 + z ^ 2))

def complexArtanh (z : ℂ) : ℂ := Complex.log (inverseCayley 1 z) / 2

def Chart.coordinate : Chart → InitialData → ℝ → ℝ
  | .forward, d, x => cayley baseSinh (Real.sinh (d.forwardRate * (x + d.halfWidth)))
  | .bilateral, d, x => Real.tanh (Real.sinh (d.growthRate * x) / d.stretchedScale)

def stretchedInverse (d : InitialData) (τ : ℂ) : ℂ :=
  complexArsinh τ / (d.growthRate : ℂ)

def Chart.inverse : Chart → InitialData → ℂ → ℂ
  | .forward, d, z =>
      complexArsinh (inverseCayley (baseSinh : ℂ) z) / (d.forwardRate : ℂ) - d.halfWidth
  | .bilateral, d, z => stretchedInverse d ((d.stretchedScale : ℂ) * complexArtanh z)

def circleRatio (ρ : ℝ) : ℝ := (1 + ρ) / (1 - ρ)

def Chart.circleBound : Chart → InitialData → ℝ → ℝ
  | .forward, d, ρ =>
      1 + d.forwardSpeed / d.forwardRate * Real.log (1 + 2 * baseSinh * circleRatio ρ)
  | .bilateral, d, ρ =>
      1 + (2 + |d.speed|) * d.stretchedScale / d.growthRate * Real.log (circleRatio ρ)

/-- The four Taylor coefficient sequences of the quadratic embedding. -/
structure Coefficients where
  angle : ℕ → ℂ
  speed : ℕ → ℂ
  sine : ℕ → ℂ
  cosine : ℕ → ℂ

/-- The finite Cauchy product of two coefficient sequences. -/
def convolution (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), a j * b (n - j)

/-- The manuscript recurrence in component form, using the coefficients of the time derivative. -/
structure SatisfiesRecurrence (d : InitialData) (h' : ℕ → ℂ) (c : Coefficients) : Prop where
  angle_zero : c.angle 0 = d.angle
  speed_zero : c.speed 0 = d.speed
  sine_zero : c.sine 0 = Real.sin d.angle
  cosine_zero : c.cosine 0 = Real.cos d.angle
  angle_succ (n : ℕ) : (n + 1 : ℂ) * c.angle (n + 1) = convolution h' c.speed n
  speed_succ (n : ℕ) : (n + 1 : ℂ) * c.speed (n + 1) =
    convolution h' (fun j => -(d.damping : ℂ) * c.speed j - c.sine j) n
  sine_succ (n : ℕ) : (n + 1 : ℂ) * c.sine (n + 1) =
    convolution h' (convolution c.speed c.cosine) n
  cosine_succ (n : ℕ) : (n + 1 : ℂ) * c.cosine (n + 1) =
    convolution h' (fun j => -convolution c.speed c.sine j) n

def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- The polynomial of degree at most `N`, including the constant coefficient. -/
def truncation (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), a n * z ^ n

def tailBound (H ρ r : ℝ) (N : ℕ) : ℝ := H * (r / ρ) ^ (N + 1) / (1 - r / ρ)

end Mechanics.ExactSeries
