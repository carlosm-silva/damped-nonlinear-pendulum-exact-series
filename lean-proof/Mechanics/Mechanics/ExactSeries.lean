module

public import Mechanics.ExactSeries.InverseCoefficients
public import Mechanics.ExactSeries.MittagLeffler
public import Mechanics.ExactSeries.SeriesBoundary

set_option linter.style.header false

/-!
# Exact conformal series for the damped pendulum

The theorem uses the two explicit charts and the four-component Taylor recurrence of
`literature_review/EXACT_SERIES.tex`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric

namespace Mechanics.ExactSeries

/-- The normalized time domain of a chart, pulled back to physical time. -/
def Chart.physicalDomain (chart : Chart) (p : Problem) : Set ℝ :=
  p.normalizedTime ⁻¹' chart.domain p.normalized

/-- Exactness and the geometric error bound for one chart in physical time. -/
structure HasChartSeries (p : Problem) (y : ℝ → ℝ × ℝ) (chart : Chart)
    (c : Coefficients) : Prop where
  recurrence : SatisfiesRecurrence p.normalized
    (taylorCoeff (deriv (chart.inverse p.normalized))) c
  hasSum (t : ℝ) (ht : t ∈ chart.physicalDomain p) :
    HasSum (fun n => c.angle n * ((chart.coordinate p.normalized (p.normalizedTime t) : ℝ) : ℂ) ^ n)
      ((y t).1 : ℂ)
  absolute (t : ℝ) (ht : t ∈ chart.physicalDomain p) :
    Summable (fun n =>
      ‖c.angle n * ((chart.coordinate p.normalized (p.normalizedTime t) : ℝ) : ℂ) ^ n‖)
  uniform (K : Set ℝ) (hK : IsCompact K) (hKD : K ⊆ chart.physicalDomain p) :
    TendstoUniformlyOn
      (fun N t => truncation c.angle N (chart.coordinate p.normalized (p.normalizedTime t)))
      (fun t => ((y t).1 : ℂ)) atTop K
  tail (t : ℝ) (ht : t ∈ chart.physicalDomain p) (ρ : ℝ)
      (hr : |chart.coordinate p.normalized (p.normalizedTime t)| < ρ) (hρ : ρ < 1) (N : ℕ) :
    ‖((y t).1 : ℂ) -
      truncation c.angle N (chart.coordinate p.normalized (p.normalizedTime t))‖ ≤
      tailBound (chart.circleBound p.normalized ρ) ρ
        |chart.coordinate p.normalized (p.normalizedTime t)| N

@[simp] theorem Chart.physicalDomain_forward (p : Problem) :
    Chart.forward.physicalDomain p =
      Ioi (p.initialTime - p.normalized.halfWidth / Real.sqrt p.gravity) :=
  Set.ext fun t =>
    have h := Real.sqrt_pos.mpr p.gravity_pos
    show -p.normalized.halfWidth < Real.sqrt p.gravity * (t - p.initialTime) ↔
        p.initialTime - p.normalized.halfWidth / Real.sqrt p.gravity < t from
      calc
        _ ↔ -p.normalized.halfWidth / Real.sqrt p.gravity < t - p.initialTime := by
          rw [div_lt_iff₀ h, mul_comm]
        _ ↔ -p.normalized.halfWidth / Real.sqrt p.gravity + p.initialTime < t :=
          lt_sub_iff_add_lt
        _ ↔ _ := by rw [neg_div, add_comm, ← sub_eq_add_neg]

@[simp] theorem Chart.physicalDomain_bilateral (p : Problem) :
    Chart.bilateral.physicalDomain p = univ :=
  preimage_univ

private theorem compact_time_radius (p : Problem) (chart : Chart) {K : Set ℝ}
    (hK : IsCompact K) (hKD : K ⊆ chart.physicalDomain p) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      MapsTo (fun t => (chart.coordinate p.normalized (p.normalizedTime t) : ℂ))
        K (closedBall 0 r) := by
  classical
  refine
    let z (t : ℝ) := (chart.coordinate p.normalized (p.normalizedTime t) : ℂ)
    have hzd : MapsTo z K unitDisk :=
      fun _ ht => chart.coordinate_mem_unitDisk p.normalized (hKD ht)
    have hcont : ContinuousOn z K :=
      Complex.continuous_ofReal.comp_continuousOn ((chart.coordinate_continuous p.normalized).comp
        (show ContinuousOn p.normalizedTime K from (show Continuous p.normalizedTime by
          unfold Problem.normalizedTime
          fun_prop).continuousOn) hKD)
    if h : K.Nonempty then
      match hK.exists_isMaxOn h hcont.norm with
      | ⟨t, ht, hm⟩ =>
        ⟨‖z t‖, norm_nonneg _, mem_unitDisk.mp (hzd ht),
          fun _ hs => mem_closedBall_zero_iff.mpr (hm hs)⟩
    else
      ⟨0, le_rfl, zero_lt_one, fun t ht => (h ⟨t, ht⟩).elim⟩

private theorem hasChartSeries_of_disk (p : Problem) {v : ℝ → ℝ × ℝ}
    (hv : IsTrajectory p.normalized v) {chart : Chart} {u : ℂ → ℂ × ℂ}
    (hu : IsDiskSolution p.normalized v chart u) :
    HasChartSeries p (p.physicalTrajectory v) chart (diskCoefficients u) :=
  let A (z : ℂ) := (u z).1
  let z (t : ℝ) := (chart.coordinate p.normalized (p.normalizedTime t) : ℂ)
  have hz (t : ℝ) (ht : t ∈ chart.physicalDomain p) : z t ∈ unitDisk :=
    chart.coordinate_mem_unitDisk p.normalized ht
  have he (t : ℝ) (ht : t ∈ chart.physicalDomain p) :
      A (z t) = ((p.physicalTrajectory v t).1 : ℂ) :=
    congrArg Prod.fst (hu.agrees (p.normalizedTime t) ht)
  have hA : DifferentiableOn ℂ A unitDisk := hu.angle_differentiable
  { recurrence := hu.recurrence hv
    hasSum := fun t ht => he t ht ▸ taylor_hasSum hA (hz t ht)
    absolute := fun t ht => taylor_absolute hA (hz t ht)
    uniform := fun K hK hKD =>
      match compact_time_radius p chart hK hKD with
      | ⟨_, hr₀, hr₁, hr⟩ =>
        (((taylor_uniform hA hr₀ hr₁).comp z).mono hr).congr_right
          (fun t ht => he t (hKD ht))
    tail := fun t ht ρ hr hρ N =>
      have hbound (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ρ) :
          ‖A w - (p.normalized.angle : ℂ)‖ ≤ chart.circleBound p.normalized ρ :=
        have hn := mem_sphere_zero_iff_norm.mp hw
        hn ▸ hu.circleBound w (mem_unitDisk.mpr (hn.symm ▸ hρ))
      have hr' : ‖z t‖ < ρ :=
        by simpa only [z, Complex.norm_real, Real.norm_eq_abs] using! hr
      by simpa only [he t ht, z, Complex.norm_real, Real.norm_eq_abs] using!
        taylor_tail hA hρ hbound hr' N }

/-- Forward and bilateral exact series for the same unique physical trajectory. -/
theorem exactSeries (p : Problem) :
    ∃! y : ℝ → ℝ × ℝ, IsPhysicalTrajectory p y ∧
      ∀ chart : Chart,
        BijOn (chart.coordinate p.normalized) (chart.domain p.normalized) (Ioo (-1) 1) ∧
        chart.coordinate p.normalized 0 = 0 ∧
        chart.coordinate p.normalized '' Ici 0 = Ico 0 1 ∧
        ∃! c : Coefficients, HasChartSeries p y chart c :=
  match existsUnique_trajectory p.normalized with
  | ⟨v, hv, _⟩ =>
    have hy := p.isPhysicalTrajectory hv
    ⟨p.physicalTrajectory v, ⟨hy, fun chart =>
      ⟨chart.coordinate_bijOn p.normalized, chart.coordinate_zero p.normalized,
        chart.coordinate_nonneg_image p.normalized,
        match exists_diskSolution hv chart with
        | ⟨u, hu⟩ =>
          have hs := hasChartSeries_of_disk p hv hu
          ⟨diskCoefficients u, hs, fun _ hc => hc.recurrence.unique hs.recurrence⟩⟩⟩,
      fun _ hw => hw.1.unique hy⟩

/-- The finite coefficient formulas of Section 5.1 determine the series, with the same
convergence and error bounds in physical time. -/
theorem hasChartSeries_iff_explicit_recurrence {p : Problem} {y : ℝ → ℝ × ℝ}
    (hy : IsPhysicalTrajectory p y) (chart : Chart) (c : Coefficients) :
    HasChartSeries p y chart c ↔
      SatisfiesRecurrence p.normalized (chart.inverseDerivativeCoefficients p.normalized) c := by
  rw [chart.inverseDerivativeCoefficients_eq]
  refine ⟨HasChartSeries.recurrence, fun hc => ?_⟩
  obtain ⟨v, hv, _⟩ := exactSeries p
  obtain ⟨a, ha, _⟩ := (hv.2 chart).2.2.2
  rw [hy.unique hv.1, hc.unique ha.recurrence]
  exact ha

/-- The angle coefficients of the physical-time series have radius one for nonconstant
trajectories, and its root error rate at each nonzero coordinate is the modulus of that
coordinate. -/
theorem HasChartSeries.radius_and_error_rate {p : Problem} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {c : Coefficients} (h : HasChartSeries p y chart c)
    (hy : IsPhysicalTrajectory p y) (hnc : ¬ ∀ t, y t = y p.initialTime) :
    (FormalMultilinearSeries.ofScalars ℂ c.angle).radius = 1 ∧
      ∀ t ∈ chart.physicalDomain p,
        let z := chart.coordinate p.normalized (p.normalizedTime t)
        0 < |z| →
          limsup (fun n : ℕ => ‖((y t).1 : ℂ) - truncation c.angle n z‖ ^ ((n : ℝ)⁻¹)) atTop =
            |z| := by
  obtain ⟨v, hv, _⟩ := existsUnique_trajectory p.normalized
  have hyv := hy.unique (p.isPhysicalTrajectory hv)
  subst y
  obtain ⟨u, hu⟩ := exists_diskSolution hv chart
  have hc := h.recurrence.unique (hu.recurrence hv)
  subst c
  have hncv : ¬ ∀ x, v x = v 0 := by
    intro hv₀
    apply hnc
    intro t
    simp only [Problem.physicalTrajectory, hv₀]
  refine ⟨hu.taylor_radius_one hv hncv, ?_⟩
  intro t ht z hr
  have hz : (z : ℂ) ∈ unitDisk := chart.coordinate_mem_unitDisk p.normalized ht
  have he : (u (z : ℂ)).1 = ((p.physicalTrajectory v t).1 : ℂ) :=
    congrArg Prod.fst (hu.agrees (p.normalizedTime t) ht)
  have hpos : 0 < ‖(z : ℂ)‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using! hr
  simpa only [truncationError, diskCoefficients, he, Complex.norm_real, Real.norm_eq_abs] using!
    hu.error_root_limsup hv hncv hpos (mem_unitDisk.mp hz)

@[simp] theorem HasChartSeries.truncation_initial {p : Problem} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {c : Coefficients} (h : HasChartSeries p y chart c) (N : ℕ) :
    truncation c.angle N (chart.coordinate p.normalized (p.normalizedTime p.initialTime)) =
      (p.initialAngle : ℂ) := by
  simp [Problem.normalizedTime, chart.coordinate_zero, h.recurrence.angle_zero, Problem.normalized]

theorem HasChartSeries.tail_midpoint {p : Problem} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {c : Coefficients} (h : HasChartSeries p y chart c)
    (t : ℝ) (ht : t ∈ chart.physicalDomain p) (N : ℕ) :
    let z := chart.coordinate p.normalized (p.normalizedTime t)
    let ρ := (1 + |z|) / 2
    ‖((y t).1 : ℂ) - truncation c.angle N z‖ ≤
      tailBound (chart.circleBound p.normalized ρ) ρ |z| N :=
  have hz := (chart.coordinate_bijOn p.normalized).mapsTo ht
  have hρ := midpoint_radius (abs_lt.mpr hz)
  h.tail t ht _ hρ.1 hρ.2 N

/-- The manuscript's tolerance degree bounds the physical-time angle error for either chart. -/
theorem HasChartSeries.truncation_le_tolerance {p : Problem} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {c : Coefficients} (h : HasChartSeries p y chart c)
    (t : ℝ) (ht : t ∈ chart.physicalDomain p) {ρ ε : ℝ}
    (hr₀ : 0 < |chart.coordinate p.normalized (p.normalizedTime t)|)
    (hrρ : |chart.coordinate p.normalized (p.normalizedTime t)| < ρ)
    (hρ : ρ < 1) (hε : 0 < ε) :
    let z := chart.coordinate p.normalized (p.normalizedTime t)
    let N := toleranceDegree (chart.circleBound p.normalized ρ) ρ |z| ε
    ‖((y t).1 : ℂ) - truncation c.angle N z‖ ≤ ε :=
  (h.tail t ht ρ hrρ hρ _).trans
    (tailBound_toleranceDegree (chart.circleBound_pos p.normalized (hr₀.trans hrρ).le hρ)
      hr₀ hrρ hε)

/-- The forward velocity error uses the circle bound `P + 1` and the physical scale `√b`. -/
theorem HasChartSeries.forward_velocity_tail {p : Problem} {y : ℝ → ℝ × ℝ}
    {c : Coefficients} (h : HasChartSeries p y .forward c) (hy : IsPhysicalTrajectory p y)
    (t : ℝ) (ht : t ∈ Chart.forward.physicalDomain p) {ρ : ℝ}
    (hr : |Chart.forward.coordinate p.normalized (p.normalizedTime t)| < ρ)
    (hρ : ρ < 1) (N : ℕ) :
    let z := Chart.forward.coordinate p.normalized (p.normalizedTime t)
    let α := Real.sqrt p.gravity
    ‖((y t).2 : ℂ) - (α : ℂ) * truncation c.speed N z‖ ≤
      α * tailBound (p.normalized.forwardSpeed + 1) ρ |z| N := by
  obtain ⟨v, hv, _⟩ := existsUnique_trajectory p.normalized
  obtain ⟨u, hu, hspeed⟩ := exists_forwardSolution_with_speed_bound hv
  let z := Chart.forward.coordinate p.normalized (p.normalizedTime t)
  let α := Real.sqrt p.gravity
  have htraj := (p.isPhysicalTrajectory hv).unique hy
  have hc := h.recurrence.unique (hu.recurrence hv)
  have hvalue : ((y t).2 : ℂ) = (α : ℂ) * (u (z : ℂ)).2 := by
    rw [← htraj, hu.agrees (p.normalizedTime t) ht]
    simp [α, Problem.physicalTrajectory, complexState]
  have hb (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ρ) :
      ‖(u w).2 - 0‖ ≤ p.normalized.forwardSpeed + 1 := by
    rw [sub_zero]
    exact hspeed w (mem_unitDisk.mpr ((mem_sphere_zero_iff_norm.mp hw).trans_lt hρ))
  have hz : ‖(z : ℂ)‖ < ρ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  have ht' : ‖(u (z : ℂ)).2 - truncation (diskCoefficients u).speed N z‖ ≤
      tailBound (p.normalized.forwardSpeed + 1) ρ |z| N := by
    simpa only [diskCoefficients, Complex.norm_real, Real.norm_eq_abs] using
      taylor_tail hu.speed_differentiable hρ hb hz N
  calc
    ‖((y t).2 : ℂ) - (α : ℂ) * truncation c.speed N z‖ =
        α * ‖(u (z : ℂ)).2 - truncation (diskCoefficients u).speed N z‖ := by
      rw [hvalue, hc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' (Real.sqrt_nonneg _)

end Mechanics.ExactSeries
