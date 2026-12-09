module

public import Mechanics.ExactSeries.TimeMaps

/-!
# Gluing the complex-time solution

Local disks agree on their overlaps by the identity theorem. The forward half-strip and
the inverse image of the stretched strip fit inside the respective unions of disks.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Mechanics.ExactSeries

private theorem real_mem_ball {x c R : ℝ} :
    (x : ℂ) ∈ ball (c : ℂ) R ↔ x ∈ Ioo (c - R) (c + R) :=
  calc
    (x : ℂ) ∈ ball (c : ℂ) R ↔ x ∈ ball c R := by
      simp only [mem_ball, Complex.isometry_ofReal.dist_eq]
    _ ↔ _ := by rw [Real.ball_eq_Ioo]

private theorem localDisk_agrees {d : InitialData} {y : ℝ → ℝ × ℝ} (hy : IsTrajectory d y)
    {c R : ℝ} (hR : 0 < R) {u : ℂ → ℂ × ℂ} (hu₀ : u c = complexState (y c))
    (hu : ∀ z ∈ ball (c : ℂ) R, HasDerivAt u (complexField d.damping (u z)) z)
    (hb : ∀ z ∈ ball (c : ℂ) R, ‖u z - complexState (y c)‖ ≤ 1) :
    ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R → u x = complexState (y x) :=
  have hreal (x : ℝ) :
      HasDerivAt (fun t => complexState (y t))
        (complexField d.damping (complexState (y x))) x :=
    (complexField_complexState d.damping (y x)).symm ▸
      (((hasDerivAt_fst (hy.hasDeriv x)).ofReal_comp).prodMk
        ((hasDerivAt_snd (hy.hasDeriv x)).ofReal_comp))
  have huReal (x : ℝ) (hx : x ∈ Ioo (c - R) (c + R)) :
      HasDerivAt (fun t : ℝ => u (t : ℂ)) (complexField d.damping (u x)) x :=
    have h := hu x (real_mem_ball.mpr hx)
    ((hasDerivAt_fst h).comp_ofReal).prodMk ((hasDerivAt_snd h).comp_ofReal)
  have huStrip (x : ℝ) (hx : x ∈ Ioo (c - R) (c + R)) : |(u x).1.im| ≤ 1 :=
    calc
      |(u x).1.im| = |((u x).1 - ((y c).1 : ℂ)).im| := by simp
      _ ≤ ‖(u x).1 - ((y c).1 : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖u x - complexState (y c)‖ := norm_fst_le (u x - complexState (y c))
      _ ≤ 1 := hb x (real_mem_ball.mpr hx)
  fun x hx =>
    ODE_solution_unique_of_mem_Ioo
      (s := fun _ => {w : ℂ × ℂ | |w.1.im| ≤ 1})
      (fun _ _ => complexField_lipschitz d.damping_nonneg)
      (show c ∈ Ioo (c - R) (c + R) from real_mem_ball.mp (mem_ball_self hR))
      (fun t ht => ⟨huReal t ht, huStrip t ht⟩)
      (fun t _ => ⟨hreal t, show |(complexState (y t)).1.im| ≤ 1 by simp [complexState]⟩)
      hu₀ (real_mem_ball.mp hx)

private theorem realPart_mem_ball {z : ℂ} {c R : ℝ} (hz : z ∈ ball (c : ℂ) R) :
    (z.re : ℂ) ∈ ball (c : ℂ) R :=
  mem_ball_iff_norm.mpr (calc
    ‖(z.re : ℂ) - (c : ℂ)‖ = |(z - (c : ℂ)).re| := by
      simp [← Complex.ofReal_sub, Real.norm_eq_abs]
    _ ≤ ‖z - (c : ℂ)‖ := Complex.abs_re_le_norm _
    _ < R := mem_ball_iff_norm.mp hz)

private theorem eqOn_disk_inter {a b r s : ℝ} {u v : ℂ → ℂ × ℂ}
    (hu : DifferentiableOn ℂ u (ball (a : ℂ) r)) (hv : DifferentiableOn ℂ v (ball (b : ℂ) s))
    (he : ∀ t : ℝ, (t : ℂ) ∈ ball (a : ℂ) r ∩ ball (b : ℂ) s → u t = v t) :
    EqOn u v (ball (a : ℂ) r ∩ ball (b : ℂ) s) :=
  fun z hz =>
    let U := ball (a : ℂ) r ∩ ball (b : ℂ) s
    have ho : IsOpen U := isOpen_ball.inter isOpen_ball
    have hq : (z.re : ℂ) ∈ U := ⟨realPart_mem_ball hz.1, realPart_mem_ball hz.2⟩
    have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] z.re) (𝓝[≠] (z.re : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto z.re).mono_left nhdsWithin_le_nhds)
        ((show ∀ᶠ t in 𝓝[≠] z.re, t ≠ z.re from self_mem_nhdsWithin).mono
          fun _ ht h => ht (Complex.ofReal_injective h))
    have hf : ∃ᶠ w in 𝓝[≠] (z.re : ℂ), u w = v w :=
      ht.frequently
        (((Complex.continuous_ofReal.tendsto z.re).eventually (ho.mem_nhds hq)).filter_mono
          nhdsWithin_le_nhds |>.mono fun t ht => he t ht).frequently
    ((hu.mono inter_subset_left).analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
      ((hv.mono inter_subset_right).analyticOnNhd ho)
      (((convex_ball (a : ℂ) r).inter (convex_ball (b : ℂ) s)).isPreconnected) hq hf hz

/-- The union of disks centered on a specified set of real times. -/
def timeDiskUnion (centers : Set ℝ) (radius : ℝ → ℝ) : Set ℂ :=
  ⋃ c : centers, ball ((c : ℝ) : ℂ) (radius c)

/-- The extension carries the local increment estimate for every disk in the family. -/
structure IsComplexExtension (d : InitialData) (y : ℝ → ℝ × ℝ)
    (centers : Set ℝ) (radius : ℝ → ℝ) (u : ℂ → ℂ × ℂ) : Prop where
  derivative (z : ℂ) (hz : z ∈ timeDiskUnion centers radius) :
    HasDerivAt u (complexField d.damping (u z)) z
  agrees (x : ℝ) (hx : (x : ℂ) ∈ timeDiskUnion centers radius) : u x = complexState (y x)
  increment (c : ℝ) (hc : c ∈ centers) (z : ℂ) (hz : z ∈ ball (c : ℂ) (radius c)) :
    ‖u z - complexState (y c)‖ ≤ 1

theorem exists_complexExtension {d : InitialData} {y : ℝ → ℝ × ℝ} (hy : IsTrajectory d y)
    (centers : Set ℝ) (radius : ℝ → ℝ)
    (hr : ∀ c ∈ centers, radius c ≤ localRadius d.damping |(y c).2|) :
    ∃ u : ℂ → ℂ × ℂ, IsComplexExtension d y centers radius u := by
  classical
  refine
    let D (c : centers) := ball ((c : ℝ) : ℂ) (radius c)
    let B (c : centers) := ball ((c : ℝ) : ℂ) (localRadius d.damping |(y c).2|)
    let hlocal (c : centers) := localComplexDisk d (y c) c |(y c).2| le_rfl
    let u (c : centers) := (hlocal c).choose
    have hsub (c : centers) : D c ⊆ B c := ball_subset_ball (hr c c.property)
    have hderiv (c : centers) (z : ℂ) (hz : z ∈ D c) :
        HasDerivAt (u c) (complexField d.damping (u c z)) z :=
      (hlocal c).choose_spec.2.1 z (hsub c hz)
    have hreal (c : centers) (x : ℝ) (hx : (x : ℂ) ∈ D c) :
        u c x = complexState (y x) :=
      localDisk_agrees hy (localRadius_pos d.damping_nonneg (abs_nonneg _))
        (hlocal c).choose_spec.1 (hlocal c).choose_spec.2.1 (hlocal c).choose_spec.2.2
        x (hsub c hx)
    have heq (a b : centers) : EqOn (u a) (u b) (D a ∩ D b) :=
      eqOn_disk_inter (fun z hz => (hderiv a z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hderiv b z hz).differentiableAt.differentiableWithinAt)
        (fun t ht => (hreal a t ht.1).trans (hreal b t ht.2).symm)
    let glued (z : ℂ) := if hz : z ∈ timeDiskUnion centers radius then
      u (mem_iUnion.mp hz).choose z else 0
    have hglued (c : centers) : EqOn glued (u c) (D c) :=
      fun z hz =>
        let hc : z ∈ timeDiskUnion centers radius := mem_iUnion.mpr ⟨c, hz⟩
        (dite_eq_left hc).trans
          (heq (mem_iUnion.mp hc).choose c ⟨(mem_iUnion.mp hc).choose_spec, hz⟩)
    ⟨glued,
      { derivative := fun z hz =>
          match mem_iUnion.mp hz with
          | ⟨c, hc⟩ =>
            ((hglued c hc).symm ▸ hderiv c z hc).congr_of_eventuallyEq
              ((hglued c).eventuallyEq_of_mem (isOpen_ball.mem_nhds hc))
        agrees := fun x hx =>
          match mem_iUnion.mp hx with
          | ⟨c, hc⟩ => (hglued c hc).trans (hreal c x hc)
        increment := fun c hc z hz =>
          have he := hglued ⟨c, hc⟩ hz
          he ▸ (hlocal ⟨c, hc⟩).choose_spec.2.2 z (hsub ⟨c, hc⟩ hz) }⟩

/-- The normalized state, in the chosen disk coordinate. -/
structure IsDiskSolution (d : InitialData) (y : ℝ → ℝ × ℝ) (chart : Chart)
    (u : ℂ → ℂ × ℂ) : Prop where
  derivative (z : ℂ) (hz : z ∈ unitDisk) :
    HasDerivAt u (deriv (chart.inverse d) z • complexField d.damping (u z)) z
  agrees (x : ℝ) (hx : x ∈ chart.domain d) :
    u (chart.coordinate d x : ℂ) = complexState (y x)
  circleBound (z : ℂ) (hz : z ∈ unitDisk) :
    ‖(u z).1 - (d.angle : ℂ)‖ ≤ chart.circleBound d ‖z‖

private theorem diskSolution_of_extension {d : InitialData} {y : ℝ → ℝ × ℝ} {chart : Chart}
    {centers : Set ℝ} {radius : ℝ → ℝ} {u : ℂ → ℂ × ℂ}
    (hu : IsComplexExtension d y centers radius u)
    (hm : MapsTo (chart.inverse d) unitDisk (timeDiskUnion centers radius))
    (hb : ∀ z ∈ unitDisk, ‖(u (chart.inverse d z)).1 - (d.angle : ℂ)‖ ≤ chart.circleBound d ‖z‖) :
    IsDiskSolution d y chart (u ∘ chart.inverse d) :=
  ⟨fun z hz => (hu.derivative _ (hm hz)).scomp z
      ((chart.inverse_differentiable d z hz).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt,
    fun x hx =>
      have he := chart.realInverse d hx
      have hh := hm (chart.coordinate_mem_unitDisk d hx)
      show u (chart.inverse d (chart.coordinate d x : ℂ)) = complexState (y x) from
        he.symm ▸ hu.agrees x (he ▸ hh),
    hb⟩

private theorem IsComplexExtension.angle_bound {d : InitialData} {y : ℝ → ℝ × ℝ}
    {centers : Set ℝ} {radius : ℝ → ℝ} {u : ℂ → ℂ × ℂ}
    (hu : IsComplexExtension d y centers radius u)
    {c : ℝ} (hc : c ∈ centers) {z : ℂ} (hz : z ∈ ball (c : ℂ) (radius c)) :
    ‖(u z).1 - (d.angle : ℂ)‖ ≤ 1 + |(y c).1 - d.angle| :=
  calc
    ‖(u z).1 - (d.angle : ℂ)‖ ≤ ‖(u z).1 - ((y c).1 : ℂ)‖ + ‖((y c).1 : ℂ) - d.angle‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 + |(y c).1 - d.angle| := add_le_add
      ((norm_fst_le (u z - complexState (y c))).trans (hu.increment c hc z hz))
      (by simp [← Complex.ofReal_sub, Real.norm_eq_abs])

private theorem radius_antitone {γ U V : ℝ} (hγ : 0 ≤ γ) (hU : 0 ≤ U) (hUV : U ≤ V) :
    localRadius γ V ≤ localRadius γ U :=
  div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos (fieldBound_pos hγ hU))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_left hUV 2) (by positivity)) zero_le_two)

private theorem forward_mem_disk (d : InitialData) {z : ℂ} (hz : z ∈ forwardDomain d) :
    z ∈ ball ((max 0 z.re : ℝ) : ℂ) (localRadius d.damping d.forwardSpeed) :=
  let c : ℝ := max 0 z.re
  have hre : |z.re - c| < d.halfWidth :=
    if h : 0 ≤ z.re then by simp [c, max_eq_right h, d.halfWidth_pos]
    else
      have hp : -d.halfWidth < z.re := hz.1
      by simp [c, max_eq_left (le_of_not_ge h), abs_of_neg (lt_of_not_ge h), neg_lt.mp hp]
  mem_ball_iff_norm.mpr
    (calc
      ‖z - (c : ℂ)‖ ≤ |(z - (c : ℂ)).re| + |(z - (c : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re - c| + |z.im| := by simp
      _ < d.halfWidth + d.halfWidth := add_lt_add hre hz.2
      _ = localRadius d.damping d.forwardSpeed :=
        show localRadius d.damping d.forwardSpeed / 2 +
          localRadius d.damping d.forwardSpeed / 2 = _ by ring)

private theorem exists_forwardSolution {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) :
    ∃ u : ℂ → ℂ × ℂ, IsDiskSolution d y .forward u ∧
      AnalyticAt ℂ (fun z => (u z).1) (-1) ∧
      ∀ z ∈ unitDisk, ‖(u z).2‖ ≤ d.forwardSpeed + 1 :=
  let R := localRadius d.damping d.forwardSpeed
  match exists_complexExtension hy (Ici 0) (fun _ => R)
      (fun _ hc => radius_antitone d.damping_nonneg (abs_nonneg _) (hy.forward_speed hc)) with
  | ⟨u, hu⟩ =>
    have hR : 0 < R := localRadius_pos d.damping_nonneg (Real.sqrt_nonneg _)
    have hδ : d.halfWidth < R := show R / 2 < R by linarith
    have hmem : Chart.forward.inverse d (-1) ∈ ball 0 R := by
      simpa only [forwardInverse_neg_one, mem_ball_zero_iff, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos d.halfWidth_pos] using hδ
    have hA : DifferentiableOn ℂ (fun z => (u z).1) (ball 0 R) :=
      fun z hz =>
        have hu' := hu.derivative z (mem_iUnion.mpr
          ⟨⟨0, le_rfl⟩, by simpa only [Complex.ofReal_zero] using hz⟩)
        (hasDerivAt_fst hu').differentiableAt.differentiableWithinAt
    have hext := (hA.analyticAt (isOpen_ball.mem_nhds hmem)).comp
      (forwardInverse_analyticAt_neg_one d)
    ⟨u ∘ Chart.forward.inverse d, diskSolution_of_extension hu
      (fun z hz => mem_iUnion.mpr
        ⟨⟨max 0 (Chart.forward.inverse d z).re, le_max_left _ _⟩,
          forward_mem_disk d (forwardInverse_maps d hz)⟩)
      (fun z hz =>
        let w := Chart.forward.inverse d z
        have h₁ := hu.angle_bound (le_max_left 0 w.re)
          (forward_mem_disk d (forwardInverse_maps d hz))
        have h₂ := hy.forward_angle (le_max_left 0 w.re)
        have h₃ := forwardInverse_re_bound d rfl (mem_unitDisk.mp hz)
        calc
          ‖(u w).1 - (d.angle : ℂ)‖ ≤ 1 + |(y (max 0 w.re)).1 - d.angle| := h₁
          _ ≤ 1 + d.forwardSpeed * (max 0 w.re) := add_le_add le_rfl h₂
          _ ≤ 1 + d.forwardSpeed *
              (Real.log (1 + 2 * baseSinh * circleRatio ‖z‖) / d.forwardRate) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃
              (show 0 ≤ d.forwardSpeed from Real.sqrt_nonneg _))
          _ = Chart.forward.circleBound d ‖z‖ :=
            show 1 + d.forwardSpeed * (_ / d.forwardRate) =
              1 + d.forwardSpeed / d.forwardRate * _ by ring), hext,
      fun z hz =>
        let w := Chart.forward.inverse d z
        let c := max 0 w.re
        have hc : 0 ≤ c := le_max_left _ _
        have hw := forward_mem_disk d (forwardInverse_maps d hz)
        have hincr := (norm_snd_le (u w - complexState (y c))).trans (hu.increment c hc w hw)
        have hspeed : ‖(complexState (y c)).2‖ ≤ d.forwardSpeed := by
          simpa only [complexState, Complex.norm_real, Real.norm_eq_abs] using hy.forward_speed hc
        calc
          ‖(u w).2‖ = ‖(u w).2 - (complexState (y c)).2 + (complexState (y c)).2‖ :=
            congrArg norm (sub_add_cancel _ _).symm
          _ ≤ ‖(u w).2 - (complexState (y c)).2‖ + ‖(complexState (y c)).2‖ :=
            norm_add_le _ _
          _ ≤ 1 + d.forwardSpeed := add_le_add hincr hspeed
          _ = _ := add_comm _ _⟩

theorem exists_forwardSolution_with_extension {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) :
    ∃ u : ℂ → ℂ × ℂ, IsDiskSolution d y .forward u ∧
      AnalyticAt ℂ (fun z => (u z).1) (-1) :=
  match exists_forwardSolution hy with
  | ⟨u, hu, hext, _⟩ => ⟨u, hu, hext⟩

theorem exists_forwardSolution_with_speed_bound {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) :
    ∃ u : ℂ → ℂ × ℂ, IsDiskSolution d y .forward u ∧
      ∀ z ∈ unitDisk, ‖(u z).2‖ ≤ d.forwardSpeed + 1 :=
  match exists_forwardSolution hy with
  | ⟨u, hu, _, hspeed⟩ => ⟨u, hu, hspeed⟩

/-- The two-sided complex-time radius along the real trajectory. -/
def bilateralRadius (d : InitialData) (x : ℝ) : ℝ :=
  localRadius d.damping |d.speed| * Real.exp (-(d.growthRate * |x|))

theorem bilateralRadius_pos (d : InitialData) (x : ℝ) : 0 < bilateralRadius d x :=
  mul_pos (localRadius_pos d.damping_nonneg (abs_nonneg _)) (Real.exp_pos _)

private def bilateralCenter (d : InitialData) (τ : ℂ) : ℝ :=
  Real.arsinh τ.re / d.growthRate

private theorem bilateral_radius_le {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) (x : ℝ) :
    bilateralRadius d x ≤ localRadius d.damping |(y x).2| :=
  let e := Real.exp (d.growthRate * |x|)
  let U := (2 + |d.speed|) * e - 2
  have hU : |(y x).2| ≤ U := by linarith [hy.speed_growth x]
  have hM : fieldBound d.damping U = fieldBound d.damping |d.speed| * e :=
    show (d.damping + 2) * (((2 + |d.speed|) * e - 2) + 2) =
        (d.damping + 2) * (|d.speed| + 2) * e by ring
  calc
    bilateralRadius d x = localRadius d.damping U := by
      simp only [bilateralRadius, localRadius, Real.exp_neg, hM, e, div_eq_mul_inv,
        mul_inv_rev, one_mul, mul_assoc, mul_comm]
    _ ≤ localRadius d.damping |(y x).2| :=
      radius_antitone d.damping_nonneg (abs_nonneg _) hU

/-- One complex extension on the union of the two-sided disks. -/
theorem exists_bilateralComplexExtension {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) :
    ∃ u : ℂ → ℂ × ℂ, IsComplexExtension d y univ (bilateralRadius d) u :=
  exists_complexExtension hy univ _ (fun x _ => bilateral_radius_le hy x)

private theorem norm_stretchedInverse_slope (d : InitialData) {τ w : ℂ}
    (hre : w.re = τ.re) (him : |w.im| < 1 / 2) :
    ‖(principalSqrt (1 + w ^ 2))⁻¹ / (d.growthRate : ℂ)‖ ≤
      4 * Real.exp (-(d.growthRate * |bilateralCenter d τ|)) / d.growthRate :=
  let c := bilateralCenter d τ
  let X := d.growthRate * |c|
  let S := ‖principalSqrt (1 + w ^ 2)‖
  have hc : d.growthRate * c = Real.arsinh τ.re := mul_div_cancel₀ _ d.growthRate_pos.ne'
  have hcs : Real.cosh (d.growthRate * c) ^ 2 = 1 + τ.re ^ 2 :=
    hc ▸ Real.cosh_arsinh τ.re ▸ Real.sq_sqrt (by positivity)
  have hs : Real.cosh (d.growthRate * c) / 2 ≤ S :=
    show Real.cosh (d.growthRate * c) / 2 ≤ ‖principalSqrt (1 + w ^ 2)‖ from
    (principalSqrt_norm (1 + w ^ 2)) ▸ Real.le_sqrt_of_sq_le
      (calc
        (Real.cosh (d.growthRate * c) / 2) ^ 2 = (1 + τ.re ^ 2) / 4 := by
          nlinarith [hcs]
        _ ≤ (1 + w ^ 2 : ℂ).re := by
          nlinarith [one_add_sq_re w, congrArg (· ^ (2 : ℕ)) hre, sq_nonneg τ.re, sq_abs w.im,
            (sq_lt_sq₀ (abs_nonneg w.im) (show 0 ≤ (1 : ℝ) / 2 by norm_num)).mpr him]
        _ ≤ ‖1 + w ^ 2‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hcosh : Real.cosh X = Real.cosh (d.growthRate * c) :=
    (Real.cosh_le_cosh.mpr (by simp [X, abs_mul, abs_of_pos d.growthRate_pos])).antisymm
      (Real.cosh_le_cosh.mpr (by simp [X, abs_mul, abs_of_pos d.growthRate_pos]))
  have hE : Real.exp X / 4 ≤ S := calc
    Real.exp X / 4 ≤ Real.cosh X / 2 :=
      Real.cosh_eq X ▸ (by linarith [Real.exp_pos (-X)])
    _ = Real.cosh (d.growthRate * c) / 2 := congrArg (· / 2) hcosh
    _ ≤ S := hs
  have hE₀ : 0 < Real.exp X / 4 := by positivity
  have hSin := (inv_le_inv₀ (hE₀.trans_le hE) hE₀).mpr hE
  calc
    ‖(principalSqrt (1 + w ^ 2))⁻¹ / (d.growthRate : ℂ)‖ = S⁻¹ / d.growthRate := by
      simp [S, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos d.growthRate_pos]
    _ ≤ (Real.exp X / 4)⁻¹ / d.growthRate :=
      div_le_div_of_nonneg_right hSin d.growthRate_pos.le
    _ = _ := by simp [X, c, Real.exp_neg, div_eq_mul_inv]

private theorem stretchedInverse_mem_disk (d : InitialData) {τ : ℂ}
    (hτ : τ ∈ stretchedDomain d) :
    stretchedInverse d τ ∈ ball (bilateralCenter d τ : ℂ)
      (bilateralRadius d (bilateralCenter d τ)) :=
  let c := bilateralCenter d τ
  let V := 4 * Real.exp (-(d.growthRate * |c|)) / d.growthRate
  let vertical : Set ℂ :=
    (Complex.reCLM : ℂ →ₗ[ℝ] ℝ) ⁻¹' {τ.re} ∩
      (Complex.imCLM : ℂ →ₗ[ℝ] ℝ) ⁻¹' Icc (-|τ.im|) |τ.im|
  have hv : Convex ℝ vertical :=
    ((convex_singleton _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  have hi : (τ.re : ℂ) ∈ vertical := by
    exact ⟨Complex.ofReal_re _, abs_le.mp (by simp [abs_nonneg τ.im])⟩
  have ht : τ ∈ vertical := ⟨rfl, abs_le.mp le_rfl⟩
  have hd (w : ℂ) (hw : w ∈ vertical) : |w.im| < 1 / 2 :=
    ((abs_le.mpr hw.2).trans_lt (show |τ.im| < d.stretchedWidth from hτ)).trans
      d.stretchedWidth_lt_half
  have h := hv.norm_image_sub_le_of_norm_hasDerivWithin_le (s := vertical)
    (fun w hw => ((hasDerivAt_complexArsinh_strip ((hd w hw).trans (by norm_num))).div_const
      (d.growthRate : ℂ)).hasDerivWithinAt)
    (fun w hw => norm_stretchedInverse_slope d hw.1 (hd w hw)) hi ht
  have hnorm : ‖τ - (τ.re : ℂ)‖ = |τ.im| :=
    calc
      ‖τ - (τ.re : ℂ)‖ = ‖(τ.im : ℂ) * Complex.I‖ :=
        congrArg norm (by linear_combination -(Complex.re_add_im τ))
      _ = _ := by simp [Real.norm_eq_abs]
  have hreal : stretchedInverse d (τ.re : ℂ) = (c : ℂ) := stretchedInverse_ofReal d τ.re
  mem_ball_iff_norm.mpr (calc
    ‖stretchedInverse d τ - (c : ℂ)‖ ≤ V * |τ.im| :=
      hreal ▸ hnorm ▸ h
    _ < V * d.stretchedWidth := mul_lt_mul_of_pos_left hτ
      (div_pos (mul_pos (by norm_num) (Real.exp_pos _)) d.growthRate_pos)
    _ = bilateralRadius d c :=
      show 4 * Real.exp (-(d.growthRate * |c|)) / d.growthRate *
          (d.growthRate * localRadius d.damping |d.speed| / 4) =
        localRadius d.damping |d.speed| * Real.exp (-(d.growthRate * |c|)) by
          field [d.growthRate_pos.ne'])

private theorem exp_center_bound (d : InitialData) (τ : ℂ) :
    Real.exp (d.growthRate * |bilateralCenter d τ|) - 1 ≤ 2 * |τ.re| :=
  let c := bilateralCenter d τ
  let X := d.growthRate * |c|
  have hc : d.growthRate * c = Real.arsinh τ.re := mul_div_cancel₀ _ d.growthRate_pos.ne'
  have hX : X = |Real.arsinh τ.re| :=
    calc
      X = |d.growthRate * c| := by simp [X, abs_mul, abs_of_pos d.growthRate_pos]
      _ = _ := congrArg abs hc
  have hS : Real.sinh X = |τ.re| :=
    calc
      Real.sinh X = Real.sinh |Real.arsinh τ.re| := congrArg Real.sinh hX
      _ = |Real.sinh (Real.arsinh τ.re)| := (Real.abs_sinh _).symm
      _ = _ := congrArg abs (Real.sinh_arsinh _)
  have he : Real.exp (-X) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg d.growthRate_pos.le (abs_nonneg _)))
  show Real.exp X - 1 ≤ 2 * |τ.re| by linarith [Real.sinh_eq X]

/-- The normalized state extended in the stretched time `τ = sinh (κ * x)`. -/
structure IsStretchedSolution (d : InitialData) (y : ℝ → ℝ × ℝ) (u : ℂ → ℂ × ℂ) : Prop where
  derivative (τ : ℂ) (hτ : τ ∈ stretchedDomain d) :
    HasDerivAt u (deriv (stretchedInverse d) τ • complexField d.damping (u τ)) τ
  agrees (x : ℝ) : u (Real.sinh (d.growthRate * x) : ℂ) = complexState (y x)
  angleBound (τ : ℂ) (hτ : τ ∈ stretchedDomain d) :
    ‖(u τ).1 - (d.angle : ℂ)‖ ≤ 1 + (2 + |d.speed|) / d.growthRate * (2 * |τ.re|)

theorem IsStretchedSolution.differentiable {d : InitialData} {y : ℝ → ℝ × ℝ}
    {u : ℂ → ℂ × ℂ} (hu : IsStretchedSolution d y u) : DifferentiableOn ℂ u (stretchedDomain d) :=
  fun τ hτ => (hu.derivative τ hτ).differentiableAt.differentiableWithinAt

/-- The bilateral continuation is holomorphic on the full strip of stretched times. -/
theorem exists_stretchedSolution {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) : ∃ u : ℂ → ℂ × ℂ, IsStretchedSolution d y u :=
  match exists_bilateralComplexExtension hy with
  | ⟨u, hu⟩ =>
    have hm : MapsTo (stretchedInverse d) (stretchedDomain d)
        (timeDiskUnion univ (bilateralRadius d)) :=
      fun τ hτ => mem_iUnion.mpr
        ⟨⟨bilateralCenter d τ, mem_univ _⟩, stretchedInverse_mem_disk d hτ⟩
    ⟨u ∘ stretchedInverse d,
      fun τ hτ => (hu.derivative _ (hm hτ)).scomp τ
        (hasDerivAt_stretchedInverse d hτ).differentiableAt.hasDerivAt,
      fun x =>
        have hτ := hm (ofReal_mem_stretchedDomain d (Real.sinh (d.growthRate * x)))
        show u (stretchedInverse d (Real.sinh (d.growthRate * x) : ℂ)) = complexState (y x) by
          rw [stretchedInverse_sinh d x] at hτ ⊢
          exact hu.agrees x hτ,
      fun τ hτ =>
        let c := bilateralCenter d τ
        let C := (2 + |d.speed|) / d.growthRate
        have hC : 0 ≤ C := div_nonneg (by positivity) d.growthRate_pos.le
        have h₁ := hu.angle_bound (mem_univ c) (stretchedInverse_mem_disk d hτ)
        have h₂ := hy.angle_growth c
        have h₃ := exp_center_bound d τ
        calc
          ‖(u (stretchedInverse d τ)).1 - (d.angle : ℂ)‖ ≤ 1 + |(y c).1 - d.angle| := h₁
          _ ≤ 1 + C * (Real.exp (d.growthRate * |c|) - 1) := add_le_add le_rfl h₂
          _ ≤ 1 + C * (2 * |τ.re|) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ hC)⟩

private theorem exists_bilateralSolution {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) : ∃ u : ℂ → ℂ × ℂ, IsDiskSolution d y .bilateral u :=
  match exists_stretchedSolution hy with
  | ⟨u, hu⟩ =>
    ⟨u ∘ stretchedTime d,
      fun z hz =>
        have hτ := stretchedTime_mem d hz
        have ht := ((stretchedTime_differentiable d) z hz).differentiableAt
          (isOpen_ball.mem_nhds hz)
        have hg := (hasDerivAt_stretchedInverse d hτ).differentiableAt
        have hd : deriv (Chart.bilateral.inverse d) z =
            deriv (stretchedInverse d) (stretchedTime d z) * deriv (stretchedTime d) z :=
          (hg.hasDerivAt.comp z ht.hasDerivAt).deriv
        ((hu.derivative _ hτ).scomp z ht.hasDerivAt).congr_deriv
          (by rw [smul_smul, hd, mul_comm, Function.comp_apply]),
      fun x _ => show u (stretchedTime d (Chart.bilateral.coordinate d x : ℂ)) = _ by
        rw [stretchedTime_coordinate]
        exact hu.agrees x,
      fun z hz =>
        let τ := stretchedTime d z
        let C := (2 + |d.speed|) / d.growthRate
        have hC : 0 ≤ C := div_nonneg (by positivity) d.growthRate_pos.le
        have hre := stretchedTime_re_bound d rfl (mem_unitDisk.mp hz)
        calc
          ‖(u τ).1 - (d.angle : ℂ)‖ ≤ 1 + C * (2 * |τ.re|) :=
            hu.angleBound τ (stretchedTime_mem d hz)
          _ ≤ 1 + C * (2 * (d.stretchedScale / 2 * Real.log (circleRatio ‖z‖))) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hre zero_le_two) hC)
          _ = Chart.bilateral.circleBound d ‖z‖ :=
            show 1 + ((2 + |d.speed|) / d.growthRate) *
                (2 * (d.stretchedScale / 2 * Real.log (circleRatio ‖z‖))) =
              1 + (2 + |d.speed|) * d.stretchedScale / d.growthRate *
                Real.log (circleRatio ‖z‖) by ring⟩

theorem exists_diskSolution {d : InitialData} {y : ℝ → ℝ × ℝ} (hy : IsTrajectory d y)
    (chart : Chart) : ∃ u : ℂ → ℂ × ℂ, IsDiskSolution d y chart u :=
  match chart with
  | .forward =>
    match exists_forwardSolution_with_extension hy with
    | ⟨u, hu, _⟩ => ⟨u, hu⟩
  | .bilateral => exists_bilateralSolution hy

end Mechanics.ExactSeries
