module

public import Mechanics.ExactSeries.Series

/-!
# The disk boundary

The distance between real trajectories cannot decrease faster than the reverse
Grönwall bound. A holomorphic extension across a compressed endpoint would violate it
for a nonconstant trajectory.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology NNReal ENNReal

namespace Mechanics.ExactSeries

/-- An analytic germ at a boundary point agreeing with the function inside the unit disk. -/
def HolomorphicExtensionAt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g =ᶠ[𝓝[unitDisk] z₀] f

private theorem initial_dist_le_scaled {F : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {v w : ℝ → ℝ × ℝ}
    (hv : ∀ t, HasDerivAt v (F (v t)) t) (hw : ∀ t, HasDerivAt w (F (w t)) t)
    {x : ℝ} (hx : 0 ≤ x) :
    dist (v 0) (w 0) ≤ Real.exp ((K : ℝ) * x) * dist (v x) (w x) :=
  let r (t : ℝ) := x - t
  have hr (t : ℝ) : HasDerivAt r (-1) t := (hasDerivAt_id t).const_sub x
  have hV (t : ℝ) : HasDerivAt (v ∘ r) (-F (v (r t))) t :=
    ((hv (r t)).scomp t (hr t)).congr_deriv (by simp)
  have hW (t : ℝ) : HasDerivAt (w ∘ r) (-F (w (r t))) t :=
    ((hw (r t)).scomp t (hr t)).congr_deriv (by simp)
  have hl : LipschitzWith K (fun a => -F a) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      simpa only [dist_neg_neg] using hF.dist_le_mul a b
  have hd := dist_le_of_trajectories_ODE (v := fun _ a => -F a)
    (fun _ => hl) (HasDerivAt.continuousOn fun t _ => hV t)
    (fun t _ => (hV t).hasDerivWithinAt) (HasDerivAt.continuousOn fun t _ => hW t)
    (fun t _ => (hW t).hasDerivWithinAt) le_rfl x ⟨hx, le_rfl⟩
  by simpa only [Function.comp_def, r, sub_self, sub_zero, mul_comm] using hd

private theorem complexState_dist (a b : ℝ × ℝ) :
    dist (complexState a) (complexState b) = dist a b :=
  by simp [complexState, Prod.dist_eq, Complex.isometry_ofReal.dist_eq]

private theorem constant_of_fast_convergence {F : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {v : ℝ → ℝ × ℝ}
    (hv : ∀ t, HasDerivAt v (F (v t)) t) (b : ℂ × ℂ)
    (h : Tendsto (fun x => Real.exp ((K : ℝ) * x) * dist (complexState (v x)) b) atTop (𝓝 0)) :
    ∀ t, v t = v 0 :=
  fun t =>
    have hshift := h.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
    have eq_mul (x : ℝ) :
        Real.exp (-((K : ℝ) * t)) *
            (Real.exp ((K : ℝ) * (x + t)) * dist (complexState (v (x + t))) b) =
          Real.exp ((K : ℝ) * x) * dist (complexState (v (x + t))) b :=
      calc
        _ = Real.exp (-((K : ℝ) * t) + (K : ℝ) * (x + t)) *
            dist (complexState (v (x + t))) b := by rw [Real.exp_add, mul_assoc]
        _ = _ := congrArg (fun s => Real.exp s * dist (complexState (v (x + t))) b) (by ring)
    have h₁ : Tendsto
        (fun x => Real.exp ((K : ℝ) * x) * dist (complexState (v (x + t))) b) atTop (𝓝 0) :=
      by simpa only [mul_zero] using (hshift.const_mul (Real.exp (-((K : ℝ) * t)))).congr eq_mul
    have hw (s : ℝ) : HasDerivAt (fun x => v (x + t)) (F (v (s + t))) s :=
      ((hv (s + t)).scomp s ((hasDerivAt_id s).add_const t)).congr_deriv (by simp)
    have hd : dist (v t) (v 0) ≤ 0 := ge_of_tendsto
      (by simpa only [zero_add] using h₁.add h)
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx =>
        calc
          dist (v t) (v 0) = dist (v (0 + t)) (v 0) := by rw [zero_add]
          _ ≤ Real.exp ((K : ℝ) * x) * dist (v (x + t)) (v x) :=
            initial_dist_le_scaled hF hw hv hx
          _ = Real.exp ((K : ℝ) * x) *
              dist (complexState (v (x + t))) (complexState (v x)) := by rw [complexState_dist]
          _ ≤ Real.exp ((K : ℝ) * x) * dist (complexState (v (x + t))) b +
              Real.exp ((K : ℝ) * x) * dist (complexState (v x)) b := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (dist_triangle_right _ _ _) (Real.exp_pos _).le)
    dist_le_zero.mp hd

private theorem noExtensionAt_of_endpoint_decay {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) (hy : IsTrajectory d y)
    (hnc : ¬ ∀ t, y t = y 0) {σ : ℝ} (hσ : |σ| = 1)
    (hdom : ∀ᶠ x : ℝ in atTop, σ * x ∈ chart.domain d)
    (hdecay : Tendsto (fun x : ℝ =>
      let z := (chart.coordinate d (σ * x) : ℂ)
      Real.exp (d.growthRate * x) * (‖z - (σ : ℂ)‖ + ‖(deriv (chart.inverse d) z)⁻¹‖))
      atTop (𝓝 0)) :
    ¬ HolomorphicExtensionAt (fun z => (u z).1) (σ : ℂ) :=
  fun ⟨G, hG, hagree⟩ =>
    let e : ℂ := σ
    let z (x : ℝ) := (chart.coordinate d (σ * x) : ℂ)
    let A (w : ℂ) := (u w).1
    let C := ‖deriv G e‖ + 1
    have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
    have hnear : ∀ᶠ w in 𝓝 e, ‖deriv G w‖ < C :=
      (tendsto_order.mp hG.deriv.continuousAt.norm).2 _ (lt_add_one _)
    have hEq : ∀ᶠ w in 𝓝 e, w ∈ unitDisk → G w = A w :=
      eventually_nhdsWithin_iff.mp hagree
    match eventually_nhds_iff_ball.mp (hG.eventually_analyticAt.and (hnear.and hEq)) with
    | ⟨R, hR₀, hR⟩ =>
      have hLip (w : ℂ) (hw : w ∈ ball e R) : ‖G w - G e‖ ≤ C * ‖w - e‖ :=
        (convex_ball e R).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun v hv => (hR v hv).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
          (fun v hv => (hR v hv).2.1.le) (mem_ball_self hR₀) hw
      have hcoord : Tendsto z atTop (𝓝 e) :=
        tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ => dist_nonneg)
          ((eventually_ge_atTop (0 : ℝ)).mono fun x hx =>
            have hExp : 1 ≤ Real.exp (d.growthRate * x) :=
              Real.exp_zero.symm ▸ Real.exp_le_exp.mpr (mul_nonneg d.growthRate_pos.le hx)
            calc
              dist (z x) e = ‖z x - e‖ := dist_eq_norm _ _
              _ ≤ ‖z x - e‖ + ‖(deriv (chart.inverse d) (z x))⁻¹‖ :=
                le_add_of_nonneg_right (norm_nonneg _)
              _ ≤ Real.exp (d.growthRate * x) *
                  (‖z x - e‖ + ‖(deriv (chart.inverse d) (z x))⁻¹‖) :=
                le_mul_of_one_le_left (by positivity) hExp)
          hdecay)
      let v (x : ℝ) := y (σ * x)
      let B : ℂ × ℂ := (G e, 0)
      have hpoint : ∀ᶠ x : ℝ in atTop,
          dist (complexState (v x)) B ≤ C *
            (‖z x - e‖ + ‖(deriv (chart.inverse d) (z x))⁻¹‖) :=
        ((hcoord.eventually (ball_mem_nhds e hR₀)).and hdom).mono fun x hx =>
          have hw : z x ∈ unitDisk := chart.coordinate_mem_unitDisk d hx.2
          have hball : z x ∈ ball e R := hx.1
          have he : u (z x) = complexState (v x) := hu.agrees (σ * x) hx.2
          have hlocal : G =ᶠ[𝓝 (z x)] A :=
            (show EqOn G A (ball e R ∩ unitDisk) from fun w hw' =>
              (hR w hw'.1).2.2 hw'.2).eventuallyEq_of_mem
                ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hball, hw⟩)
          have hderivA : HasDerivAt A
              (deriv (chart.inverse d) (z x) * ((v x).2 : ℂ)) (z x) := by
            simpa only [A, Prod.smul_fst, smul_eq_mul, complexField, he, complexState] using!
              hasDerivAt_fst (hu.derivative _ hw)
          have hderivG := (hderivA.congr_of_eventuallyEq hlocal).deriv
          have hvel : ((v x).2 : ℂ) = (deriv (chart.inverse d) (z x))⁻¹ * deriv G (z x) :=
            hderivG.symm ▸ (inv_mul_cancel_left₀ (chart.inverse_deriv_ne_zero d hw) _).symm
          have hangle : ((v x).1 : ℂ) = G (z x) :=
            (congrArg Prod.fst he).symm.trans ((hR _ hball).2.2 hw).symm
          have h₁ : ‖((v x).1 : ℂ) - G e‖ ≤ C * ‖z x - e‖ := hangle ▸ hLip _ hball
          have h₂ : ‖((v x).2 : ℂ)‖ ≤ C * ‖(deriv (chart.inverse d) (z x))⁻¹‖ :=
            calc
              _ = ‖(deriv (chart.inverse d) (z x))⁻¹‖ * ‖deriv G (z x)‖ :=
                (congrArg norm hvel).trans (Complex.norm_mul _ _)
              _ ≤ _ := mul_comm C _ ▸
                mul_le_mul_of_nonneg_left (hR _ hball).2.1.le (norm_nonneg _)
          calc
            dist (complexState (v x)) B = max ‖((v x).1 : ℂ) - G e‖ ‖((v x).2 : ℂ)‖ := by
              simp [B, complexState, dist_eq_norm]
            _ ≤ C * ‖z x - e‖ + C * ‖(deriv (chart.inverse d) (z x))⁻¹‖ :=
              max_le (h₁.trans (le_add_of_nonneg_right (by positivity)))
                (h₂.trans (le_add_of_nonneg_left (by positivity)))
            _ = _ := (mul_add _ _ _).symm
      have hfast : Tendsto (fun x => Real.exp (d.growthRate * x) *
          dist (complexState (v x)) B) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le dist_nonneg)
          (hpoint.mono fun x hx => by
            simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
          (by simpa only [mul_zero] using hdecay.const_mul C)
      let F (w : ℝ × ℝ) := σ • realField d.damping w
      have hF : LipschitzWith (Real.toNNReal d.growthRate) F :=
        lipschitzWith_iff_norm_sub_le.mpr fun a b => by
          simpa only [F, ← smul_sub, norm_smul, Real.norm_eq_abs, hσ, one_mul] using
            (lipschitzWith_iff_norm_sub_le.mp (realField_lipschitz d)) a b
      have hv (x : ℝ) : HasDerivAt v (F (v x)) x :=
        ((hy.hasDeriv (σ * x)).scomp x ((hasDerivAt_id x).const_mul σ)).congr_deriv (by
          simp only [F, v, mul_one])
      have hconst := constant_of_fast_convergence hF hv B (by
        simpa only [Real.coe_toNNReal _ d.growthRate_pos.le] using! hfast)
      have hσ₀ : σ ≠ 0 := abs_pos.mp (hσ.symm ▸ one_pos)
      hnc (fun t =>
        have ht := hconst (t / σ)
        show y t = y 0 by
          simpa only [v, mul_zero, mul_div_cancel₀ _ hσ₀] using ht)

private theorem scaled_exp_decay {f : ℝ → ℝ} {K c M : ℝ} (hc : K < c)
    (hf₀ : ∀ x, 0 ≤ f x) (hf : ∀ᶠ x : ℝ in atTop, f x ≤ M * Real.exp (-(c * x))) :
    Tendsto (fun x => Real.exp (K * x) * f x) atTop (𝓝 0) :=
  have he : Tendsto (fun x => Real.exp (-((c - K) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hc))
  have hM : Tendsto (fun x => M * Real.exp (-((c - K) * x))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using he.const_mul M
  squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (hf₀ x))
    (hf.mono fun x hx =>
      calc
        Real.exp (K * x) * f x ≤ Real.exp (K * x) * (M * Real.exp (-(c * x))) :=
          mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
        _ = M * Real.exp (K * x + -(c * x)) := by rw [Real.exp_add, mul_left_comm]
        _ = _ := congrArg (fun a => M * Real.exp a) (by ring)) hM

private theorem forward_endpoint_bounds (d : InitialData) {x : ℝ} (hx : 0 ≤ x) :
    let z := (Chart.forward.coordinate d x : ℂ)
    ‖z - 1‖ ≤ 4 * baseSinh * Real.exp (-(d.forwardRate * x)) ∧
      ‖(deriv (Chart.forward.inverse d) z)⁻¹‖ ≤ d.forwardRate * ‖z - 1‖ :=
  let z := Chart.forward.coordinate d x
  let g := 1 - z
  let k := d.forwardRate
  let u := k * (x + d.halfWidth)
  let W := Real.sinh u + baseSinh
  have hd := Chart.forward.nonneg_subset_domain d hx
  have hz : z < 1 := ((Chart.forward.coordinate_bijOn d).mapsTo hd).2
  have hg : 0 < g := sub_pos.mpr hz
  have hu : 0 ≤ u := mul_nonneg d.forwardRate_pos.le (add_nonneg hx d.halfWidth_pos.le)
  have hExp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hgap : g = 2 * baseSinh / W := forwardCoordinate_gap d hd
  have hg_norm : ‖(z : ℂ) - 1‖ = g := by
    simp [g, ← Complex.ofReal_one, ← Complex.ofReal_sub, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hz)]
  have hW : Real.exp u / 2 ≤ W :=
    show Real.exp u / 2 ≤ Real.sinh u + baseSinh by
      linarith [Real.sinh_eq u, baseSinh_one_le]
  have hCos : Real.cosh u ≤ W :=
    show Real.cosh u ≤ Real.sinh u + baseSinh by
      linarith [Real.cosh_sub_sinh u, baseSinh_one_le]
  have hMul : g * Real.cosh u ≤ 2 * baseSinh :=
    calc
      _ ≤ g * W := mul_le_mul_of_nonneg_left hCos hg.le
      _ = _ := hgap ▸ div_mul_cancel₀ _ ((half_pos (Real.exp_pos u)).trans_le hW).ne'
  have hK : 0 ≤ k := d.forwardRate_pos.le
  have hD : 0 ≤ k * g ^ 2 * Real.cosh u / (2 * baseSinh) :=
    div_nonneg (mul_nonneg (mul_nonneg hK (sq_nonneg _)) (Real.cosh_pos _).le)
      (mul_nonneg zero_le_two baseSinh_pos.le)
  have hNorm :
      ‖(deriv (Chart.forward.inverse d) (z : ℂ))⁻¹‖ =
        k * g ^ 2 * Real.cosh u / (2 * baseSinh) :=
    have he : (deriv (Chart.forward.inverse d) (z : ℂ))⁻¹ =
        ((k * g ^ 2 * Real.cosh u / (2 * baseSinh) : ℝ) : ℂ) :=
      forwardInverse_reciprocal_deriv d hd
    by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD] using congrArg norm he
  ⟨calc
    ‖(z : ℂ) - 1‖ = g := hg_norm
    _ = 2 * baseSinh / W := hgap
    _ ≤ 2 * baseSinh / (Real.exp u / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two baseSinh_pos.le)
        (half_pos (Real.exp_pos u)) hW
    _ = 4 * baseSinh * Real.exp (-u) := by
      rw [Real.exp_neg]
      field [(Real.exp_pos u).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right d.halfWidth_pos.le) hK)))
      (mul_nonneg (by norm_num) baseSinh_pos.le),
   calc
     ‖(deriv (Chart.forward.inverse d) (z : ℂ))⁻¹‖ =
         k * g ^ 2 * Real.cosh u / (2 * baseSinh) := hNorm
     _ = (k * g) * (g * Real.cosh u) / (2 * baseSinh) := by ring
     _ ≤ (k * g) * (2 * baseSinh) / (2 * baseSinh) := div_le_div_of_nonneg_right
       (mul_le_mul_of_nonneg_left hMul (mul_nonneg hK hg.le))
       (mul_nonneg zero_le_two baseSinh_pos.le)
     _ = k * g := mul_div_cancel_right₀ _ (mul_pos two_pos baseSinh_pos).ne'
     _ = _ := congrArg (k * ·) hg_norm.symm⟩

private theorem forward_endpoint_decay (d : InitialData) :
    Tendsto (fun x : ℝ =>
      let z := (Chart.forward.coordinate d x : ℂ)
      Real.exp (d.growthRate * x) * (‖z - 1‖ + ‖(deriv (Chart.forward.inverse d) z)⁻¹‖))
      atTop (𝓝 0) :=
  let z (x : ℝ) := (Chart.forward.coordinate d x : ℂ)
  let g (x : ℝ) := ‖z x - 1‖
  let h (x : ℝ) := ‖(deriv (Chart.forward.inverse d) (z x))⁻¹‖
  have hg : Tendsto (fun x => Real.exp (d.growthRate * x) * g x) atTop (𝓝 0) :=
    scaled_exp_decay d.growthRate_lt_forwardRate (fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun x hx => (forward_endpoint_bounds d hx).1)
  have hh : Tendsto (fun x => Real.exp (d.growthRate * x) * h x) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      ((eventually_ge_atTop 0).mono fun x hx => by
        simpa only [mul_left_comm] using
          mul_le_mul_of_nonneg_left (forward_endpoint_bounds d hx).2 (Real.exp_pos _).le)
      (by simpa only [mul_zero, mul_left_comm, g, z] using hg.const_mul d.forwardRate)
  by simpa only [← mul_add, zero_add] using hg.add hh

private theorem bilateral_endpoint_rate (d : InitialData) :
    2 * d.growthRate < 2 * d.growthRate / d.stretchedScale :=
  (lt_div_iff₀ d.stretchedScale_pos).2 (by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left d.stretchedScale_lt_one (mul_pos two_pos d.growthRate_pos))

private theorem bilateral_endpoint_bounds (d : InitialData) {x : ℝ} (hx : 0 ≤ x) :
    let z := (Chart.bilateral.coordinate d x : ℂ)
    let rate := 2 * d.growthRate / d.stretchedScale
    ‖z - 1‖ ≤ 2 * Real.exp (-(rate * x)) ∧
      ‖(deriv (Chart.bilateral.inverse d) z)⁻¹‖ ≤
        (4 * d.growthRate / d.stretchedScale) * Real.exp (-((rate - d.growthRate) * x)) :=
  let z := Chart.bilateral.coordinate d x
  let g := 1 - z
  let k := d.growthRate
  let L := d.stretchedScale
  let u := k * x
  let rate := 2 * k / L
  have hu : 0 ≤ u := mul_nonneg d.growthRate_pos.le hx
  have hz : z ∈ Ioo (-1) 1 := (Chart.bilateral.coordinate_bijOn d).mapsTo (mem_univ _)
  have hg : 0 ≤ g := sub_nonneg.mpr hz.2.le
  have hgap : g = 2 / (1 + Real.exp (2 * (Real.sinh u / L))) := bilateralCoordinate_gap d x
  have hg_norm : ‖(z : ℂ) - 1‖ = g := by
    simp [g, ← Complex.ofReal_one, ← Complex.ofReal_sub, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hz.2)]
  have hrate : rate * x ≤ 2 * (Real.sinh u / L) :=
    calc
      rate * x = 2 * (u / L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.self_le_sinh_iff.mpr hu) d.stretchedScale_pos.le)
        zero_le_two
  have hG : g ≤ 2 * Real.exp (-(rate * x)) :=
    calc
      g = 2 / (1 + Real.exp (2 * (Real.sinh u / L))) := hgap
      _ ≤ 2 / Real.exp (rate * x) :=
        div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _)
          ((Real.exp_le_exp.mpr hrate).trans (le_add_of_nonneg_left zero_le_one))
      _ = _ := by rw [Real.exp_neg, div_eq_mul_inv]
  have hCos : Real.cosh u ≤ Real.exp u :=
    (Real.cosh_add_sinh u).symm ▸ le_add_of_nonneg_right (Real.sinh_nonneg_iff.mpr hu)
  have hquad : 1 - z ^ 2 = g * (1 + z) := show 1 - z ^ 2 = (1 - z) * (1 + z) by ring
  have hquad₀ : 0 ≤ 1 - z ^ 2 := hquad ▸ mul_nonneg hg (by linarith [hz.1])
  have hquad₁ : 1 - z ^ 2 ≤ 2 * g := hquad ▸
    ((mul_le_mul_of_nonneg_left (show 1 + z ≤ 2 by linarith [hz.2]) hg).trans_eq (mul_comm g 2))
  have hD : 0 ≤ k * (1 - z ^ 2) * Real.cosh u / L :=
    div_nonneg (mul_nonneg (mul_nonneg d.growthRate_pos.le hquad₀) (Real.cosh_pos _).le)
      d.stretchedScale_pos.le
  have hNorm : ‖(deriv (Chart.bilateral.inverse d) (z : ℂ))⁻¹‖ =
      k * (1 - z ^ 2) * Real.cosh u / L :=
    have he : (deriv (Chart.bilateral.inverse d) (z : ℂ))⁻¹ =
        ((k * (1 - z ^ 2) * Real.cosh u / L : ℝ) : ℂ) :=
      bilateralInverse_reciprocal_deriv d x
    by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD] using congrArg norm he
  ⟨hg_norm.symm ▸ hG, calc
    _ = k * (1 - z ^ 2) * Real.cosh u / L := hNorm
    _ ≤ k * (2 * g) * Real.exp u / L :=
      div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hquad₁ d.growthRate_pos.le) hCos
        (Real.cosh_pos _).le (mul_nonneg d.growthRate_pos.le (mul_nonneg zero_le_two hg)))
        d.stretchedScale_pos.le
    _ = (2 * k / L) * g * Real.exp u := by ring
    _ ≤ (2 * k / L) * (2 * Real.exp (-(rate * x))) * Real.exp u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG
          (div_nonneg (mul_nonneg zero_le_two d.growthRate_pos.le) d.stretchedScale_pos.le))
        (Real.exp_pos _).le
    _ = (4 * k / L) * (Real.exp (-(rate * x)) * Real.exp u) := by ring
    _ = _ := by
      rw [← Real.exp_add, show -(rate * x) + u = -((rate - k) * x) from
        (show -(rate * x) + k * x = -((rate - k) * x) by ring)]⟩

private theorem bilateral_endpoint_decay (d : InitialData) :
    Tendsto (fun x : ℝ =>
      let z := (Chart.bilateral.coordinate d x : ℂ)
      Real.exp (d.growthRate * x) * (‖z - 1‖ + ‖(deriv (Chart.bilateral.inverse d) z)⁻¹‖))
      atTop (𝓝 0) :=
  let z (x : ℝ) := (Chart.bilateral.coordinate d x : ℂ)
  let g (x : ℝ) := ‖z x - 1‖
  let h (x : ℝ) := ‖(deriv (Chart.bilateral.inverse d) (z x))⁻¹‖
  have hr := bilateral_endpoint_rate d
  have hk := d.growthRate_pos
  have hg : Tendsto (fun x => Real.exp (d.growthRate * x) * g x) atTop (𝓝 0) :=
    scaled_exp_decay (show d.growthRate < 2 * d.growthRate / d.stretchedScale by linarith)
      (fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun _ hx => (bilateral_endpoint_bounds d hx).1)
  have hh : Tendsto (fun x => Real.exp (d.growthRate * x) * h x) atTop (𝓝 0) :=
    scaled_exp_decay (show d.growthRate < 2 * d.growthRate / d.stretchedScale - d.growthRate by
      linarith) (fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun _ hx => (bilateral_endpoint_bounds d hx).2)
  by simpa only [← mul_add, zero_add] using hg.add hh

private theorem bilateral_endpoint_decay_neg (d : InitialData) :
    Tendsto (fun x : ℝ =>
      let z := (Chart.bilateral.coordinate d (-x) : ℂ)
      Real.exp (d.growthRate * x) * (‖z - (-1)‖ + ‖(deriv (Chart.bilateral.inverse d) z)⁻¹‖))
      atTop (𝓝 0) :=
  (bilateral_endpoint_decay d).congr fun x =>
    have hg : ‖(Chart.bilateral.coordinate d (-x) : ℂ) - (-1)‖ =
        ‖(Chart.bilateral.coordinate d x : ℂ) - 1‖ := by
      rw [bilateralCoordinate_neg, Complex.ofReal_neg, ← neg_sub', norm_neg]
    have hd : (deriv (Chart.bilateral.inverse d) (Chart.bilateral.coordinate d (-x) : ℂ))⁻¹ =
        (deriv (Chart.bilateral.inverse d) (Chart.bilateral.coordinate d x : ℂ))⁻¹ := by
      rw [bilateralInverse_reciprocal_deriv d (-x), bilateralInverse_reciprocal_deriv d x,
        bilateralCoordinate_neg, neg_sq, mul_neg, Real.cosh_neg]
    by simp only [hg, hd]

theorem IsDiskSolution.noExtensionAt_one {d : InitialData} {y : ℝ → ℝ × ℝ} {chart : Chart}
    {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) (hy : IsTrajectory d y)
    (hnc : ¬ ∀ t, y t = y 0) : ¬ HolomorphicExtensionAt (fun z => (u z).1) 1 :=
  have hdec : Tendsto (fun x : ℝ =>
      let z := (chart.coordinate d x : ℂ)
      Real.exp (d.growthRate * x) * (‖z - 1‖ + ‖(deriv (chart.inverse d) z)⁻¹‖))
      atTop (𝓝 0) :=
    match chart with
    | .forward => forward_endpoint_decay d
    | .bilateral => bilateral_endpoint_decay d
  by simpa only [Complex.ofReal_one] using
    noExtensionAt_of_endpoint_decay hu hy hnc (σ := 1) abs_one
      (by simpa only [one_mul] using
        (eventually_ge_atTop (0 : ℝ)).mono fun _ hx => chart.nonneg_subset_domain d hx)
      (by simpa only [one_mul, Complex.ofReal_one] using hdec)

theorem IsDiskSolution.noExtensionAt_neg_one {d : InitialData} {y : ℝ → ℝ × ℝ}
    {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y .bilateral u) (hy : IsTrajectory d y)
    (hnc : ¬ ∀ t, y t = y 0) : ¬ HolomorphicExtensionAt (fun z => (u z).1) (-1) :=
  by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    noExtensionAt_of_endpoint_decay hu hy hnc (σ := -1) (by norm_num)
      (Eventually.of_forall fun _ => mem_univ _)
      (by simpa only [neg_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_one] using
        bilateral_endpoint_decay_neg d)

theorem IsDiskSolution.angle_eqOn {d : InitialData} {y : ℝ → ℝ × ℝ} {chart : Chart}
    {u v : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) (hv : IsDiskSolution d y chart v)
    (hy : IsTrajectory d y) :
    EqOn (fun z => (u z).1) (fun z => (v z).1) unitDisk :=
  have he : taylorCoeff (fun z => (u z).1) = taylorCoeff (fun z => (v z).1) :=
    congrArg Coefficients.angle ((hu.recurrence hy).unique (hv.recurrence hy))
  fun _ hz =>
    (taylor_hasSum hu.angle_differentiable hz).tsum_eq.symm.trans
      (he.symm ▸ (taylor_hasSum hv.angle_differentiable hz).tsum_eq)

theorem IsDiskSolution.extendsAt_neg_one {d : InitialData} {y : ℝ → ℝ × ℝ}
    {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y .forward u) (hy : IsTrajectory d y) :
    HolomorphicExtensionAt (fun z => (u z).1) (-1) :=
  match exists_forwardSolution_with_extension hy with
  | ⟨v, hv, ha⟩ =>
    ⟨fun z => (v z).1, ha,
      (show ∀ᶠ z in 𝓝[unitDisk] (-1 : ℂ), z ∈ unitDisk from self_mem_nhdsWithin).mono
        (fun _ hz => hv.angle_eqOn hu hy hz)⟩

/-- The Taylor radius is exactly one for every nonconstant real trajectory. -/
theorem IsDiskSolution.taylor_radius_one {d : InitialData} {y : ℝ → ℝ × ℝ} {chart : Chart}
    {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) (hy : IsTrajectory d y)
    (hnc : ¬ ∀ t, y t = y 0) :
    (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff (fun z => (u z).1))).radius = 1 :=
  let A (z : ℂ) := (u z).1
  let p := FormalMultilinearSeries.ofScalars ℂ (taylorCoeff A)
  have hf : HasFPowerSeriesOnBall A p 0 1 := hasTaylorOnDisk hu.angle_differentiable
  have hsum : EqOn p.sum A unitDisk := fun z hz =>
    have he : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by
      simpa only [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] using!
        (show z ∈ ball (0 : ℂ) 1 from hz)
    (hf.hasSum he).tsum_eq.trans (congrArg A (zero_add z))
  le_antisymm (le_of_not_gt fun h =>
    have ha : AnalyticAt ℂ p.sum 1 :=
      p.analyticOnNhd 1 (mem_eball_zero_iff.mpr (by simpa only [eNorm_one] using h))
    hu.noExtensionAt_one hy hnc
      ⟨p.sum, ha, (show ∀ᶠ z in 𝓝[unitDisk] (1 : ℂ), z ∈ unitDisk from
        self_mem_nhdsWithin).mono (fun _ hz => hsum hz)⟩) hf.r_le

def truncationError (f : ℂ → ℂ) (z : ℂ) (N : ℕ) : ℂ :=
  f z - truncation (taylorCoeff f) N z

private theorem truncationError_sub_succ (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    truncationError f z n - truncationError f z (n + 1) =
      taylorCoeff f (n + 1) * z ^ (n + 1) :=
  calc
    _ = truncationError f z n -
        (f z - (truncation (taylorCoeff f) n z + taylorCoeff f (n + 1) * z ^ (n + 1))) :=
      congrArg (fun P : ℂ => truncationError f z n - (f z - P))
        (Finset.sum_range_succ (fun j => taylorCoeff f j * z ^ j) (n + 1))
    _ = _ :=
      show (f z - truncation (taylorCoeff f) n z) -
        (f z - (truncation (taylorCoeff f) n z + taylorCoeff f (n + 1) * z ^ (n + 1))) = _ by
        abel

private theorem pow_nat_rpow_inv {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) :
    (s ^ n) ^ ((n : ℝ)⁻¹) = s :=
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  by rw [← Real.rpow_natCast, ← Real.rpow_mul hs, mul_inv_cancel₀ hn', Real.rpow_one]

private theorem root_error_le_eventually {d : InitialData} {y : ℝ → ℝ × ℝ} {chart : Chart}
    {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) {z : ℂ} (hz : ‖z‖ < 1)
    {s : ℝ} (hs : ‖z‖ < s) :
    ∀ᶠ n : ℕ in atTop, ‖truncationError (fun w => (u w).1) z n‖ ^ ((n : ℝ)⁻¹) ≤ s :=
  let r := ‖z‖
  let A (w : ℂ) := (u w).1
  have hs₀ : 0 < s := (norm_nonneg z).trans_lt hs
  let m := max r (r / s)
  have hm : m < 1 := max_lt hz ((div_lt_one hs₀).mpr hs)
  let ρ := (1 + m) / 2
  have hρ : m < ρ ∧ ρ < 1 := midpoint_radius hm
  have hrρ : r < ρ := (le_max_left _ _).trans_lt hρ.1
  have hρ₀ : 0 < ρ := (norm_nonneg z).trans_lt hrρ
  let q := r / ρ
  have hq₀ : 0 ≤ q := div_nonneg (norm_nonneg _) hρ₀.le
  have hq : q < s :=
    (div_lt_iff₀ hρ₀).mpr (mul_comm ρ s ▸
      (div_lt_iff₀ hs₀).mp ((le_max_right _ _).trans_lt hρ.1))
  let H := chart.circleBound d ρ
  have hB (w : ℂ) (hw : w ∈ sphere 0 ρ) : ‖A w - (d.angle : ℂ)‖ ≤ H :=
    have hn := mem_sphere_zero_iff_norm.mp hw
    show ‖A w - (d.angle : ℂ)‖ ≤ chart.circleBound d ρ from
      hn ▸ hu.circleBound w (mem_unitDisk.mpr (hn.symm ▸ hρ.2))
  let C := H * q / (1 - q)
  have hE (n : ℕ) : ‖truncationError A z n‖ ≤ C * q ^ n :=
    calc
      ‖truncationError A z n‖ ≤ tailBound H ρ r n :=
        taylor_tail hu.angle_differentiable hρ.2 hB hrρ n
      _ = _ := show H * q ^ (n + 1) / (1 - q) = (H * q / (1 - q)) * q ^ n by
        simp [pow_succ, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hratio : |q / s| < 1 :=
    (abs_of_nonneg (div_nonneg hq₀ hs₀.le)).trans_lt ((div_lt_one hs₀).mpr hq)
  have hlim : Tendsto (fun n : ℕ => C * (q / s) ^ n) atTop (𝓝 0) :=
    by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio).const_mul C
  have he : ∀ᶠ n : ℕ in atTop, C * (q / s) ^ n < 1 :=
    (tendsto_order.mp hlim).2 1 zero_lt_one
  (he.and (eventually_gt_atTop (0 : ℕ))).mono fun n hn =>
    have heq : (C * q ^ n) / s ^ n = C * (q / s) ^ n :=
      (mul_div_assoc _ _ _).trans (congrArg (C * ·) (div_pow q s n).symm)
    have hpow : C * q ^ n ≤ s ^ n :=
      ((div_lt_iff₀ (pow_pos hs₀ n)).mp (heq.trans_lt hn.1)).le.trans_eq (one_mul _)
    ((Real.rpow_le_rpow (norm_nonneg _) ((hE n).trans hpow)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (pow_nat_rpow_inv hs₀.le hn.2))

private theorem radius_ge_of_error_bound {f : ℂ → ℂ} {z : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ n : ℕ in atTop, ‖truncationError f z n‖ ≤ s ^ n) :
    (Real.toNNReal (‖z‖ / s) : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)).radius :=
  let p := FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)
  let R := Real.toNNReal (‖z‖ / s)
  have hR : (R : ℝ) = ‖z‖ / s := Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) hs.le)
  have hcoeff : ∀ᶠ n : ℕ in atTop, ‖p (n + 1)‖ * (R : ℝ) ^ (n + 1) ≤ (1 + s) / s :=
    (h.and ((tendsto_add_atTop_nat 1).eventually h)).mono fun n hn =>
      have hmul : ‖taylorCoeff f (n + 1)‖ * ‖z‖ ^ (n + 1) ≤ s ^ n + s ^ (n + 1) :=
        calc
          _ = ‖truncationError f z n - truncationError f z (n + 1)‖ := by
            rw [truncationError_sub_succ, Complex.norm_mul, Complex.norm_pow]
          _ ≤ ‖truncationError f z n‖ + ‖truncationError f z (n + 1)‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add hn.1 hn.2
      calc
        ‖p (n + 1)‖ * (R : ℝ) ^ (n + 1) =
            (‖taylorCoeff f (n + 1)‖ * ‖z‖ ^ (n + 1)) / s ^ (n + 1) := by
          rw [hR, FormalMultilinearSeries.ofScalars_norm, div_pow, mul_div_assoc]
        _ ≤ (s ^ n + s ^ (n + 1)) / s ^ (n + 1) :=
          div_le_div_of_nonneg_right hmul (pow_nonneg hs.le _)
        _ = (1 + s) / s := by
          rw [pow_succ]
          field [hs.ne', (pow_pos hs n).ne']
  p.le_radius_of_eventually_le ((1 + s) / s)
    (match eventually_atTop.mp hcoeff with
    | ⟨N, hN⟩ => eventually_atTop.mpr ⟨N + 1, fun n hn =>
      have hsub : n - 1 + 1 = n := by omega
      hsub ▸ hN (n - 1) (by omega)⟩)

/-- The fixed-coordinate root limsup of the truncation error is the modulus of the coordinate. -/
theorem IsDiskSolution.error_root_limsup {d : InitialData} {y : ℝ → ℝ × ℝ} {chart : Chart}
    {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) (hy : IsTrajectory d y)
    (hnc : ¬ ∀ t, y t = y 0) {z : ℂ} (hz₀ : 0 < ‖z‖) (hz₁ : ‖z‖ < 1) :
    limsup (fun n : ℕ => ‖truncationError (fun w => (u w).1) z n‖ ^ ((n : ℝ)⁻¹)) atTop
      = ‖z‖ :=
  let A (w : ℂ) := (u w).1
  let E (n : ℕ) := ‖truncationError A z n‖ ^ ((n : ℝ)⁻¹)
  have hE : IsBoundedUnder (· ≤ ·) atTop E :=
    isBoundedUnder_of_eventually_le (root_error_le_eventually hu hz₁ hz₁)
  have hE₀ : IsCoboundedUnder (· ≤ ·) atTop E :=
    isCoboundedUnder_le_of_le atTop fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hupper : limsup E atTop ≤ ‖z‖ :=
    (limsup_le_iff' hE₀ hE).mpr fun _ hs => root_error_le_eventually hu hz₁ hs
  have hlower : ‖z‖ ≤ limsup E atTop :=
    le_of_not_gt fun h =>
      match exists_between (max_lt hz₀ h) with
      | ⟨s, h₁, h₂⟩ =>
        have hs₀ : 0 < s := (le_max_left _ _).trans_lt h₁
        have hsmall : ∀ᶠ n in atTop, E n < s :=
          eventually_lt_of_limsup_lt ((le_max_right _ _).trans_lt h₁) hE
        have he : ∀ᶠ n : ℕ in atTop, ‖truncationError A z n‖ ≤ s ^ n :=
          (hsmall.and (eventually_gt_atTop (0 : ℕ))).mono fun n hn =>
            have hpos : 0 < (n : ℝ) := by exact_mod_cast hn.2
            (Real.rpow_le_rpow_iff (norm_nonneg _) (pow_nonneg hs₀.le _) (inv_pos.mpr hpos)).mp
              (hn.1.le.trans_eq (pow_nat_rpow_inv hs₀.le hn.2).symm)
        have hR := radius_ge_of_error_bound hs₀ he
        have hR₁ : (1 : ℝ≥0∞) < (Real.toNNReal (‖z‖ / s) : ℝ≥0∞) := by
          have hR' : (1 : ℝ) < (Real.toNNReal (‖z‖ / s) : ℝ) := by
            simpa only [Real.coe_toNNReal (‖z‖ / s) (div_nonneg (norm_nonneg z) hs₀.le)]
              using (one_lt_div hs₀).mpr h₂
          exact_mod_cast hR'
        (not_le_of_gt hR₁) (hR.trans_eq (hu.taylor_radius_one hy hnc))
  hupper.antisymm hlower

/-- At an equilibrium the angle is constant on the disk and its Taylor radius is infinite. -/
theorem IsDiskSolution.equilibrium_entire {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) (hy : IsTrajectory d y)
    (hp : d.speed = 0) (hs : Real.sin d.angle = 0) :
    EqOn (fun z => (u z).1) (fun _ => (d.angle : ℂ)) unitDisk ∧
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff (fun z => (u z).1))).radius = ∞ :=
  let F := taylorCoeff (deriv (chart.inverse d))
  let c : Coefficients :=
    ⟨fun n => if n = 0 then d.angle else 0, fun _ => 0, fun _ => 0,
      fun n => if n = 0 then Real.cos d.angle else 0⟩
  have hc : SatisfiesRecurrence d F c :=
    { angle_zero := by simp [c]
      speed_zero := by simp [c, hp]
      sine_zero := by simp [c, hs]
      cosine_zero := by simp [c]
      angle_succ := fun _ => by simp [c, convolution]
      speed_succ := fun _ => by simp [c, convolution]
      sine_succ := fun _ => by simp [c, convolution]
      cosine_succ := fun _ => by simp [c, convolution] }
  have hcoeff : taylorCoeff (fun z => (u z).1) = c.angle :=
    congrArg Coefficients.angle ((hu.recurrence hy).unique hc)
  have hzero (n : ℕ) (hn : n ≠ 0) : c.angle n = 0 := ite_eq_right hn
  ⟨fun z hz =>
    have hsum : HasSum (fun n => c.angle n * z ^ n) (d.angle : ℂ) := by
      simpa [c] using
        (hasSum_single (f := fun n => c.angle n * z ^ n) 0
          (fun n hn => by simp [hzero n hn]))
    (taylor_hasSum hu.angle_differentiable hz).unique (hcoeff.symm ▸ hsum),
    let p := FormalMultilinearSeries.ofScalars ℂ c.angle
    hcoeff.symm ▸ p.radius_eq_top_of_forall_image_add_eq_zero 1 (fun n =>
      FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℂ (hzero _ (Nat.succ_ne_zero n)))⟩

end Mechanics.ExactSeries
