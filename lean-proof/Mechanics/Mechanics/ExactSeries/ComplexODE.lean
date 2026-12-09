module

public import Mechanics.ExactSeries.Model

/-!
# Quantitative complex Picard iteration

A holomorphic primitive on a disk is determined up to a constant. The convex mean value
inequality bounds the normalized primitive and makes the Picard operator contracting.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace Mechanics.ExactSeries

open Classical in
private def extend {E : Type*} [NormedAddCommGroup E] {s : Set ℂ}
    (u : s →ᵇ E) (z : ℂ) : E :=
  if hz : z ∈ s then u ⟨z, hz⟩ else 0

@[simp] private theorem extend_apply {E : Type*} [NormedAddCommGroup E] {s : Set ℂ}
    (u : s →ᵇ E) {z : ℂ} (hz : z ∈ s) : extend u z = u ⟨z, hz⟩ :=
  dite_eq_left hz

section Picard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {c : ℂ} {R : ℝ} {y₀ : E}

private def picardSpace (c : ℂ) (R : ℝ) (y₀ : E) : Set (ball c R →ᵇ E) :=
  {u | DifferentiableOn ℂ (extend u) (ball c R) ∧ ∀ z, dist (u z) y₀ ≤ 1}

private theorem isClosed_picardSpace : IsClosed (picardSpace c R y₀) :=
  isClosed_iff_clusterPt.mpr fun u hu =>
    let l := 𝓝[picardSpace c R y₀] u
    haveI : l.NeBot := hu
    have hlim : Tendsto id l (𝓝 u) := nhdsWithin_le_nhds
    have hmem : ∀ᶠ v in l, v ∈ picardSpace c R y₀ := self_mem_nhdsWithin
    have hconv := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
    have hconv' : TendstoUniformlyOn extend (extend u) l (ball c R) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        ((Metric.tendstoUniformly_iff.mp hconv) ε hε).mono fun v hv z hz =>
          by simpa only [extend_apply _ hz, id_eq] using hv ⟨z, hz⟩
    ⟨hconv'.tendstoLocallyUniformlyOn.differentiableOn (hmem.mono fun _ hv => hv.1) isOpen_ball,
      fun z => le_of_tendsto
        (((BoundedContinuousFunction.lipschitz_eval_const z).continuous.dist
          continuous_const).tendsto u |>.comp hlim)
        (hmem.mono fun _ hv => hv.2 z)⟩

private theorem exists_picardPrimitive {f : E → E} (hf : Differentiable ℂ f)
    (u : picardSpace c R y₀) :
    ∃ g : ℂ → E, g c = y₀ ∧ ∀ z ∈ ball c R, HasDerivAt g (f (extend u.val z)) z :=
  (hf.comp_differentiableOn u.property.1).isExactOn_ball.with_val_at c y₀

omit [CompleteSpace E] in
private theorem primitive_dist_le {g g' : ℂ → E} {M : ℝ} (hR : 0 < R)
    (hg : ∀ z ∈ ball c R, HasDerivAt g (g' z) z)
    (hbound : ∀ z ∈ ball c R, ‖g' z‖ ≤ M) {z : ℂ} (hz : z ∈ ball c R) :
    dist (g z) (g c) ≤ M * R :=
  calc
    dist (g z) (g c) = ‖g z - g c‖ := dist_eq_norm _ _
    _ ≤ M * ‖z - c‖ :=
      (convex_ball c R).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw => (hg w hw).hasDerivWithinAt) hbound (mem_ball_self hR) hz
    _ ≤ M * R := mul_le_mul_of_nonneg_left
      (mem_ball_iff_norm.mp hz).le ((norm_nonneg _).trans (hbound c (mem_ball_self hR)))

private def restrictPrimitive {g g' : ℂ → E}
    (hg : ∀ z ∈ ball c R, HasDerivAt g (g' z) z)
    (h : ∀ z ∈ ball c R, dist (g z) y₀ ≤ 1) : ball c R →ᵇ E :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => g z, continuousOn_iff_continuous_domRestrict.mp (HasDerivAt.continuousOn hg)⟩ 2
    (fun z w => calc
      dist (g z) (g w) ≤ dist (g z) y₀ + dist (g w) y₀ := dist_triangle_right _ _ _
      _ ≤ 2 := by linarith [h z z.property, h w w.property])

omit [CompleteSpace E] in
private theorem restrictPrimitive_eq {g g' : ℂ → E}
    (hg : ∀ z ∈ ball c R, HasDerivAt g (g' z) z)
    (h : ∀ z ∈ ball c R, dist (g z) y₀ ≤ 1) :
    EqOn (extend (restrictPrimitive hg h)) g (ball c R) :=
  fun _ hz => extend_apply _ hz

/-- A disk version of Picard–Lindelöf with the radius and increment bound exposed. -/
theorem exists_complexSolution {f : E → E} (hf : Differentiable ℂ f)
    {M K : ℝ≥0} (hR : 0 < R) (hM : R * M ≤ 1) (hK : R * K < 1)
    (hbound : ∀ w ∈ closedBall y₀ 1, ‖f w‖ ≤ M)
    (hlip : LipschitzOnWith K f (closedBall y₀ 1)) :
    ∃ u : ℂ → E, u c = y₀ ∧
      (∀ z ∈ ball c R, HasDerivAt u (f (u z)) z) ∧
      ∀ z ∈ ball c R, ‖u z - y₀‖ ≤ 1 :=
    let C := picardSpace c R y₀
    haveI : CompleteSpace C := completeSpace_coe_iff_isComplete.mpr
      (isClosed_picardSpace (c := c) (R := R) (y₀ := y₀)).isComplete
    haveI : Nonempty C := ⟨⟨BoundedContinuousFunction.const (ball c R) y₀,
      DifferentiableOn.congr (differentiableOn_const y₀) (fun _ hz => extend_apply _ hz),
      fun _ => dist_self y₀ |>.le.trans zero_le_one⟩⟩
    let g (u : C) := (exists_picardPrimitive hf u).choose
    have g_center (u : C) : g u c = y₀ := (exists_picardPrimitive hf u).choose_spec.1
    have g_deriv (u : C) : ∀ z ∈ ball c R, HasDerivAt (g u) (f (extend u.val z)) z :=
      (exists_picardPrimitive hf u).choose_spec.2
    have g_bound (u : C) : ∀ z ∈ ball c R, dist (g u z) y₀ ≤ 1 := fun z hz =>
      calc
        dist (g u z) y₀ = dist (g u z) (g u c) := congrArg (dist (g u z)) (g_center u).symm
        _ ≤ (M : ℝ) * R := primitive_dist_le hR (g_deriv u)
          (fun w hw => hbound _ (mem_closedBall.mpr ((extend_apply u.val hw).symm ▸
            u.property.2 ⟨w, hw⟩))) hz
        _ ≤ 1 := mul_comm R (M : ℝ) ▸ hM
    let next (u : C) : C :=
      ⟨restrictPrimitive (g_deriv u) (g_bound u),
        DifferentiableOn.congr
          (fun z hz => (g_deriv u z hz).differentiableAt.differentiableWithinAt)
          (restrictPrimitive_eq (g_deriv u) (g_bound u)),
        fun z => g_bound u z z.property⟩
    let radius : ℝ≥0 := ⟨R, hR.le⟩
    have hcontract : ContractingWith (radius * K) next :=
      ⟨hK, LipschitzWith.of_dist_le_mul fun u v =>
        (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z =>
          calc
            dist (g u z) (g v z) = dist (g u z - g v z) (g u c - g v c) := by
              simp only [g_center, sub_self, dist_eq_norm, sub_zero]
            _ ≤ ((K : ℝ) * dist u.val v.val) * R := primitive_dist_le hR
              (fun w hw => (g_deriv u w hw).sub (g_deriv v w hw))
              (fun w hw => by
                simpa only [extend_apply _ hw, ← dist_eq_norm] using
                  (hlip.dist_le_mul _ (u.property.2 ⟨w, hw⟩) _ (v.property.2 ⟨w, hw⟩)).trans
                    (mul_le_mul_of_nonneg_left
                      (BoundedContinuousFunction.dist_coe_le_dist
                        (f := u.val) (g := v.val) ⟨w, hw⟩) K.property))
              z.property
            _ = R * (K : ℝ) * dist u.val v.val := by ring⟩
    let u := hcontract.fixedPoint next
    have hfix : next u = u := hcontract.fixedPoint_isFixedPt
    have heq : EqOn (extend u.val) (g u) (ball c R) := fun z hz =>
      (congrArg (fun v : C => extend v.val z) hfix).symm.trans
        (restrictPrimitive_eq (g_deriv u) (g_bound u) hz)
    ⟨extend u.val, (heq (mem_ball_self hR)).trans (g_center u),
      fun z hz => (g_deriv u z hz).congr_of_eventuallyEq
        (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)),
      fun z hz => by
        simpa only [extend_apply _ hz, ← dist_eq_norm] using u.property.2 ⟨z, hz⟩⟩

end Picard

theorem fieldBound_pos {γ U : ℝ} (hγ : 0 ≤ γ) (hU : 0 ≤ U) :
    0 < fieldBound γ U :=
  mul_pos (by linarith) (by linarith)

theorem localRadius_pos {γ U : ℝ} (hγ : 0 ≤ γ) (hU : 0 ≤ U) :
    0 < localRadius γ U :=
  div_pos one_pos (mul_pos two_pos (fieldBound_pos hγ hU))

private theorem cosh_one_lt_two : Real.cosh 1 < 2 :=
  calc
    Real.cosh 1 = (Real.exp 1 + Real.exp (-1)) / 2 := Real.cosh_eq _
    _ < 2 := by linarith [Real.exp_one_lt_three, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (one_pos : 0 < (1 : ℝ)))]

private theorem norm_cos_le_cosh (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im :=
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  calc
    ‖Complex.cos z‖ =
        ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
      simp only [Complex.cos, norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 :=
      div_le_div_of_nonneg_right h zero_le_two
    _ = Real.cosh z.im := by
      simp [Complex.norm_exp, Real.cosh_eq, add_comm]

private theorem norm_sin_le_cosh (z : ℂ) : ‖Complex.sin z‖ ≤ Real.cosh z.im :=
  calc
    ‖Complex.sin z‖ =
        ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
      simp only [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
    _ = Real.cosh z.im := by simp [Complex.norm_exp, Real.cosh_eq]

private theorem abs_im_le_of_mem_realDisk {z : ℂ} {a : ℝ}
    (hz : z ∈ closedBall (a : ℂ) 1) : |z.im| ≤ 1 :=
  calc
    |z.im| = |(z - (a : ℂ)).im| := by simp
    _ ≤ ‖z - (a : ℂ)‖ := Complex.abs_im_le_norm _
    _ ≤ 1 := mem_closedBall_iff_norm.mp hz

private theorem norm_sin_sub_le {z w : ℂ} (hz : |z.im| ≤ 1) (hw : |w.im| ≤ 1) :
    ‖Complex.sin z - Complex.sin w‖ ≤ 2 * ‖z - w‖ :=
  let s : Set ℂ := (Complex.imCLM : ℂ →ₗ[ℝ] ℝ) ⁻¹' Icc (-1) 1
  have hs : Convex ℝ s := (convex_Icc (-1 : ℝ) 1).linear_preimage _
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (Complex.hasDerivAt_sin v).hasDerivWithinAt)
    (fun v hv => (norm_cos_le_cosh v).trans
      ((Real.cosh_le_cosh.mpr (by simpa using abs_le.mpr (show _ ∧ _ from hv))).trans
        cosh_one_lt_two.le))
    (abs_le.mp hw) (abs_le.mp hz)

private theorem fst_mem {y : ℝ × ℝ} {w : ℂ × ℂ}
    (hw : w ∈ closedBall (complexState y) 1) : w.1 ∈ closedBall (y.1 : ℂ) 1 :=
  mem_closedBall_iff_norm.mpr ((norm_fst_le (w - complexState y)).trans
    (mem_closedBall_iff_norm.mp hw))

private theorem field_norm_le {γ U : ℝ} (hγ : 0 ≤ γ) {y : ℝ × ℝ} (hy : |y.2| ≤ U)
    (w : ℂ × ℂ) (hw : w ∈ closedBall (complexState y) 1) :
    ‖complexField γ w‖ ≤ fieldBound γ U :=
  have hU : 0 ≤ U := (abs_nonneg _).trans hy
  have hw₂ : ‖w.2‖ ≤ U + 1 :=
    calc
      ‖w.2‖ ≤ ‖w.2 - (y.2 : ℂ)‖ + ‖(y.2 : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ U + 1 := by
        simpa [complexState, add_comm, Real.norm_eq_abs] using add_le_add
          ((norm_snd_le (w - complexState y)).trans (mem_closedBall_iff_norm.mp hw)) hy
  have hsin := (norm_sin_le_cosh w.1).trans
    ((Real.cosh_le_cosh.mpr (by simpa using abs_im_le_of_mem_realDisk (fst_mem hw))).trans
      cosh_one_lt_two.le)
  norm_prod_le_iff.mpr
    ⟨hw₂.trans (show U + 1 ≤ (γ + 2) * (U + 2) by nlinarith [mul_nonneg hγ hU]),
     calc
       ‖-(γ : ℂ) * w.2 - Complex.sin w.1‖ ≤
           ‖-(γ : ℂ) * w.2‖ + ‖Complex.sin w.1‖ := norm_sub_le _ _
       _ ≤ γ * (U + 1) + 2 := by
         simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg hγ] using
           add_le_add (mul_le_mul_of_nonneg_left hw₂ hγ) hsin
       _ ≤ fieldBound γ U :=
         show γ * (U + 1) + 2 ≤ (γ + 2) * (U + 2) by nlinarith⟩

/-- The field has a common Lipschitz constant throughout the angle strip. -/
theorem complexField_lipschitz {γ : ℝ} (hγ : 0 ≤ γ) :
    LipschitzOnWith (Real.toNNReal (γ + 2)) (complexField γ) {y | |y.1.im| ≤ 1} :=
  lipschitzOnWith_iff_norm_sub_le.mpr fun w hw v hv =>
    have h₂ := norm_snd_le (w - v)
    have hsin := (norm_sin_sub_le hw hv).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (w - v)) zero_le_two)
    have hC : 1 ≤ γ + 2 := by linarith
    have hfirst := h₂.trans (le_mul_of_one_le_left (norm_nonneg (w - v)) hC)
    by
      simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ γ + 2)] using
        (norm_prod_le_iff.mpr
          ⟨hfirst, calc
            ‖(-(γ : ℂ) * w.2 - Complex.sin w.1) - (-(γ : ℂ) * v.2 - Complex.sin v.1)‖ =
                ‖-(γ : ℂ) * (w.2 - v.2) - (Complex.sin w.1 - Complex.sin v.1)‖ :=
              congrArg norm (by ring)
            _ ≤ ‖-(γ : ℂ) * (w.2 - v.2)‖ + ‖Complex.sin w.1 - Complex.sin v.1‖ :=
              norm_sub_le _ _
            _ ≤ (γ + 2) * ‖w - v‖ := by
              simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg hγ, add_mul] using
                add_le_add (mul_le_mul_of_nonneg_left h₂ hγ) hsin⟩ :
          ‖complexField γ w - complexField γ v‖ ≤ (γ + 2) * ‖w - v‖)

/-- Lemma `lem:disk` of the manuscript, before identification with the real trajectory. -/
theorem localComplexDisk (d : InitialData) (y : ℝ × ℝ) (c U : ℝ)
    (hU : |y.2| ≤ U) :
    ∃ u : ℂ → ℂ × ℂ, u c = complexState y ∧
      (∀ z ∈ ball (c : ℂ) (localRadius d.damping U),
        HasDerivAt u (complexField d.damping (u z)) z) ∧
      ∀ z ∈ ball (c : ℂ) (localRadius d.damping U), ‖u z - complexState y‖ ≤ 1 :=
  have hU₀ := (abs_nonneg _).trans hU
  have hγ := d.damping_nonneg
  have hM := fieldBound_pos hγ hU₀
  let M : ℝ≥0 := ⟨fieldBound d.damping U, hM.le⟩
  have hR := localRadius_pos hγ hU₀
  have hhalf : localRadius d.damping U * fieldBound d.damping U = (1 : ℝ) / 2 :=
    show 1 / (2 * fieldBound d.damping U) * fieldBound d.damping U = 1 / 2 by
      field_simp [hM.ne']
  have hK : d.damping + 2 ≤ fieldBound d.damping U :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exists_complexSolution (f := complexField d.damping) (by unfold complexField; fun_prop)
    (M := M) hR (hhalf.le.trans (by norm_num))
    ((mul_le_mul_of_nonneg_left
      (show (Real.toNNReal (d.damping + 2) : ℝ) ≤ fieldBound d.damping U by
        simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ d.damping + 2)] using hK)
      hR.le).trans_lt (hhalf ▸ (by norm_num : (1 : ℝ) / 2 < 1)))
    (field_norm_le hγ hU) ((complexField_lipschitz hγ).mono
      (fun _ hw => abs_im_le_of_mem_realDisk (fst_mem hw)))

end Mechanics.ExactSeries
