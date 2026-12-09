module

public import Mechanics.ExactSeries.ComplexODE
public import Mechanics.ExactSeries.Trajectory

/-!
# The conformal time maps

The forward inverse uses the right-half-plane branch of inverse hyperbolic sine.
The bilateral inverse uses the same formula on the strip of stretched times.
-/

@[expose] public section

noncomputable section

open Set Metric Complex

namespace Mechanics.ExactSeries

theorem InitialData.halfWidth_pos (d : InitialData) : 0 < d.halfWidth :=
  half_pos (localRadius_pos d.damping_nonneg (Real.sqrt_nonneg _))

theorem InitialData.forwardRate_pos (d : InitialData) : 0 < d.forwardRate :=
  div_pos Real.pi_pos (mul_pos two_pos d.halfWidth_pos)

theorem InitialData.forwardRate_mul_width (d : InitialData) :
    d.forwardRate * d.halfWidth = Real.pi / 2 :=
  show Real.pi / (2 * d.halfWidth) * d.halfWidth = Real.pi / 2 by
    field [d.halfWidth_pos.ne']

theorem baseSinh_pos : 0 < baseSinh := Real.sinh_pos_iff.mpr (half_pos Real.pi_pos)

theorem InitialData.stretchedWidth_pos (d : InitialData) : 0 < d.stretchedWidth :=
  div_pos (mul_pos d.growthRate_pos (localRadius_pos d.damping_nonneg (abs_nonneg _))) (by norm_num)

theorem InitialData.stretchedScale_pos (d : InitialData) : 0 < d.stretchedScale :=
  div_pos (mul_pos (by norm_num) d.stretchedWidth_pos) Real.pi_pos

theorem InitialData.stretchedWidth_lt_half (d : InitialData) : d.stretchedWidth < 1 / 2 :=
  have hM := fieldBound_pos d.damping_nonneg (abs_nonneg d.speed)
  calc
    d.stretchedWidth = d.growthRate / (8 * fieldBound d.damping |d.speed|) :=
      show d.growthRate * (1 / (2 * fieldBound d.damping |d.speed|)) / 4 = _ by
        ring
    _ < 1 / 2 := (div_lt_iff₀ (mul_pos (by norm_num) hM)).2
      (show d.damping + 1 < 1 / 2 * (8 * ((d.damping + 2) * (|d.speed| + 2))) by
        nlinarith [d.damping_nonneg, abs_nonneg d.speed,
          mul_nonneg d.damping_nonneg (abs_nonneg d.speed)])

theorem mem_unitDisk {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := mem_ball_zero_iff

private def rightHalfPlane : Set ℂ := {z | 0 < z.re}

private def sinhStrip : Set ℂ := {z | 0 < z.re ∧ |z.im| < Real.pi / 2}

private theorem log_im_lt_half_pi {z : ℂ} (h : 0 < z.re) : |(Complex.log z).im| < Real.pi / 2 :=
  Complex.log_im z ▸ abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h),
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h)⟩

private theorem slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Or.inl hz

theorem one_add_sq_re (z : ℂ) : (1 + z ^ 2 : ℂ).re = 1 + z.re ^ 2 - z.im ^ 2 := by
  simp [pow_two, Complex.mul_re, add_sub_assoc]

private theorem one_add_sq_im (z : ℂ) : (1 + z ^ 2 : ℂ).im = 2 * z.re * z.im :=
  calc
    (1 + z ^ 2 : ℂ).im = z.re * z.im + z.im * z.re := by simp [pow_two, Complex.mul_im]
    _ = _ := by ring

private theorem one_add_sq_mem_slitPlane {z : ℂ} (hz : 0 < z.re) :
    1 + z ^ 2 ∈ Complex.slitPlane :=
  if hi : z.im = 0 then
    Or.inl (one_add_sq_re z ▸ (show 0 < 1 + z.re ^ 2 - z.im ^ 2 by
      nlinarith [sq_nonneg z.re, hi]))
  else
    Or.inr (one_add_sq_im z ▸ mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') hi)

@[simp] theorem principalSqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z :=
  Complex.cpow_ofNat_inv_pow z 2

theorem principalSqrt_norm (z : ℂ) : ‖principalSqrt z‖ = Real.sqrt ‖z‖ :=
  calc
    ‖principalSqrt z‖ = ‖z‖ ^ ((2 : ℝ)⁻¹) := Complex.norm_cpow_inv_nat z 2
    _ = _ := by simp [Real.sqrt_eq_rpow, one_div]

private theorem principalSqrt_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (principalSqrt z).re :=
  Complex.cpow_inv_two_re z ▸ Real.sqrt_pos.2
    (hz.elim (fun hr => by linarith [norm_nonneg z]) (fun hi =>
      by linarith [(Complex.abs_re_lt_norm.mpr hi).trans_le' (neg_le_abs z.re)]))

private theorem principalSqrt_sq_re (z : ℂ) :
    (principalSqrt z).re ^ 2 = (‖z‖ + z.re) / 2 :=
  Complex.cpow_inv_two_re z ▸
    Real.sq_sqrt (by linarith [(neg_le_abs z.re).trans (Complex.abs_re_le_norm z)])

private theorem arsinh_factorization (z : ℂ) :
    (z + principalSqrt (1 + z ^ 2)) * (principalSqrt (1 + z ^ 2) - z) = 1 := by
  linear_combination principalSqrt_sq (1 + z ^ 2)

theorem hasDerivAt_complexArsinh {z : ℂ} (harg : 1 + z ^ 2 ∈ Complex.slitPlane)
    (hsum : 0 < (z + principalSqrt (1 + z ^ 2)).re) :
    HasDerivAt complexArsinh (principalSqrt (1 + z ^ 2))⁻¹ z :=
  let s (w : ℂ) := principalSqrt (1 + w ^ 2)
  have hs : s z ≠ 0 := fun h => slitPlane_ne_zero harg
    (calc
      1 + z ^ 2 = (s z) ^ 2 := (principalSqrt_sq _).symm
      _ = 0 := h.symm ▸ zero_pow two_ne_zero)
  have hv : z + s z ≠ 0 := slitPlane_ne_zero (slitPlane_of_re_pos hsum)
  have hp : (1 + z ^ 2) ^ ((2 : ℂ)⁻¹ - 1) = (s z)⁻¹ :=
    (congrArg (fun a : ℂ => (1 + z ^ 2) ^ a) (by norm_num)).trans
      (Complex.cpow_neg _ _)
  have hsD : HasDerivAt s (z / s z) z :=
    (((hasDerivAt_id z).pow 2).const_add 1 |>.cpow_const (c := (2 : ℂ)⁻¹) harg).congr_deriv
      (show (2 : ℂ)⁻¹ * (1 + z ^ 2) ^ ((2 : ℂ)⁻¹ - 1) *
        ((2 : ℂ) * z ^ (2 - 1) * 1) = z / s z from
          hp.symm ▸ (by
            simpa only [show (2 - 1 : ℕ) = 1 from rfl, pow_one] using
              (show (2 : ℂ)⁻¹ * (s z)⁻¹ * (2 * z * 1) = z / s z by field [hs])))
  have hp := (Complex.hasDerivAt_log (slitPlane_of_re_pos hsum)).comp z
    ((hasDerivAt_id z).add hsD)
  hp.congr_deriv
    (show (z + s z)⁻¹ * (1 + z / s z) = (s z)⁻¹ by field [hv, hs])

private theorem arsinh_log_arg_pos_right {z : ℂ} (hz : 0 < z.re) :
    0 < (z + principalSqrt (1 + z ^ 2)).re :=
  (Complex.add_re _ _) ▸ add_pos hz (principalSqrt_re_pos (one_add_sq_mem_slitPlane hz))

theorem hasDerivAt_complexArsinh_right {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt complexArsinh (principalSqrt (1 + z ^ 2))⁻¹ z :=
  hasDerivAt_complexArsinh (one_add_sq_mem_slitPlane hz) (arsinh_log_arg_pos_right hz)

theorem hasDerivAt_complexArsinh_strip {z : ℂ} (hz : |z.im| < 1) :
    HasDerivAt complexArsinh (principalSqrt (1 + z ^ 2))⁻¹ z :=
  let b : ℂ := 1 + z ^ 2
  have him : z.im ^ 2 < 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hbre : b.re = 1 + z.re ^ 2 - z.im ^ 2 := one_add_sq_re z
  have hb : 0 < b.re := by linarith [sq_nonneg z.re]
  have hs := principalSqrt_re_pos (slitPlane_of_re_pos hb)
  have hrs : z.re ^ 2 < (principalSqrt b).re ^ 2 := by
    linarith [principalSqrt_sq_re b, (le_abs_self b.re).trans (Complex.abs_re_le_norm b)]
  have hlt : |z.re| < (principalSqrt b).re :=
    (sq_lt_sq₀ (abs_nonneg _) hs.le).mp ((sq_abs z.re).symm ▸ hrs)
  hasDerivAt_complexArsinh (slitPlane_of_re_pos hb)
    (Complex.add_re _ _ ▸ (by linarith [(neg_le_abs z.re).trans_lt hlt]))

theorem complexArsinh_ofReal (x : ℝ) : complexArsinh (x : ℂ) = (Real.arsinh x : ℂ) :=
  have hd : 0 < 1 + x ^ 2 := by positivity
  have hs : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hd.le
  have hr : 0 < (((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)).re := by
    simpa only [Complex.ofReal_re] using Real.sqrt_pos.mpr hd
  have harg : 0 ≤ x + Real.sqrt (1 + x ^ 2) :=
    (Real.exp_arsinh x) ▸ (Real.exp_pos _).le
  calc
    complexArsinh (x : ℂ) = Complex.log ((x : ℂ) + principalSqrt (((Real.sqrt (1 + x ^ 2) : ℝ)
        : ℂ) ^ 2)) := by rw [hs, complexArsinh]
    _ = _ := by
      simp only [principalSqrt, Complex.sq_cpow_two_inv hr, ← Complex.ofReal_add,
        ← Complex.ofReal_log harg, Real.arsinh]

private theorem sinh_complexArsinh {z : ℂ} (hz : 0 < (z + principalSqrt (1 + z ^ 2)).re) :
    Complex.sinh (complexArsinh z) = z :=
  let s := principalSqrt (1 + z ^ 2)
  have he := Complex.exp_log (slitPlane_ne_zero (slitPlane_of_re_pos hz))
  calc
    Complex.sinh (complexArsinh z) = ((z + s) - (z + s)⁻¹) / 2 := by
      simp only [Complex.sinh, complexArsinh, Complex.exp_neg, he, s]
    _ = _ :=
      inv_eq_of_mul_eq_one_right (arsinh_factorization z) ▸
        (show ((z + s) - (s - z)) / 2 = z by ring)

private theorem complexArsinh_mem_sinhStrip {z : ℂ} (hz : z ∈ rightHalfPlane) :
    complexArsinh z ∈ sinhStrip :=
  let s := principalSqrt (1 + z ^ 2)
  let w := z + s
  have hw : 0 < w.re := arsinh_log_arg_pos_right hz
  have hv : w ≠ 0 := slitPlane_ne_zero (slitPlane_of_re_pos hw)
  have hinv : w⁻¹ = s - z := inv_eq_of_mul_eq_one_right (arsinh_factorization z)
  have hdiff : w.re - w⁻¹.re = 2 * z.re :=
    calc
      w.re - w⁻¹.re = (z.re + s.re) - (s.re - z.re) := by
        rw [hinv, Complex.sub_re, show w.re = z.re + s.re from Complex.add_re _ _]
      _ = _ := by ring
  have hlt : w⁻¹.re < w.re :=
    have hz' : 0 < z.re := hz
    by linarith
  have hsq : 1 < Complex.normSq w :=
    (mul_lt_mul_iff_right₀ hw).mp (by
      simpa [mul_comm] using
        (div_lt_iff₀ (Complex.normSq_pos.mpr hv)).mp (Complex.inv_re w ▸ hlt))
  have hnorm : 1 < ‖w‖ :=
    (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp (by simpa only [one_pow, Complex.sq_norm] using hsq)
  ⟨Complex.log_re w ▸ Real.log_pos hnorm, log_im_lt_half_pi hw⟩

private theorem sinh_re (z : ℂ) : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im :=
  have h : 2 * (Complex.sinh z).re =
      Real.exp z.re * Real.cos z.im - Real.exp (-z.re) * Real.cos z.im := by
    simpa [Complex.mul_re, Complex.exp_re] using congrArg Complex.re (Complex.two_sinh z)
  calc
    (Complex.sinh z).re = (Real.exp z.re - Real.exp (-z.re)) / 2 * Real.cos z.im := by
      linear_combination h / 2
    _ = _ := congrArg (· * Real.cos z.im) (Real.sinh_eq _).symm

private theorem cosh_re (z : ℂ) : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im :=
  have h : 2 * (Complex.cosh z).re =
      Real.exp z.re * Real.cos z.im + Real.exp (-z.re) * Real.cos z.im := by
    simpa [Complex.mul_re, Complex.exp_re] using congrArg Complex.re (Complex.two_cosh z)
  calc
    (Complex.cosh z).re = (Real.exp z.re + Real.exp (-z.re)) / 2 * Real.cos z.im := by
      linear_combination h / 2
    _ = _ := congrArg (· * Real.cos z.im) (Real.cosh_eq _).symm

private theorem sinh_mem_rightHalfPlane {z : ℂ} (hz : z ∈ sinhStrip) :
    Complex.sinh z ∈ rightHalfPlane :=
  show 0 < (Complex.sinh z).re from
    sinh_re z ▸ mul_pos (Real.sinh_pos_iff.mpr hz.1)
      (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz.2))

private theorem complexArsinh_sinh {z : ℂ} (hz : z ∈ sinhStrip) :
    complexArsinh (Complex.sinh z) = z :=
  have hcosh : 0 < (Complex.cosh z).re := cosh_re z ▸
    mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz.2))
  have hsq : 1 + Complex.sinh z ^ 2 = Complex.cosh z ^ 2 := by
    linear_combination -(Complex.cosh_sq_sub_sinh_sq z)
  have hhalf := abs_lt.mp hz.2
  calc
    complexArsinh (Complex.sinh z) = Complex.log (Complex.sinh z + Complex.cosh z) := by
      simp only [complexArsinh, hsq, principalSqrt, Complex.sq_cpow_two_inv hcosh]
    _ = z := Complex.sinh_add_cosh z ▸ Complex.log_exp
      (by linarith [Real.pi_pos, hhalf.1]) (by linarith [Real.pi_pos, hhalf.2])

private theorem cayley_gap {K : Type*} [Field K] {a w : K} (hw : w + a ≠ 0) :
    1 - cayley a w = 2 * a / (w + a) :=
  show 1 - (w - a) / (w + a) = _ by field [hw]

private theorem cayley_numerator {K : Type*} [Field K] {a w : K} (hw : w + a ≠ 0) :
    1 + cayley a w = 2 * w / (w + a) :=
  show 1 + (w - a) / (w + a) = _ by field [hw]

private theorem inverseCayley_add {K : Type*} [Field K] {a z : K} (hz : 1 - z ≠ 0) :
    inverseCayley a z + a = 2 * a / (1 - z) :=
  show a * ((1 + z) / (1 - z)) + a = _ by field [hz]

private theorem inverseCayley_sub {K : Type*} [Field K] {a z : K} (hz : 1 - z ≠ 0) :
    inverseCayley a z - a = 2 * a * z / (1 - z) :=
  show a * ((1 + z) / (1 - z)) - a = _ by field [hz]

private theorem inverseCayley_cayley {K : Type*} [Field K] [CharZero K] {a w : K}
    (ha : a ≠ 0) (hw : w + a ≠ 0) : inverseCayley a (cayley a w) = w :=
  calc
    inverseCayley a (cayley a w) = a * ((2 * w / (w + a)) / (2 * a / (w + a))) := by
      rw [inverseCayley, cayley_gap hw, cayley_numerator hw]
    _ = w := by field [ha, hw]

private theorem cayley_inverseCayley {K : Type*} [Field K] [CharZero K] {a z : K}
    (ha : a ≠ 0) (hz : 1 - z ≠ 0) : cayley a (inverseCayley a z) = z :=
  calc
    cayley a (inverseCayley a z) = (2 * a * z / (1 - z)) / (2 * a / (1 - z)) := by
      rw [cayley, inverseCayley_add hz, inverseCayley_sub hz]
    _ = z := by field [ha, hz]

theorem one_sub_ne_zero {z : ℂ} (hz : z ∈ unitDisk) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr (fun h => (lt_irrefl (1 : ℝ))
    (by simpa only [← h, norm_one] using mem_unitDisk.mp hz))

private theorem add_real_ne_zero {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ∈ rightHalfPlane) :
    w + (a : ℂ) ≠ 0 :=
  slitPlane_ne_zero (slitPlane_of_re_pos
    (Complex.add_re _ _ ▸ Complex.ofReal_re a ▸ add_pos (show 0 < w.re from hw) ha))

private theorem normSq_cayley_diff (a : ℝ) (w : ℂ) :
    ‖w + (a : ℂ)‖ ^ 2 - ‖w - (a : ℂ)‖ ^ 2 = 4 * a * w.re :=
  calc
    _ = Complex.normSq (w + (a : ℂ)) - Complex.normSq (w - (a : ℂ)) :=
      congrArg₂ (· - ·) (Complex.sq_norm _) (Complex.sq_norm _)
    _ = (w.re + a) ^ 2 + w.im ^ 2 - ((w.re - a) ^ 2 + w.im ^ 2) := by
      simp [Complex.normSq_apply, pow_two]
    _ = _ := by ring

private theorem cayley_mapsTo {a : ℝ} (ha : 0 < a) :
    MapsTo (cayley (a : ℂ)) rightHalfPlane unitDisk :=
  fun w hw =>
    mem_unitDisk.mpr (show ‖(w - (a : ℂ)) / (w + a)‖ < 1 from
      norm_div (w - (a : ℂ)) (w + a) ▸ (div_lt_one (norm_pos_iff.mpr (add_real_ne_zero ha hw))).mpr
        ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (sub_pos.mp (normSq_cayley_diff a w ▸
            mul_pos (mul_pos (by norm_num) ha) (show 0 < w.re from hw)))))

private theorem inverseCayley_re (a : ℝ) (z : ℂ) :
    (inverseCayley (a : ℂ) z).re = a * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 :=
  have h : ((1 + z : ℂ).re * (1 - z).re + (1 + z).im * (1 - z).im) = 1 - ‖z‖ ^ 2 :=
    calc
      _ = (1 + z.re) * (1 - z.re) + z.im * (-z.im) := by simp
      _ = 1 - (z.re * z.re + z.im * z.im) := by ring
      _ = 1 - Complex.normSq z := congrArg (1 - ·) (Complex.normSq_apply z).symm
      _ = _ := congrArg (1 - ·) (Complex.sq_norm z).symm
  calc
    _ = a * ((1 + z) / (1 - z)).re := by simp [inverseCayley, Complex.mul_re]
    _ = _ := by rw [Complex.div_re, ← add_div, h, ← Complex.sq_norm, mul_div_assoc]

private theorem inverseCayley_mapsTo {a : ℝ} (ha : 0 < a) :
    MapsTo (inverseCayley (a : ℂ)) unitDisk rightHalfPlane :=
  fun z hz => show 0 < (inverseCayley (a : ℂ) z).re from
    inverseCayley_re a z ▸
      div_pos (mul_pos ha (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr
        (mem_unitDisk.mp hz) |>.trans_le (by norm_num)))) (pow_pos
          (norm_pos_iff.mpr (one_sub_ne_zero hz)) 2)

def forwardAffine (d : InitialData) (z : ℂ) : ℂ :=
  (d.forwardRate : ℂ) * (z + d.halfWidth)

/-- The holomorphic forward coordinate on the half-strip. -/
def forwardCoordinate (d : InitialData) (z : ℂ) : ℂ :=
  cayley (baseSinh : ℂ) (Complex.sinh (forwardAffine d z))

private theorem forwardAffine_mem (d : InitialData) (z : ℂ) :
    forwardAffine d z ∈ sinhStrip ↔ z ∈ forwardDomain d :=
  have hre : (forwardAffine d z).re = d.forwardRate * (z.re + d.halfWidth) := by
    simp [forwardAffine, Complex.mul_re]
  have him : (forwardAffine d z).im = d.forwardRate * z.im := by
    simp [forwardAffine, Complex.mul_im]
  have hpos : 0 < d.forwardRate * (z.re + d.halfWidth) ↔ -d.halfWidth < z.re :=
    (mul_pos_iff_of_pos_left d.forwardRate_pos).trans
      ⟨fun h => by linarith, fun h => by linarith⟩
  have hwidth : |d.forwardRate * z.im| < Real.pi / 2 ↔ |z.im| < d.halfWidth := by
    rw [abs_mul, abs_of_pos d.forwardRate_pos, ← d.forwardRate_mul_width,
      mul_lt_mul_iff_right₀ d.forwardRate_pos]
  show (0 < (forwardAffine d z).re ∧ |(forwardAffine d z).im| < Real.pi / 2) ↔
    (-d.halfWidth < z.re ∧ |z.im| < d.halfWidth) from hre.symm ▸ him.symm ▸ and_congr hpos hwidth

private theorem forwardAffine_inverse (d : InitialData) (w : ℂ) :
    forwardAffine d (w / (d.forwardRate : ℂ) - d.halfWidth) = w :=
  calc
    _ = (d.forwardRate : ℂ) * (w / (d.forwardRate : ℂ)) :=
      congrArg ((d.forwardRate : ℂ) * ·) (sub_add_cancel _ _)
    _ = _ := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr d.forwardRate_pos.ne')

theorem forwardCoordinate_maps (d : InitialData) :
    MapsTo (forwardCoordinate d) (forwardDomain d) unitDisk :=
  fun z hz => cayley_mapsTo baseSinh_pos
    (sinh_mem_rightHalfPlane ((forwardAffine_mem d z).2 hz))

theorem forwardInverse_maps (d : InitialData) :
    MapsTo (Chart.forward.inverse d) unitDisk (forwardDomain d) :=
  fun _ hz => (forwardAffine_mem d _).mp
    ((forwardAffine_inverse d _).symm ▸ complexArsinh_mem_sinhStrip
      (inverseCayley_mapsTo baseSinh_pos hz))

theorem forwardInverse_leftInv (d : InitialData) :
    LeftInvOn (Chart.forward.inverse d) (forwardCoordinate d) (forwardDomain d) :=
  fun z hz =>
    have hs := (forwardAffine_mem d z).mpr hz
    have hc := inverseCayley_cayley (Complex.ofReal_ne_zero.mpr baseSinh_pos.ne')
      (add_real_ne_zero baseSinh_pos (sinh_mem_rightHalfPlane hs))
    show complexArsinh (inverseCayley (baseSinh : ℂ) (forwardCoordinate d z)) /
        (d.forwardRate : ℂ) - d.halfWidth = z from
      calc
        _ = forwardAffine d z / (d.forwardRate : ℂ) - d.halfWidth := by
          rw [forwardCoordinate, hc, complexArsinh_sinh hs]
        _ = z := show (d.forwardRate : ℂ) * (z + d.halfWidth) /
            (d.forwardRate : ℂ) - d.halfWidth = z by
              field [Complex.ofReal_ne_zero.mpr d.forwardRate_pos.ne']

theorem forwardInverse_rightInv (d : InitialData) :
    RightInvOn (Chart.forward.inverse d) (forwardCoordinate d) unitDisk :=
  fun z hz =>
    have hw := inverseCayley_mapsTo baseSinh_pos hz
    have he : forwardAffine d (Chart.forward.inverse d z) =
        complexArsinh (inverseCayley (baseSinh : ℂ) z) := forwardAffine_inverse d _
    show forwardCoordinate d (Chart.forward.inverse d z) = z by
      rw [forwardCoordinate, he, sinh_complexArsinh (arsinh_log_arg_pos_right hw),
        cayley_inverseCayley (Complex.ofReal_ne_zero.mpr baseSinh_pos.ne') (one_sub_ne_zero hz)]

theorem forwardCoordinate_bijOn (d : InitialData) :
    BijOn (forwardCoordinate d) (forwardDomain d) unitDisk :=
  ⟨forwardCoordinate_maps d, (forwardInverse_leftInv d).injOn,
    fun z hz => ⟨Chart.forward.inverse d z, forwardInverse_maps d hz, forwardInverse_rightInv d hz⟩⟩

private theorem ofReal_cayley (a w : ℝ) : ((cayley a w : ℝ) : ℂ) = cayley (a : ℂ) w :=
  by simp [cayley, Complex.ofReal_div]

private theorem ofReal_inverseCayley (a z : ℝ) :
    ((inverseCayley a z : ℝ) : ℂ) = inverseCayley (a : ℂ) z :=
  by simp [inverseCayley, Complex.ofReal_div]

private theorem inverseCayley_real_pos {a z : ℝ} (ha : 0 < a) (hz : z ∈ Ioo (-1) 1) :
    0 < inverseCayley a z :=
  mul_pos ha (div_pos (by linarith [hz.1]) (sub_pos.mpr hz.2))

private theorem cayley_real_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (cayley a) (Ioi 0) :=
  fun w hw v hv hlt =>
    have hw' : 0 < w + a := add_pos hw ha
    have hv' : 0 < v + a := add_pos hv ha
    have h := div_lt_div_of_pos_left (show 0 < 2 * a by positivity) hw'
      (add_lt_add_left hlt a)
    by linarith [cayley_gap hw'.ne', cayley_gap hv'.ne']

private theorem cayley_real_bijOn {a : ℝ} (ha : 0 < a) :
    BijOn (cayley a) (Ioi 0) (Ioo (-1) 1) :=
  ⟨fun w hw =>
    have hw' : 0 < w + a := add_pos hw ha
    have h₁ := cayley_numerator hw'.ne'
    have h₂ := cayley_gap hw'.ne'
    ⟨by linarith [div_pos (mul_pos two_pos (show 0 < w from hw)) hw'],
      by linarith [div_pos (mul_pos two_pos ha) hw']⟩,
    (cayley_real_strictMono ha).injOn,
    fun z hz => ⟨inverseCayley a z, inverseCayley_real_pos ha hz,
      cayley_inverseCayley ha.ne' (sub_pos.mpr hz.2).ne'⟩⟩

private theorem tanh_eq_cayley (u : ℝ) : Real.tanh u = cayley 1 (Real.exp (2 * u)) :=
  have he := Real.exp_pos u
  have h := Real.exp_add u u
  calc
    Real.tanh u = (Real.exp u - (Real.exp u)⁻¹) / (Real.exp u + (Real.exp u)⁻¹) := by
      rw [Real.tanh_eq, Real.exp_neg]
    _ = (Real.exp u * Real.exp u - 1) / (Real.exp u * Real.exp u + 1) := by
      field [he.ne']
    _ = _ := by rw [cayley, two_mul, h]

private theorem forwardSinh_strictMono (d : InitialData) :
    StrictMono (fun x : ℝ => Real.sinh (d.forwardRate * (x + d.halfWidth))) :=
  fun _ _ hx => Real.sinh_lt_sinh.mpr
    (mul_lt_mul_of_pos_left (add_lt_add_left hx _) d.forwardRate_pos)

private theorem forwardSinh_bijOn (d : InitialData) :
    BijOn (fun x : ℝ => Real.sinh (d.forwardRate * (x + d.halfWidth)))
      (Chart.forward.domain d) (Ioi 0) :=
  ⟨fun x hx => Real.sinh_pos_iff.mpr
      (mul_pos d.forwardRate_pos (show 0 < x + d.halfWidth by linarith
        [show -d.halfWidth < x from hx])),
    (forwardSinh_strictMono d).injective.injOn,
    fun w hw =>
      let u := Real.arsinh w / d.forwardRate
      have hu : 0 < u := div_pos (Real.arsinh_pos_iff.mpr hw) d.forwardRate_pos
      have he : d.forwardRate * ((u - d.halfWidth) + d.halfWidth) = Real.arsinh w :=
        (congrArg (d.forwardRate * ·) (sub_add_cancel _ _)).trans
          (mul_div_cancel₀ _ d.forwardRate_pos.ne')
      ⟨u - d.halfWidth, (show -d.halfWidth < u - d.halfWidth by linarith),
        show Real.sinh (d.forwardRate * ((u - d.halfWidth) + d.halfWidth)) = w from
          he ▸ Real.sinh_arsinh w⟩⟩

private def bilateralExp (d : InitialData) (x : ℝ) : ℝ :=
  Real.exp (2 * (Real.sinh (d.growthRate * x) / d.stretchedScale))

private theorem bilateralExp_strictMono (d : InitialData) : StrictMono (bilateralExp d) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right
      (Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left h d.growthRate_pos)) d.stretchedScale_pos)
    two_pos)

private theorem bilateralExp_bijOn (d : InitialData) :
    BijOn (bilateralExp d) univ (Ioi 0) :=
  ⟨fun _ _ => Real.exp_pos _, (bilateralExp_strictMono d).injective.injOn, fun w hw =>
    let τ := d.stretchedScale * (Real.log w / 2)
    let x := Real.arsinh τ / d.growthRate
    have hx : d.growthRate * x = Real.arsinh τ := mul_div_cancel₀ _ d.growthRate_pos.ne'
    have ht : 2 * (τ / d.stretchedScale) = Real.log w :=
      show 2 * (d.stretchedScale * (Real.log w / 2) / d.stretchedScale) = _ by
        field [d.stretchedScale_pos.ne']
    ⟨x, mem_univ _, show bilateralExp d x = w by
      rw [bilateralExp, hx, Real.sinh_arsinh, ht, Real.exp_log hw]⟩⟩

private theorem bilateral_eq_exp (d : InitialData) :
    Chart.bilateral.coordinate d = fun x => cayley 1 (bilateralExp d x) :=
  funext fun _ => tanh_eq_cayley _

theorem Chart.coordinate_bijOn (chart : Chart) (d : InitialData) :
    BijOn (chart.coordinate d) (chart.domain d) (Ioo (-1) 1) :=
  match chart with
  | .forward => (cayley_real_bijOn baseSinh_pos).comp (forwardSinh_bijOn d)
  | .bilateral => (bilateral_eq_exp d).symm ▸ (cayley_real_bijOn zero_lt_one).comp
      (bilateralExp_bijOn d)

theorem Chart.coordinate_strictMonoOn (chart : Chart) (d : InitialData) :
    StrictMonoOn (chart.coordinate d) (chart.domain d) :=
  match chart with
  | .forward => (cayley_real_strictMono baseSinh_pos).comp
      ((forwardSinh_strictMono d).strictMonoOn _) (forwardSinh_bijOn d).mapsTo
  | .bilateral => (bilateral_eq_exp d).symm ▸ (cayley_real_strictMono zero_lt_one).comp
      ((bilateralExp_strictMono d).strictMonoOn _) (bilateralExp_bijOn d).mapsTo

theorem Chart.coordinate_zero (chart : Chart) (d : InitialData) : chart.coordinate d 0 = 0 :=
  match chart with
  | .forward => by simp [Chart.coordinate, d.forwardRate_mul_width, baseSinh, cayley]
  | .bilateral => by simp [Chart.coordinate]

theorem Chart.nonneg_subset_domain (chart : Chart) (d : InitialData) :
    Ici 0 ⊆ chart.domain d :=
  match chart with
  | .forward => fun _ hx => (neg_lt_zero.mpr d.halfWidth_pos).trans_le hx
  | .bilateral => subset_univ _

theorem Chart.coordinate_nonneg_image (chart : Chart) (d : InitialData) :
    chart.coordinate d '' Ici 0 = Ico 0 1 :=
  have h0 := chart.nonneg_subset_domain d (show 0 ∈ Ici (0 : ℝ) from le_rfl)
  have hb := chart.coordinate_bijOn d
  have hm := (chart.coordinate_strictMonoOn d).monotoneOn
  Subset.antisymm
    (fun _ ⟨x, hx, he⟩ => he ▸
      ⟨(chart.coordinate_zero d) ▸ hm h0 (chart.nonneg_subset_domain d hx) hx,
        (hb.mapsTo (chart.nonneg_subset_domain d hx)).2⟩)
    (fun z hz =>
      match hb.surjOn (show z ∈ Ioo (-1) 1 from ⟨(by norm_num : (-1 : ℝ) < 0).trans_le hz.1, hz.2⟩)
      with
      | ⟨x, hx, he⟩ => ⟨x, le_of_not_gt (fun h =>
          (not_lt_of_ge hz.1) (he ▸ chart.coordinate_zero d ▸
            chart.coordinate_strictMonoOn d hx h0 h)), he⟩)

theorem Chart.coordinate_continuous (chart : Chart) (d : InitialData) :
    ContinuousOn (chart.coordinate d) (chart.domain d) :=
  match chart with
  | .forward => fun x hx =>
      have hw := (forwardSinh_bijOn d).mapsTo hx
      have hn : Real.sinh (d.forwardRate * (x + d.halfWidth)) + baseSinh ≠ 0 :=
        (add_pos hw baseSinh_pos).ne'
      (show ContinuousAt
          (fun x => (Real.sinh (d.forwardRate * (x + d.halfWidth)) - baseSinh) /
            (Real.sinh (d.forwardRate * (x + d.halfWidth)) + baseSinh)) x by
        fun_prop (disch := exact hn)).continuousWithinAt
  | .bilateral =>
      have hu : Continuous (fun x => Real.sinh (d.growthRate * x) / d.stretchedScale) :=
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _
      have htan : Continuous Real.tanh :=
        (funext Real.tanh_eq_sinh_div_cosh).symm ▸
          Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
      (htan.comp hu).continuousOn

theorem Chart.coordinate_mem_unitDisk (chart : Chart) (d : InitialData) {x : ℝ}
    (hx : x ∈ chart.domain d) : (chart.coordinate d x : ℂ) ∈ unitDisk :=
  mem_unitDisk.mpr (by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      abs_lt.mpr ((chart.coordinate_bijOn d).mapsTo hx))

theorem stretchedInverse_ofReal (d : InitialData) (τ : ℝ) :
    stretchedInverse d (τ : ℂ) = (Real.arsinh τ / d.growthRate : ℝ) :=
  by simp [stretchedInverse, complexArsinh_ofReal, Complex.ofReal_div]

theorem stretchedInverse_sinh (d : InitialData) (x : ℝ) :
    stretchedInverse d (Real.sinh (d.growthRate * x) : ℂ) = (x : ℂ) := by
  rw [stretchedInverse_ofReal, Real.arsinh_sinh, mul_div_cancel_left₀ _ d.growthRate_pos.ne']

theorem hasDerivAt_stretchedInverse (d : InitialData) {τ : ℂ} (hτ : τ ∈ stretchedDomain d) :
    HasDerivAt (stretchedInverse d)
      ((principalSqrt (1 + τ ^ 2))⁻¹ / (d.growthRate : ℂ)) τ :=
  have him := (show |τ.im| < d.stretchedWidth from hτ).trans
    (d.stretchedWidth_lt_half.trans (by norm_num : (1 : ℝ) / 2 < 1))
  (hasDerivAt_complexArsinh_strip him).div_const (d.growthRate : ℂ)

/-- The inverse strip map before undoing the stretched time. -/
def stretchedTime (d : InitialData) (z : ℂ) : ℂ :=
  (d.stretchedScale : ℂ) * complexArtanh z

theorem ofReal_mem_stretchedDomain (d : InitialData) (x : ℝ) :
    (x : ℂ) ∈ stretchedDomain d :=
  by simpa only [stretchedDomain, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using
    d.stretchedWidth_pos

private theorem stretchedTime_im (d : InitialData) (z : ℂ) :
    (stretchedTime d z).im = d.stretchedScale / 2 * (Complex.log (inverseCayley 1 z)).im :=
  calc
    _ = d.stretchedScale * ((Complex.log (inverseCayley 1 z)).im / 2) := by
      simp [stretchedTime, complexArtanh, Complex.mul_im, Complex.div_ofNat_im]
    _ = _ := by ring

theorem stretchedTime_mem (d : InitialData) {z : ℂ} (hz : z ∈ unitDisk) :
    stretchedTime d z ∈ stretchedDomain d :=
  have hw := inverseCayley_mapsTo (show 0 < (1 : ℝ) from one_pos) hz
  have h := log_im_lt_half_pi (show 0 < (inverseCayley (1 : ℂ) z).re by exact hw)
  show |(stretchedTime d z).im| < d.stretchedWidth from
    calc
      |(stretchedTime d z).im| =
          d.stretchedScale / 2 * |(Complex.log (inverseCayley 1 z)).im| := by
        rw [stretchedTime_im, abs_mul,
          abs_of_pos (div_pos d.stretchedScale_pos two_pos)]
      _ < d.stretchedScale / 2 * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left h (div_pos d.stretchedScale_pos two_pos)
      _ = d.stretchedWidth :=
        show (4 * d.stretchedWidth / Real.pi) / 2 * (Real.pi / 2) = _ by
          field [Real.pi_ne_zero]

/-- The holomorphic coordinate on the strip of stretched times. -/
def stretchedCoordinate (d : InitialData) (τ : ℂ) : ℂ :=
  Complex.tanh (τ / (d.stretchedScale : ℂ))

private theorem stretchedCoordinate_eq_cayley (d : InitialData) (τ : ℂ) :
    stretchedCoordinate d τ = cayley 1 (Complex.exp (2 * (τ / (d.stretchedScale : ℂ)))) :=
  let u := τ / (d.stretchedScale : ℂ)
  have he := Complex.exp_ne_zero u
  calc
    Complex.tanh u = (Complex.exp u - (Complex.exp u)⁻¹) /
        (Complex.exp u + (Complex.exp u)⁻¹) := by
      rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh,
        div_div_div_cancel_right₀ two_ne_zero, Complex.exp_neg]
    _ = (Complex.exp u * Complex.exp u - 1) / (Complex.exp u * Complex.exp u + 1) := by
      calc
        _ = ((Complex.exp u * Complex.exp u - 1) / Complex.exp u) /
            ((Complex.exp u * Complex.exp u + 1) / Complex.exp u) := by
          simp only [sub_div, add_div, mul_div_cancel_right₀ _ he, one_div]
        _ = _ := div_div_div_cancel_right₀ he _ _
    _ = _ := by rw [cayley, two_mul, Complex.exp_add]

private theorem stretchedExponent_im (d : InitialData) {τ : ℂ} (hτ : τ ∈ stretchedDomain d) :
    |(2 * (τ / (d.stretchedScale : ℂ))).im| < Real.pi / 2 :=
  calc
    _ = 2 * |τ.im| / d.stretchedScale := by
      simp [Complex.mul_im, Complex.div_ofReal_im, abs_mul, abs_div,
        abs_of_pos d.stretchedScale_pos, mul_div_assoc]
    _ < 2 * d.stretchedWidth / d.stretchedScale :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hτ two_pos) d.stretchedScale_pos
    _ = _ := show 2 * d.stretchedWidth / (4 * d.stretchedWidth / Real.pi) = _ by
      field [d.stretchedWidth_pos.ne', Real.pi_ne_zero]

private theorem stretchedExp_mem (d : InitialData) {τ : ℂ} (hτ : τ ∈ stretchedDomain d) :
    Complex.exp (2 * (τ / (d.stretchedScale : ℂ))) ∈ rightHalfPlane :=
  show 0 < (Complex.exp _).re from Complex.exp_re _ ▸
    mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (stretchedExponent_im d hτ)))

theorem stretchedCoordinate_maps (d : InitialData) :
    MapsTo (stretchedCoordinate d) (stretchedDomain d) unitDisk :=
  fun τ hτ => stretchedCoordinate_eq_cayley d τ ▸
    cayley_mapsTo one_pos (stretchedExp_mem d hτ)

theorem stretchedTime_leftInv (d : InitialData) :
    LeftInvOn (stretchedTime d) (stretchedCoordinate d) (stretchedDomain d) :=
  fun τ hτ =>
    have h := abs_lt.mp (stretchedExponent_im d hτ)
    have hlog := Complex.log_exp (by linarith [h.1, Real.pi_pos])
      (by linarith [h.2, Real.pi_pos])
    have hn := add_real_ne_zero one_pos (stretchedExp_mem d hτ)
    calc
      stretchedTime d (stretchedCoordinate d τ) =
          (d.stretchedScale : ℂ) * (2 * (τ / (d.stretchedScale : ℂ)) / 2) := by
        rw [stretchedCoordinate_eq_cayley, stretchedTime, complexArtanh,
          inverseCayley_cayley one_ne_zero (by simpa only [Complex.ofReal_one] using hn), hlog]
      _ = τ := by field [Complex.ofReal_ne_zero.mpr d.stretchedScale_pos.ne']

theorem stretchedTime_rightInv (d : InitialData) :
    RightInvOn (stretchedTime d) (stretchedCoordinate d) unitDisk :=
  fun z hz =>
    have hw := inverseCayley_mapsTo one_pos hz
    have hn : inverseCayley (1 : ℂ) z ≠ 0 := slitPlane_ne_zero (slitPlane_of_re_pos
      (by simpa only [Complex.ofReal_one] using
        (show 0 < (inverseCayley ((1 : ℝ) : ℂ) z).re from hw)))
    have he : 2 * (stretchedTime d z / (d.stretchedScale : ℂ)) =
        Complex.log (inverseCayley 1 z) := by
      unfold stretchedTime complexArtanh
      field [Complex.ofReal_ne_zero.mpr d.stretchedScale_pos.ne']
    show stretchedCoordinate d (stretchedTime d z) = z by
      rw [stretchedCoordinate_eq_cayley, he, Complex.exp_log hn,
        cayley_inverseCayley one_ne_zero (one_sub_ne_zero hz)]

theorem stretchedCoordinate_bijOn (d : InitialData) :
    BijOn (stretchedCoordinate d) (stretchedDomain d) unitDisk :=
  ⟨stretchedCoordinate_maps d, (stretchedTime_leftInv d).injOn,
    fun z hz => ⟨stretchedTime d z, stretchedTime_mem d hz, stretchedTime_rightInv d hz⟩⟩

theorem stretchedCoordinate_differentiable (d : InitialData) :
    DifferentiableOn ℂ (stretchedCoordinate d) (stretchedDomain d) :=
  fun τ hτ =>
    have hn : Complex.exp (2 * (τ / (d.stretchedScale : ℂ))) + 1 ≠ 0 :=
      add_real_ne_zero one_pos (stretchedExp_mem d hτ)
    (show DifferentiableAt ℂ (stretchedCoordinate d) τ by
      rw [show stretchedCoordinate d = _ from funext (stretchedCoordinate_eq_cayley d)]
      unfold cayley
      fun_prop (disch := exact hn)).differentiableWithinAt

private theorem inverseCayley_differentiable (a : ℂ) {z : ℂ} (hz : z ∈ unitDisk) :
    DifferentiableAt ℂ (inverseCayley a) z := by
  unfold inverseCayley
  fun_prop (disch := exact one_sub_ne_zero hz)

private theorem stretchedTime_differentiableAt (d : InitialData) {z : ℂ} (hz : z ∈ unitDisk) :
    DifferentiableAt ℂ (stretchedTime d) z :=
  have hw := inverseCayley_mapsTo (show 0 < (1 : ℝ) from one_pos) hz
  have hlog := (Complex.hasDerivAt_log (slitPlane_of_re_pos
    (show 0 < (inverseCayley (1 : ℂ) z).re from hw))).differentiableAt.comp z
      (inverseCayley_differentiable 1 hz)
  (hlog.div_const 2).const_mul (d.stretchedScale : ℂ)

theorem stretchedTime_differentiable (d : InitialData) :
    DifferentiableOn ℂ (stretchedTime d) unitDisk :=
  fun _ hz => (stretchedTime_differentiableAt d hz).differentiableWithinAt

theorem Chart.inverse_differentiable (chart : Chart) (d : InitialData) :
    DifferentiableOn ℂ (chart.inverse d) unitDisk :=
  match chart with
  | .forward => fun z hz =>
      have hw := inverseCayley_mapsTo baseSinh_pos hz
      have h := (hasDerivAt_complexArsinh_right hw).differentiableAt.comp z
        (inverseCayley_differentiable _ hz)
      (h.div_const (d.forwardRate : ℂ) |>.sub_const (d.halfWidth : ℂ)).differentiableWithinAt
  | .bilateral => fun z hz =>
      ((hasDerivAt_stretchedInverse d (stretchedTime_mem d hz)).differentiableAt.comp z
        (stretchedTime_differentiableAt d hz)).differentiableWithinAt

theorem forwardCoordinate_differentiable (d : InitialData) :
    DifferentiableOn ℂ (forwardCoordinate d) (forwardDomain d) :=
  fun z hz =>
    have hn := add_real_ne_zero baseSinh_pos
      (sinh_mem_rightHalfPlane ((forwardAffine_mem d z).mpr hz))
    (show DifferentiableAt ℂ
      (fun z => (Complex.sinh ((d.forwardRate : ℂ) * (z + d.halfWidth)) - baseSinh) /
        (Complex.sinh ((d.forwardRate : ℂ) * (z + d.halfWidth)) + baseSinh)) z by
      fun_prop (disch := exact hn)).differentiableWithinAt

theorem stretchedTime_coordinate (d : InitialData) (x : ℝ) :
    stretchedTime d (Chart.bilateral.coordinate d x : ℂ) =
      (Real.sinh (d.growthRate * x) : ℂ) :=
  by simpa only [stretchedCoordinate, Chart.coordinate, Complex.ofReal_div, Complex.ofReal_tanh]
    using! stretchedTime_leftInv d (ofReal_mem_stretchedDomain d (Real.sinh (d.growthRate * x)))

theorem Chart.realInverse (chart : Chart) (d : InitialData) {x : ℝ}
    (hx : x ∈ chart.domain d) : chart.inverse d (chart.coordinate d x : ℂ) = (x : ℂ) :=
  match chart with
  | .forward =>
      have hx' : (x : ℂ) ∈ forwardDomain d :=
        ⟨(Complex.ofReal_re x).symm ▸ (show -d.halfWidth < x from hx),
          by simp [d.halfWidth_pos]⟩
      have hc : (Chart.forward.coordinate d x : ℂ) = forwardCoordinate d (x : ℂ) := by
        simp [Chart.coordinate, forwardCoordinate, forwardAffine, ofReal_cayley]
      hc ▸ forwardInverse_leftInv d hx'
  | .bilateral =>
      show stretchedInverse d (stretchedTime d (Chart.bilateral.coordinate d x : ℂ)) = (x : ℂ) by
        rw [stretchedTime_coordinate, stretchedInverse_sinh]

theorem Chart.inverse_zero (chart : Chart) (d : InitialData) : chart.inverse d 0 = 0 :=
  by simpa only [chart.coordinate_zero, Complex.ofReal_zero] using
    chart.realInverse d (chart.nonneg_subset_domain d (show (0 : ℝ) ∈ Ici 0 from le_rfl))

theorem Chart.inverse_shift_angle (chart : Chart) (d : InitialData) (m : ℤ) :
    chart.inverse {d with angle := d.angle + m * (2 * Real.pi)} = chart.inverse d := by
  let shifted : InitialData := {d with angle := d.angle + m * (2 * Real.pi)}
  have hP : shifted.forwardSpeed = d.forwardSpeed := by
    simp [shifted, InitialData.forwardSpeed, Real.cos_add_int_mul_two_pi]
  cases chart with
  | forward =>
      have hwidth : shifted.halfWidth = d.halfWidth := by
        unfold InitialData.halfWidth
        rw [show shifted.damping = d.damping from rfl, hP]
      have hrate : shifted.forwardRate = d.forwardRate :=
        congrArg (fun δ : ℝ => Real.pi / (2 * δ)) hwidth
      exact funext fun z => congrArg₂
        (fun k δ : ℝ => complexArsinh (inverseCayley (baseSinh : ℂ) z) / (k : ℂ) - (δ : ℂ))
        hrate hwidth
  | bilateral => rfl

private theorem circleRatio_pos {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    0 < circleRatio ρ :=
  div_pos (by linarith) (sub_pos.mpr hρ₁)

theorem Chart.circleBound_pos (chart : Chart) (d : InitialData) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) : 0 < chart.circleBound d ρ :=
  have hratio : 1 ≤ circleRatio ρ :=
    (le_div_iff₀ (sub_pos.mpr hρ₁)).mpr (by linarith)
  match chart with
  | .forward =>
      have harg : 1 ≤ 1 + 2 * baseSinh * circleRatio ρ :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two baseSinh_pos.le)
          (circleRatio_pos hρ₀ hρ₁).le)
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg
        (div_nonneg (Real.sqrt_nonneg _) d.forwardRate_pos.le) (Real.log_nonneg harg))
  | .bilateral =>
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg
        (div_nonneg (mul_nonneg (by positivity) d.stretchedScale_pos.le) d.growthRate_pos.le)
        (Real.log_nonneg hratio))

private theorem circle_ratio_bounds {z : ℂ} {ρ : ℝ} (hz : ‖z‖ = ρ) (hρ : ρ < 1) :
    (circleRatio ρ)⁻¹ ≤ ‖(1 + z) / (1 - z)‖ ∧
      ‖(1 + z) / (1 - z)‖ ≤ circleRatio ρ :=
  have hρ₀ : 0 ≤ ρ := hz ▸ norm_nonneg z
  have hp : 1 - ρ ≤ ‖1 + z‖ :=
    by simpa only [norm_one, norm_neg, sub_neg_eq_add, hz] using norm_sub_norm_le (1 : ℂ) (-z)
  have hm : 1 - ρ ≤ ‖1 - z‖ :=
    by simpa only [norm_one, hz] using norm_sub_norm_le (1 : ℂ) z
  have hP : ‖1 + z‖ ≤ 1 + ρ :=
    by simpa only [norm_one, hz] using norm_add_le (1 : ℂ) z
  have hM : ‖1 - z‖ ≤ 1 + ρ :=
    by simpa only [norm_one, hz] using norm_sub_le (1 : ℂ) z
  have hD := (sub_pos.mpr hρ).trans_le hm
  ⟨calc
    (circleRatio ρ)⁻¹ = (1 - ρ) / (1 + ρ) := inv_div _ _
    _ ≤ (1 - ρ) / ‖1 - z‖ := div_le_div_of_nonneg_left (sub_nonneg.mpr hρ.le) hD hM
    _ ≤ ‖1 + z‖ / ‖1 - z‖ := div_le_div_of_nonneg_right hp hD.le
    _ = _ := (norm_div _ _).symm,
   calc
    ‖(1 + z) / (1 - z)‖ = ‖1 + z‖ / ‖1 - z‖ := norm_div _ _
    _ ≤ (1 + ρ) / ‖1 - z‖ := div_le_div_of_nonneg_right hP hD.le
    _ ≤ circleRatio ρ := div_le_div_of_nonneg_left (by linarith) (sub_pos.mpr hρ) hm⟩

theorem forwardInverse_re_bound (d : InitialData) {z : ℂ} {ρ : ℝ}
    (hz : ‖z‖ = ρ) (hρ : ρ < 1) :
    max 0 (Chart.forward.inverse d z).re ≤
      Real.log (1 + 2 * baseSinh * circleRatio ρ) / d.forwardRate :=
  let w := inverseCayley (baseSinh : ℂ) z
  let s := principalSqrt (1 + w ^ 2)
  have hρ₀ : 0 ≤ ρ := hz ▸ norm_nonneg z
  have hw : 0 < w.re := inverseCayley_mapsTo baseSinh_pos (mem_unitDisk.mpr (hz ▸ hρ))
  have hw₁ : ‖w‖ ≤ baseSinh * circleRatio ρ := by
    simpa [w, inverseCayley, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos baseSinh_pos] using mul_le_mul_of_nonneg_left (circle_ratio_bounds hz hρ).2
        baseSinh_pos.le
  have hs : ‖s‖ ≤ 1 + ‖w‖ :=
    (principalSqrt_norm _).trans_le ((Real.sqrt_le_left (by positivity)).mpr
      (calc
        ‖1 + w ^ 2‖ ≤ 1 + ‖w‖ ^ 2 :=
          (norm_add_le (1 : ℂ) (w ^ (2 : ℕ))).trans_eq
            (congrArg₂ (· + ·) norm_one (Complex.norm_pow w 2))
        _ ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]))
  have hv : 0 < ‖w + s‖ := norm_pos_iff.mpr
    (slitPlane_ne_zero (slitPlane_of_re_pos (arsinh_log_arg_pos_right hw)))
  have hlog : (complexArsinh w).re ≤ Real.log (1 + 2 * baseSinh * circleRatio ρ) :=
    Complex.log_re (w + s) ▸ Real.log_le_log hv
      ((norm_add_le w s).trans (by linarith [hs, hw₁]))
  have hlog₀ : 0 ≤ Real.log (1 + 2 * baseSinh * circleRatio ρ) :=
    Real.log_nonneg (by
      linarith [mul_nonneg (mul_nonneg zero_le_two baseSinh_pos.le)
        (circleRatio_pos hρ₀ hρ).le])
  have hre : (Chart.forward.inverse d z).re = (complexArsinh w).re / d.forwardRate -
      d.halfWidth := by simp [Chart.inverse, w]
  max_le (div_nonneg hlog₀ d.forwardRate_pos.le)
    (hre ▸ ((sub_le_self _ d.halfWidth_pos.le).trans
      (div_le_div_of_nonneg_right hlog d.forwardRate_pos.le)))

theorem stretchedTime_re_bound (d : InitialData) {z : ℂ} {ρ : ℝ}
    (hz : ‖z‖ = ρ) (hρ : ρ < 1) :
    |(stretchedTime d z).re| ≤ d.stretchedScale / 2 * Real.log (circleRatio ρ) :=
  let w := inverseCayley (1 : ℂ) z
  have hd : 0 < circleRatio ρ := circleRatio_pos (hz ▸ norm_nonneg z) hρ
  have hr := circle_ratio_bounds hz hρ
  have hwn : ‖w‖ = ‖(1 + z) / (1 - z)‖ := by simp [w, inverseCayley]
  have hw₀ := (inv_pos.mpr hd).trans_le (hwn.symm ▸ hr.1)
  have hlog : |Real.log ‖w‖| ≤ Real.log (circleRatio ρ) := abs_le.mpr
    ⟨(Real.log_inv _).symm ▸ Real.log_le_log (inv_pos.mpr hd) (hwn.symm ▸ hr.1),
      Real.log_le_log hw₀ (hwn.symm ▸ hr.2)⟩
  calc
    |(stretchedTime d z).re| = d.stretchedScale / 2 * |Real.log ‖w‖| := by
      simp [stretchedTime, complexArtanh, w, Complex.mul_re, Complex.div_ofNat_re,
        Complex.log_re, abs_of_pos d.stretchedScale_pos, abs_mul, abs_div, mul_div_assoc,
        div_mul_eq_mul_div, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg d.stretchedScale_pos.le zero_le_two)

theorem one_add_ne_zero {z : ℂ} (hz : z ∈ unitDisk) : 1 + z ≠ 0 :=
  fun h =>
    have he : z = -1 := eq_neg_of_add_eq_zero_right h
    (lt_irrefl (1 : ℝ)) (by simpa only [he, norm_neg, norm_one] using mem_unitDisk.mp hz)

theorem one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ unitDisk) : 1 - z ^ 2 ≠ 0 :=
  (show (1 - z) * (1 + z) = 1 - z ^ 2 by ring) ▸
    mul_ne_zero (one_sub_ne_zero hz) (one_add_ne_zero hz)

theorem complexArtanh_neg {z : ℂ} (hz : z ∈ unitDisk) :
    complexArtanh (-z) = -complexArtanh z :=
  have hpos : 0 < (inverseCayley (1 : ℂ) z).re := inverseCayley_mapsTo one_pos hz
  have hinv : inverseCayley 1 (-z) = (inverseCayley 1 z)⁻¹ := by
    simp only [inverseCayley, one_mul, inv_div, ← sub_eq_add_neg, sub_neg_eq_add]
  have harg := (Complex.arg_lt_pi_iff.mpr (Or.inl hpos.le)).ne
  by rw [complexArtanh, hinv, Complex.log_inv _ harg, complexArtanh, neg_div]

theorem hasDerivAt_inverseCayley (a : ℂ) {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt (inverseCayley a) (2 * a / (1 - z) ^ 2) z :=
  have h := (((hasDerivAt_id z).const_add (1 : ℂ)).div
    ((hasDerivAt_id z).const_sub (1 : ℂ)) (one_sub_ne_zero hz)).const_mul a
  h.congr_deriv
    (show a * ((1 * (1 - z) - (1 + z) * (-1)) / (1 - z) ^ 2) = _ by
      field [one_sub_ne_zero hz])

theorem hasDerivAt_complexArtanh {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt complexArtanh (1 - z ^ 2)⁻¹ z :=
  have hpos : 0 < (inverseCayley (1 : ℂ) z).re := inverseCayley_mapsTo
    (show (0 : ℝ) < 1 from one_pos) hz
  have h := (Complex.hasDerivAt_log (slitPlane_of_re_pos hpos)).comp z
    (hasDerivAt_inverseCayley 1 hz) |>.div_const 2
  h.congr_deriv
    (show (1 * ((1 + z) / (1 - z)))⁻¹ * (2 * 1 / (1 - z) ^ 2) / 2 = _ by
      field [one_sub_ne_zero hz, one_add_ne_zero hz, one_sub_sq_ne_zero hz])

/-- The forward square root of `(1-z)^2 + w₀^2 (1+z)^2`, with positive value at zero. -/
def forwardRoot (z : ℂ) : ℂ :=
  (1 - z) * principalSqrt (1 + inverseCayley (baseSinh : ℂ) z ^ 2)

/-- The principal square root in the bilateral inverse derivative. -/
def bilateralRoot (d : InitialData) (z : ℂ) : ℂ :=
  principalSqrt (1 + stretchedTime d z ^ 2)

theorem forwardRoot_sq {z : ℂ} (hz : z ∈ unitDisk) :
    forwardRoot z ^ 2 = (1 - z) ^ 2 + (baseSinh : ℂ) ^ 2 * (1 + z) ^ 2 :=
  calc
    _ = (1 - z) ^ 2 * (1 + inverseCayley (baseSinh : ℂ) z ^ 2) := by
      simp only [forwardRoot, mul_pow, principalSqrt_sq]
    _ = _ := show (1 - z) ^ 2 * (1 + ((baseSinh : ℂ) * ((1 + z) / (1 - z))) ^ 2) = _ by
      field [one_sub_ne_zero hz]

@[simp] theorem bilateralRoot_sq (d : InitialData) (z : ℂ) :
    bilateralRoot d z ^ 2 = 1 + stretchedTime d z ^ 2 :=
  principalSqrt_sq _

theorem hasDerivAt_forwardInverse (d : InitialData) {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt (Chart.forward.inverse d)
      ((2 * (baseSinh : ℂ)) / ((d.forwardRate : ℂ) * (1 - z) * forwardRoot z)) z :=
  let s := principalSqrt (1 + inverseCayley (baseSinh : ℂ) z ^ 2)
  have hw := inverseCayley_mapsTo baseSinh_pos hz
  have h := (((hasDerivAt_complexArsinh_right hw).comp z
    (hasDerivAt_inverseCayley (baseSinh : ℂ) hz)).div_const
      (d.forwardRate : ℂ)).sub_const (d.halfWidth : ℂ)
  h.congr_deriv
    (show s⁻¹ * (2 * (baseSinh : ℂ) / (1 - z) ^ 2) / (d.forwardRate : ℂ) =
      2 * (baseSinh : ℂ) / ((d.forwardRate : ℂ) * (1 - z) * ((1 - z) * s)) by
        simp [div_eq_mul_inv, pow_two, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc])

theorem hasDerivAt_bilateralInverse (d : InitialData) {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt (Chart.bilateral.inverse d)
      ((d.stretchedScale : ℂ) / ((d.growthRate : ℂ) * (1 - z ^ 2) * bilateralRoot d z)) z :=
  have ht := (hasDerivAt_complexArtanh hz).const_mul (d.stretchedScale : ℂ)
  have h := (hasDerivAt_stretchedInverse d (stretchedTime_mem d hz)).comp z ht
  h.congr_deriv
    (show (bilateralRoot d z)⁻¹ / (d.growthRate : ℂ) *
      ((d.stretchedScale : ℂ) * (1 - z ^ 2)⁻¹) = _ by
        simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc])

theorem forwardRoot_ne_zero {z : ℂ} (hz : z ∈ unitDisk) : forwardRoot z ≠ 0 :=
  mul_ne_zero (one_sub_ne_zero hz)
    (slitPlane_ne_zero (slitPlane_of_re_pos
      (principalSqrt_re_pos (one_add_sq_mem_slitPlane (inverseCayley_mapsTo baseSinh_pos hz)))))

theorem bilateralRoot_ne_zero (d : InitialData) {z : ℂ} (hz : z ∈ unitDisk) :
    bilateralRoot d z ≠ 0 :=
  let τ := stretchedTime d z
  have hi := (show |τ.im| < d.stretchedWidth from stretchedTime_mem d hz).trans
    (d.stretchedWidth_lt_half.trans (by norm_num : (1 : ℝ) / 2 < 1))
  have hr : 0 < (1 + τ ^ 2 : ℂ).re :=
    one_add_sq_re τ ▸ (by nlinarith [sq_abs τ.im, abs_nonneg τ.im, sq_nonneg τ.re])
  slitPlane_ne_zero (slitPlane_of_re_pos (principalSqrt_re_pos (slitPlane_of_re_pos hr)))

theorem Chart.inverse_deriv_ne_zero (chart : Chart) (d : InitialData) {z : ℂ}
    (hz : z ∈ unitDisk) : deriv (chart.inverse d) z ≠ 0 :=
  match chart with
  | .forward => (hasDerivAt_forwardInverse d hz).deriv ▸
      div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr baseSinh_pos.ne'))
        (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr d.forwardRate_pos.ne')
          (one_sub_ne_zero hz)) (forwardRoot_ne_zero hz))
  | .bilateral => (hasDerivAt_bilateralInverse d hz).deriv ▸
      div_ne_zero (Complex.ofReal_ne_zero.mpr d.stretchedScale_pos.ne')
        (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr d.growthRate_pos.ne')
          (one_sub_sq_ne_zero hz)) (bilateralRoot_ne_zero d hz))

private theorem principalSqrt_sinh_sq (u : ℝ) :
    principalSqrt (1 + (Real.sinh u : ℂ) ^ 2) = (Real.cosh u : ℂ) :=
  have hsq : 1 + (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 :=
    by exact_mod_cast (show (1 : ℝ) + Real.sinh u ^ 2 = Real.cosh u ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq u])
  hsq ▸ Complex.sq_cpow_two_inv (by simpa only [Complex.ofReal_re] using Real.cosh_pos u)

theorem forwardInverse_reciprocal_deriv (d : InitialData) {x : ℝ}
    (hx : x ∈ Chart.forward.domain d) :
    (deriv (Chart.forward.inverse d) (Chart.forward.coordinate d x : ℂ))⁻¹ =
      ((d.forwardRate * (1 - Chart.forward.coordinate d x) ^ 2 *
        Real.cosh (d.forwardRate * (x + d.halfWidth)) / (2 * baseSinh) : ℝ) : ℂ) :=
  let u := d.forwardRate * (x + d.halfWidth)
  let w := Real.sinh u
  let z := Chart.forward.coordinate d x
  have hz : (z : ℂ) ∈ unitDisk := Chart.forward.coordinate_mem_unitDisk d hx
  have hw : inverseCayley (baseSinh : ℂ) (z : ℂ) = (w : ℂ) :=
    (ofReal_cayley baseSinh w) ▸
      inverseCayley_cayley (Complex.ofReal_ne_zero.mpr baseSinh_pos.ne')
        (add_real_ne_zero baseSinh_pos (show 0 < (w : ℂ).re from
          Complex.ofReal_re w ▸ (forwardSinh_bijOn d).mapsTo hx))
  have hs : forwardRoot (z : ℂ) = (1 - (z : ℂ)) * (Real.cosh u : ℂ) :=
    by simp only [forwardRoot, hw, w, principalSqrt_sinh_sq]
  show (deriv (Chart.forward.inverse d) (z : ℂ))⁻¹ =
      ((d.forwardRate * (1 - z) ^ 2 * Real.cosh u / (2 * baseSinh) : ℝ) : ℂ) by
    simp only [(hasDerivAt_forwardInverse d hz).deriv, inv_div, hs, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat, pow_two, mul_assoc]

theorem bilateralInverse_reciprocal_deriv (d : InitialData) (x : ℝ) :
    (deriv (Chart.bilateral.inverse d) (Chart.bilateral.coordinate d x : ℂ))⁻¹ =
      ((d.growthRate * (1 - (Chart.bilateral.coordinate d x) ^ 2) *
        Real.cosh (d.growthRate * x) / d.stretchedScale : ℝ) : ℂ) :=
  let z := Chart.bilateral.coordinate d x
  have hz : (z : ℂ) ∈ unitDisk := mem_unitDisk.mpr (by
    simpa only [z, Chart.coordinate, Complex.norm_real, Real.norm_eq_abs] using
      Real.abs_tanh_lt_one _)
  have hs : bilateralRoot d (z : ℂ) = (Real.cosh (d.growthRate * x) : ℂ) :=
    by simp only [bilateralRoot, z, stretchedTime_coordinate, principalSqrt_sinh_sq]
  show (deriv (Chart.bilateral.inverse d) (z : ℂ))⁻¹ =
      ((d.growthRate * (1 - z ^ 2) * Real.cosh (d.growthRate * x) / d.stretchedScale : ℝ) : ℂ) by
    simp only [(hasDerivAt_bilateralInverse d hz).deriv, inv_div, hs, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

theorem forwardCoordinate_gap (d : InitialData) {x : ℝ} (hx : x ∈ Chart.forward.domain d) :
    1 - Chart.forward.coordinate d x =
      2 * baseSinh / (Real.sinh (d.forwardRate * (x + d.halfWidth)) + baseSinh) :=
  cayley_gap (add_pos ((forwardSinh_bijOn d).mapsTo hx) baseSinh_pos).ne'

theorem bilateralCoordinate_gap (d : InitialData) (x : ℝ) :
    1 - Chart.bilateral.coordinate d x =
      2 / (1 + Real.exp (2 * (Real.sinh (d.growthRate * x) / d.stretchedScale))) :=
  calc
    _ = 1 - cayley 1 (bilateralExp d x) := congrArg (fun f : ℝ → ℝ => 1 - f x) (bilateral_eq_exp d)
    _ = 2 * 1 / (bilateralExp d x + 1) := cayley_gap
      (show bilateralExp d x + 1 ≠ 0 from (add_pos (Real.exp_pos _) one_pos).ne')
    _ = _ := by simp [bilateralExp, add_comm]

theorem bilateralCoordinate_neg (d : InitialData) (x : ℝ) :
    Chart.bilateral.coordinate d (-x) = -Chart.bilateral.coordinate d x :=
  by simp [Chart.coordinate, mul_neg, Real.sinh_neg, Real.tanh_neg, neg_div]

theorem InitialData.stretchedScale_lt_one (d : InitialData) : d.stretchedScale < 1 :=
  (div_lt_one Real.pi_pos).mpr (by linarith [d.stretchedWidth_lt_half, Real.pi_gt_three])

theorem baseSinh_one_le : 1 ≤ baseSinh :=
  (show 1 ≤ Real.pi / 2 by linarith [Real.pi_gt_three]).trans
    (Real.self_le_sinh_iff.mpr (half_pos Real.pi_pos).le)

theorem InitialData.growthRate_lt_forwardRate (d : InitialData) : d.growthRate < d.forwardRate :=
  have hP : 0 ≤ d.forwardSpeed := Real.sqrt_nonneg _
  have hγ := d.damping_nonneg
  have hM := fieldBound_pos d.damping_nonneg hP
  have hK : d.forwardRate = 2 * Real.pi * fieldBound d.damping d.forwardSpeed :=
    show Real.pi / (2 * ((1 / (2 * fieldBound d.damping d.forwardSpeed)) / 2)) = _ by
      field [hM.ne']
  have hB : d.growthRate < fieldBound d.damping d.forwardSpeed :=
    show d.damping + 1 < (d.damping + 2) * (d.forwardSpeed + 2) by
      nlinarith [mul_nonneg hγ hP]
  hK ▸ (hB.trans_le (le_mul_of_one_le_left hM.le (by linarith [Real.pi_gt_three])))

theorem forwardInverse_neg_one (d : InitialData) :
    Chart.forward.inverse d (-1) = -(d.halfWidth : ℂ) :=
  have hw : inverseCayley (baseSinh : ℂ) (-1) = 0 := by simp [inverseCayley]
  have hA : complexArsinh 0 = 0 := by
    simpa only [Complex.ofReal_zero, Real.arsinh_zero] using complexArsinh_ofReal 0
  by simp [Chart.inverse, hw, hA]

theorem forwardInverse_analyticAt_neg_one (d : InitialData) :
    AnalyticAt ℂ (Chart.forward.inverse d) (-1) :=
  let s : Set ℂ := {z | |z.im| < 1}
  have hopen : IsOpen s := isOpen_lt Complex.continuous_im.abs continuous_const
  have hA : AnalyticAt ℂ complexArsinh 0 :=
    DifferentiableOn.analyticAt
      (fun z (hz : z ∈ s) =>
        (hasDerivAt_complexArsinh_strip hz).differentiableAt.differentiableWithinAt)
      (hopen.mem_nhds (show |(0 : ℂ).im| < 1 by simp))
  have hw : inverseCayley (baseSinh : ℂ) (-1) = 0 := by simp [inverseCayley]
  have hc : AnalyticAt ℂ (inverseCayley (baseSinh : ℂ)) (-1) := by
    unfold inverseCayley
    fun_prop (disch := norm_num)
  (((hw.symm ▸ hA).comp hc).div_const (c := (d.forwardRate : ℂ))).sub analyticAt_const

end Mechanics.ExactSeries
