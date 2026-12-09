module

public import Mechanics.ExactSeries.Series

/-!
# Coefficients of the inverse time derivatives

The reciprocal square-root recurrence and the two geometric factors give finite
coefficient formulas for the inputs to the pendulum recurrence.
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Mechanics.ExactSeries

private theorem reciprocalSqrt_differential {B G : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (hG : AnalyticAt ℂ G 0) (h : (fun z => B z * G z ^ 2) =ᶠ[𝓝 0] fun _ => 1) :
    (fun z => 2 * (B z * deriv G z) + deriv B z * G z) =ᶠ[𝓝 0] fun _ => 0 :=
  (h.eventuallyEq_nhds.and (hB.eventually_analyticAt.and hG.eventually_analyticAt)).mono fun z hz =>
    have hGz : G z ≠ 0 := fun he => by
      simpa [he] using hz.1.eq_of_nhds
    have hDeriv : HasDerivAt (fun z => B z * G z ^ 2)
        (deriv B z * G z ^ 2 + B z * (2 * G z * deriv G z)) z :=
      by simpa only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one] using!
        (hz.2.1.differentiableAt.hasDerivAt).mul ((hz.2.2.differentiableAt.hasDerivAt).pow 2)
    have hZero := hDeriv.unique ((hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq hz.1)
    (mul_eq_zero.mp (show (2 * (B z * deriv G z) + deriv B z * G z) * G z = 0 by
      linear_combination hZero)).resolve_right hGz

private theorem reciprocalSqrt_coeff_eq {B G : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (hG : AnalyticAt ℂ G 0) (h : (fun z => B z * G z ^ 2) =ᶠ[𝓝 0] fun _ => 1)
    (n : ℕ) :
    2 * convolution (taylorCoeff B) (fun j => (j + 1 : ℂ) * taylorCoeff G (j + 1)) n +
      convolution (fun j => (j + 1 : ℂ) * taylorCoeff B (j + 1)) (taylorCoeff G) n = 0 :=
  have hB' := funext (taylorCoeff_deriv B)
  have hG' := funext (taylorCoeff_deriv G)
  have hf : AnalyticAt ℂ (fun z => B z * deriv G z) 0 := hB.mul hG.deriv
  have hg : AnalyticAt ℂ (fun z => deriv B z * G z) 0 := hB.deriv.mul hG
  have htwo : AnalyticAt ℂ (fun z => 2 * (B z * deriv G z)) 0 := analyticAt_const.mul hf
  calc
    _ = 2 * convolution (taylorCoeff B) (taylorCoeff (deriv G)) n +
        convolution (taylorCoeff (deriv B)) (taylorCoeff G) n := by rw [hB', hG']
    _ = taylorCoeff (fun z => 2 * (B z * deriv G z) + deriv B z * G z) n := by
      rw [taylorCoeff_add htwo hg, taylorCoeff_const_mul hf,
        taylorCoeff_mul hB hG.deriv, taylorCoeff_mul hB.deriv hG]
    _ = taylorCoeff (fun _ => 0) n :=
      taylorCoeff_congr (reciprocalSqrt_differential hB hG h) n
    _ = 0 := by simp [taylorCoeff_const]

/-- Coefficient form of `2 B G' + B' G = 0` for the reciprocal square root of `B`. -/
theorem reciprocalSqrt_recurrence {B G : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (hG : AnalyticAt ℂ G 0) (h : (fun z => B z * G z ^ 2) =ᶠ[𝓝 0] fun _ => 1)
    (n : ℕ) :
    2 * (n + 1 : ℂ) * taylorCoeff B 0 * taylorCoeff G (n + 1) =
      -∑ j ∈ Finset.range (n + 1),
        (2 * (n + 1 : ℂ) - (j + 1 : ℂ)) * taylorCoeff B (j + 1) * taylorCoeff G (n - j) :=
  let a := taylorCoeff B
  let b := taylorCoeff G
  let f (j : ℕ) := a j * (((n - j : ℕ) : ℂ) + 1) * b (n - j + 1)
  let r (j : ℕ) := a (j + 1) * ((n - j : ℕ) : ℂ) * b (n - j)
  let g (j : ℕ) := ((j : ℂ) + 1) * a (j + 1) * b (n - j)
  let R (j : ℕ) := (2 * (n + 1 : ℂ) - (j + 1 : ℂ)) * a (j + 1) * b (n - j)
  have hShift : (∑ j ∈ Finset.range n, f (j + 1)) = ∑ j ∈ Finset.range n, r j :=
    Finset.sum_congr rfl fun j hj =>
      have hj' := Finset.mem_range.mp hj
      have h : n - (j + 1) + 1 = n - j := by omega
      have hc : (((n - (j + 1) : ℕ) : ℂ) + 1) = ((n - j : ℕ) : ℂ) := by
        exact_mod_cast h
      show a (j + 1) * (((n - (j + 1) : ℕ) : ℂ) + 1) * b (n - (j + 1) + 1) = r j by
        rw [hc, h]
  have hSum : convolution a (fun j => (j + 1 : ℂ) * b (j + 1)) n =
      (∑ j ∈ Finset.range (n + 1), r j) + a 0 * ((n + 1 : ℂ) * b (n + 1)) :=
    calc
      _ = ∑ j ∈ Finset.range (n + 1), f j :=
        Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = (∑ j ∈ Finset.range n, r j) + f 0 :=
        (Finset.sum_range_succ' f n).trans (congrArg (· + f 0) hShift)
      _ = _ := by
        rw [Finset.sum_range_succ r n]
        simp [r, f, mul_assoc]
  have hCombined : (∑ j ∈ Finset.range (n + 1), R j) =
      2 * (∑ j ∈ Finset.range (n + 1), r j) + ∑ j ∈ Finset.range (n + 1), g j :=
    calc
      _ = ∑ j ∈ Finset.range (n + 1), (2 * r j + g j) :=
        Finset.sum_congr rfl fun j hj => by
          simp only [R, r, g, Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
          ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hRaw :
      2 * ((∑ j ∈ Finset.range (n + 1), r j) + a 0 * ((n + 1 : ℂ) * b (n + 1))) +
        (∑ j ∈ Finset.range (n + 1), g j) = 0 :=
    hSum ▸ reciprocalSqrt_coeff_eq hB hG h n
  show 2 * (n + 1 : ℂ) * a 0 * b (n + 1) = -∑ j ∈ Finset.range (n + 1), R j by
    linear_combination hRaw + hCombined

def Chart.radicand : Chart → InitialData → ℂ → ℂ
  | .forward, _, z => (1 - z) ^ 2 + (baseSinh : ℂ) ^ 2 * (1 + z) ^ 2
  | .bilateral, d, z => 1 + stretchedTime d z ^ 2

def Chart.reciprocalRoot : Chart → InitialData → ℂ → ℂ
  | .forward, _, z => (forwardRoot z)⁻¹
  | .bilateral, d, z => (bilateralRoot d z)⁻¹

private theorem zero_in_disk : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one

private theorem analyticAt_artanh : AnalyticAt ℂ complexArtanh 0 :=
  DifferentiableOn.analyticAt
    (fun _ hz => (hasDerivAt_complexArtanh hz).differentiableAt.differentiableWithinAt)
    (isOpen_ball.mem_nhds zero_in_disk)

private theorem analyticAt_stretchedTime (d : InitialData) :
    AnalyticAt ℂ (stretchedTime d) 0 :=
  analyticAt_const.mul analyticAt_artanh

private theorem Chart.radicand_analytic (chart : Chart) (d : InitialData) :
    AnalyticAt ℂ (chart.radicand d) 0 :=
  match chart with
  | .forward => by unfold Chart.radicand; fun_prop
  | .bilateral => analyticAt_const.add ((analyticAt_stretchedTime d).pow 2)

private theorem Chart.reciprocalRoot_analytic (chart : Chart) (d : InitialData) :
    AnalyticAt ℂ (chart.reciprocalRoot d) 0 :=
  match chart with
  | .forward =>
    have hW : AnalyticAt ℂ (inverseCayley (baseSinh : ℂ)) 0 := by
      unfold inverseCayley
      fun_prop (disch := norm_num)
    have hP : AnalyticAt ℂ (fun z => 1 + inverseCayley (baseSinh : ℂ) z ^ 2) 0 :=
      analyticAt_const.add (hW.pow 2)
    have hslit : 1 + inverseCayley (baseSinh : ℂ) 0 ^ 2 ∈ Complex.slitPlane :=
      Or.inl (by
        simpa [inverseCayley, pow_two, Complex.mul_re] using
          (show 0 < 1 + baseSinh * baseSinh by nlinarith [sq_nonneg baseSinh]))
    have hs : AnalyticAt ℂ (fun z => principalSqrt (1 + inverseCayley (baseSinh : ℂ) z ^ 2)) 0 :=
      hP.cpow analyticAt_const hslit
    have hf : AnalyticAt ℂ forwardRoot 0 :=
      (analyticAt_const.sub analyticAt_id).mul hs
    hf.inv (forwardRoot_ne_zero zero_in_disk)
  | .bilateral =>
    have hP : AnalyticAt ℂ (fun z => 1 + stretchedTime d z ^ 2) 0 :=
      analyticAt_const.add ((analyticAt_stretchedTime d).pow 2)
    have hslit : 1 + stretchedTime d 0 ^ 2 ∈ Complex.slitPlane :=
      Or.inl (by simp [stretchedTime, complexArtanh, inverseCayley])
    have hs : AnalyticAt ℂ (bilateralRoot d) 0 := hP.cpow analyticAt_const hslit
    hs.inv (bilateralRoot_ne_zero d zero_in_disk)

private theorem Chart.radicand_mul_reciprocalRoot_sq (chart : Chart) (d : InitialData) :
    (fun z => chart.radicand d z * (chart.reciprocalRoot d z) ^ 2) =ᶠ[𝓝 0] fun _ => 1 :=
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitDisk := isOpen_ball.mem_nhds zero_in_disk
  he.mono fun z hz =>
    match chart with
    | .forward =>
      show ((1 - z) ^ 2 + (baseSinh : ℂ) ^ 2 * (1 + z) ^ 2) * (forwardRoot z)⁻¹ ^ 2 = 1 by
        rw [← forwardRoot_sq hz, ← mul_pow, mul_inv_cancel₀ (forwardRoot_ne_zero hz), one_pow]
    | .bilateral =>
      show (1 + stretchedTime d z ^ 2) * (bilateralRoot d z)⁻¹ ^ 2 = 1 by
        rw [← bilateralRoot_sq, ← mul_pow, mul_inv_cancel₀ (bilateralRoot_ne_zero d hz), one_pow]

/-- The finite recurrence for the reciprocal square root in either chart. -/
theorem Chart.reciprocalRoot_recurrence (chart : Chart) (d : InitialData) (n : ℕ) :
    let B := taylorCoeff (chart.radicand d)
    let G := taylorCoeff (chart.reciprocalRoot d)
    2 * (n + 1 : ℂ) * B 0 * G (n + 1) =
      -∑ j ∈ Finset.range (n + 1), (2 * (n + 1 : ℂ) - (j + 1 : ℂ)) * B (j + 1) * G (n - j) :=
  reciprocalSqrt_recurrence (chart.radicand_analytic d) (chart.reciprocalRoot_analytic d)
    (chart.radicand_mul_reciprocalRoot_sq d) n

private theorem coefficients_of_series {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) : taylorCoeff f = a :=
  FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hf.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hf)

private theorem inverse_one_sub_series :
    HasFPowerSeriesAt (fun z : ℂ => (1 - z)⁻¹)
      (FormalMultilinearSeries.ofScalars (𝕜 := ℂ) ℂ 1) 0 :=
  by simpa only [one_div] using
    Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero.hasFPowerSeriesAt

private theorem inverse_one_add_series :
    HasFPowerSeriesAt (fun z : ℂ => (1 + z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (-1 : ℂ) ^ n)) 0 :=
  by simpa only [Ring.inverse_eq_inv, alternatingGeometricSeries] using
    (hasFPowerSeriesOnBall_inverse_one_add ℂ ℂ).hasFPowerSeriesAt

private theorem inverse_one_sub_sq_coeff (n : ℕ) :
    taylorCoeff (fun z : ℂ => (1 - z ^ 2)⁻¹) n = if Even n then 1 else 0 :=
  let f (z : ℂ) := (1 - z)⁻¹
  let g (z : ℂ) := (1 + z)⁻¹
  have hf : AnalyticAt ℂ f 0 := inverse_one_sub_series.analyticAt
  have hg : AnalyticAt ℂ g 0 := inverse_one_add_series.analyticAt
  have hsum : AnalyticAt ℂ (fun z => f z + g z) 0 := hf.add hg
  have hin : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitDisk := isOpen_ball.mem_nhds zero_in_disk
  have he : (fun z : ℂ => (1 - z ^ 2)⁻¹) =ᶠ[𝓝 0] fun z => (2 : ℂ)⁻¹ * (f z + g z) :=
    hin.mono fun z hz =>
      show (1 - z ^ 2)⁻¹ = (2 : ℂ)⁻¹ * ((1 - z)⁻¹ + (1 + z)⁻¹) by
        field [one_sub_ne_zero hz, one_add_ne_zero hz, one_sub_sq_ne_zero hz]
  calc
    _ = taylorCoeff (fun z => (2 : ℂ)⁻¹ * (f z + g z)) n := taylorCoeff_congr he n
    _ = (2 : ℂ)⁻¹ * (taylorCoeff f n + taylorCoeff g n) := by
      rw [taylorCoeff_const_mul hsum, taylorCoeff_add hf hg]
    _ = (2 : ℂ)⁻¹ * (1 + (-1 : ℂ) ^ n) := by
      rw [show taylorCoeff f = 1 from coefficients_of_series inverse_one_sub_series,
        show taylorCoeff g = _ from coefficients_of_series inverse_one_add_series]
      rfl
    _ = _ := by
      rw [neg_one_pow_eq_ite]
      split <;> norm_num

@[simp] theorem artanh_coeff_zero : taylorCoeff complexArtanh 0 = 0 := by
  simp [complexArtanh, inverseCayley]

theorem artanh_coeff_succ (n : ℕ) :
    taylorCoeff complexArtanh (n + 1) = if Even n then (n + 1 : ℂ)⁻¹ else 0 :=
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h : (fun z : ℂ => deriv complexArtanh z) =ᶠ[𝓝 0] fun z => (1 - z ^ 2)⁻¹ :=
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitDisk from isOpen_ball.mem_nhds zero_in_disk).mono
      fun _ hz => (hasDerivAt_complexArtanh hz).deriv
  mul_left_cancel₀ hn
    (((taylorCoeff_deriv complexArtanh n).trans
      ((taylorCoeff_congr h n).trans (inverse_one_sub_sq_coeff n))).trans
        (show (if Even n then (1 : ℂ) else 0) =
            (n + 1 : ℂ) * (if Even n then (n + 1 : ℂ)⁻¹ else 0) by
          split <;> simp_all))

theorem artanh_coeff (n : ℕ) :
    taylorCoeff complexArtanh n = if Odd n then (n : ℂ)⁻¹ else 0 :=
  match n with
  | 0 => artanh_coeff_zero.trans (by simp)
  | n + 1 => by
    simp only [artanh_coeff_succ, Nat.odd_add_one, Nat.not_odd_iff_even, Nat.cast_add, Nat.cast_one]

theorem forward_inverseDerivative_coeff (d : InitialData) (n : ℕ) :
    taylorCoeff (deriv (Chart.forward.inverse d)) n =
      (2 * (baseSinh : ℂ) / (d.forwardRate : ℂ)) *
        ∑ j ∈ Finset.range (n + 1), taylorCoeff (Chart.forward.reciprocalRoot d) j :=
  let G := Chart.forward.reciprocalRoot d
  let f (z : ℂ) := (1 - z)⁻¹
  let C := 2 * (baseSinh : ℂ) / (d.forwardRate : ℂ)
  have hG := Chart.forward.reciprocalRoot_analytic d
  have hf : AnalyticAt ℂ f 0 := inverse_one_sub_series.analyticAt
  have hProd : AnalyticAt ℂ (fun z => G z * f z) 0 := hG.mul hf
  have he : deriv (Chart.forward.inverse d) =ᶠ[𝓝 0] fun z => C * (G z * f z) :=
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitDisk from isOpen_ball.mem_nhds zero_in_disk).mono
      fun z hz => (hasDerivAt_forwardInverse d hz).deriv.trans (by
        simp [C, G, f, Chart.reciprocalRoot, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc,
          mul_left_comm])
  calc
    _ = taylorCoeff (fun z => C * (G z * f z)) n := taylorCoeff_congr he n
    _ = C * convolution (taylorCoeff G) (taylorCoeff f) n := by
      rw [taylorCoeff_const_mul hProd, taylorCoeff_mul hG hf]
    _ = _ := by
      rw [show taylorCoeff f = 1 from coefficients_of_series inverse_one_sub_series]
      simp [C, G, convolution]

theorem bilateral_inverseDerivative_coeff (d : InitialData) (n : ℕ) :
    taylorCoeff (deriv (Chart.bilateral.inverse d)) n =
      ((d.stretchedScale : ℂ) / (d.growthRate : ℂ)) *
        convolution (taylorCoeff (Chart.bilateral.reciprocalRoot d))
          (fun j => if Even j then 1 else 0) n :=
  let G := Chart.bilateral.reciprocalRoot d
  let f (z : ℂ) := (1 - z ^ 2)⁻¹
  let C := (d.stretchedScale : ℂ) / (d.growthRate : ℂ)
  have hG := Chart.bilateral.reciprocalRoot_analytic d
  have hf : AnalyticAt ℂ f 0 :=
    show AnalyticAt ℂ (fun z : ℂ => (1 - z ^ 2)⁻¹) 0 by
      fun_prop (disch := norm_num)
  have hProd : AnalyticAt ℂ (fun z => G z * f z) 0 := hG.mul hf
  have he : deriv (Chart.bilateral.inverse d) =ᶠ[𝓝 0] fun z => C * (G z * f z) :=
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitDisk from isOpen_ball.mem_nhds zero_in_disk).mono
      fun z hz => (hasDerivAt_bilateralInverse d hz).deriv.trans (by
        simp [C, G, f, Chart.reciprocalRoot, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc,
          mul_left_comm])
  calc
    _ = taylorCoeff (fun z => C * (G z * f z)) n := taylorCoeff_congr he n
    _ = C * convolution (taylorCoeff G) (taylorCoeff f) n := by
      rw [taylorCoeff_const_mul hProd, taylorCoeff_mul hG hf]
    _ = _ := congrArg (fun a => C * convolution (taylorCoeff G) a n)
      (funext inverse_one_sub_sq_coeff)

theorem bilateral_radicand_coeff (d : InitialData) (n : ℕ) :
    taylorCoeff (Chart.bilateral.radicand d) n = (if n = 0 then 1 else 0) +
      (d.stretchedScale : ℂ) ^ 2 *
        convolution (taylorCoeff complexArtanh) (taylorCoeff complexArtanh) n :=
  let L := (d.stretchedScale : ℂ)
  have hP : AnalyticAt ℂ (fun z => complexArtanh z * complexArtanh z) 0 :=
    analyticAt_artanh.mul analyticAt_artanh
  have hQ : AnalyticAt ℂ (fun z => L ^ 2 * (complexArtanh z * complexArtanh z)) 0 :=
    analyticAt_const.mul hP
  have he : Chart.bilateral.radicand d =
    fun z => 1 + L ^ 2 * (complexArtanh z * complexArtanh z) :=
    funext fun z =>
      show 1 + (L * complexArtanh z) ^ 2 = 1 + L ^ 2 * (complexArtanh z * complexArtanh z) by
        rw [mul_pow, pow_two (complexArtanh z)]
  by rw [he, taylorCoeff_add analyticAt_const hQ, taylorCoeff_const,
    taylorCoeff_const_mul hP, taylorCoeff_mul analyticAt_artanh analyticAt_artanh]

@[simp] theorem bilateral_radicand_zero (d : InitialData) :
    taylorCoeff (Chart.bilateral.radicand d) 0 = 1 := by
  simp [Chart.radicand, stretchedTime, complexArtanh, inverseCayley]

private theorem artanh_partial_fraction {m j : ℕ} (hj : j ≤ 2 * m) :
    2 * (m : ℂ) * (taylorCoeff complexArtanh j * taylorCoeff complexArtanh (2 * m - j)) =
      taylorCoeff complexArtanh j + taylorCoeff complexArtanh (2 * m - j) := by
  have hparity : Odd (2 * m - j) ↔ Odd j := by
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  simp only [artanh_coeff, hparity]
  by_cases ho : Odd j
  · have hj₀ : (j : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (show j ≠ 0 by rw [Nat.odd_iff] at ho; omega)
    have hsub₀ : ((2 * m - j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (show 2 * m - j ≠ 0 by rw [Nat.odd_iff] at ho; omega)
    have hadd : (j : ℂ) + ((2 * m - j : ℕ) : ℂ) = 2 * (m : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le hj
    simp only [ite_eq_left ho]
    rw [← hadd]
    field [hj₀, hsub₀]
  · simp [ho]

private theorem sum_artanh_coeff (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 1), taylorCoeff complexArtanh j) =
      ∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℂ)⁻¹ := by
  induction m with
  | zero => simp [complexArtanh, inverseCayley]
  | succ m ih =>
      have hodd : Odd (2 * m + 1) := odd_iff_exists_bit1.mpr ⟨m, rfl⟩
      have heven : ¬Odd (2 * m + 1 + 1) := by rw [Nat.odd_iff]; omega
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        artanh_coeff (2 * m + 1), artanh_coeff (2 * m + 1 + 1), ite_eq_left hodd,
        ite_eq_right heven, add_zero]

/-- The positive even radicand coefficients are finite sums over the odd reciprocals. -/
theorem bilateral_radicand_coeff_even (d : InitialData) {m : ℕ} (hm : 0 < m) :
    taylorCoeff (Chart.bilateral.radicand d) (2 * m) =
      (d.stretchedScale : ℂ) ^ 2 / (m : ℂ) * ∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℂ)⁻¹ :=
  let a := taylorCoeff complexArtanh
  have hreflect : (∑ j ∈ Finset.range (2 * m + 1), a (2 * m - j)) =
      ∑ j ∈ Finset.range (2 * m + 1), a j :=
    by simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect a (2 * m + 1)
  have hsum : 2 * (m : ℂ) * convolution a a (2 * m) =
      2 * ∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℂ)⁻¹ :=
    calc
      _ = ∑ j ∈ Finset.range (2 * m + 1), (a j + a (2 * m - j)) := by
        rw [convolution, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ hj =>
          artanh_partial_fraction (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by rw [Finset.sum_add_distrib, hreflect, sum_artanh_coeff, two_mul]
  have hconv : convolution a a (2 * m) =
      (∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℂ)⁻¹) / (m : ℂ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr hm.ne')).mpr (by linear_combination hsum / 2)
  by
    rw [bilateral_radicand_coeff, ite_eq_right (show 2 * m ≠ 0 by omega), zero_add, hconv]
    ring

private theorem taylorCoeff_odd_eq_zero_of_even_on_disk {f : ℂ → ℂ} {n : ℕ}
    (he : ∀ z ∈ unitDisk, f (-z) = f z) (hn : Odd n) : taylorCoeff f n = 0 :=
  have hd := taylorCoeff_congr
    ((show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitDisk from isOpen_ball.mem_nhds zero_in_disk).mono he) n
  by
    simp only [taylorCoeff, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul,
      hn.neg_one_pow, neg_mul, one_mul, neg_div] at hd
    unfold taylorCoeff
    linear_combination -hd / 2

private theorem bilateral_radicand_neg (d : InitialData) {z : ℂ} (hz : z ∈ unitDisk) :
    Chart.bilateral.radicand d (-z) = Chart.bilateral.radicand d z := by
  simp only [Chart.radicand, stretchedTime, complexArtanh_neg hz, mul_neg, neg_sq]

theorem bilateral_radicand_coeff_odd (d : InitialData) {n : ℕ} (hn : Odd n) :
    taylorCoeff (Chart.bilateral.radicand d) n = 0 :=
  taylorCoeff_odd_eq_zero_of_even_on_disk (fun _ hz => bilateral_radicand_neg d hz) hn

private theorem bilateralRoot_neg (d : InitialData) {z : ℂ} (hz : z ∈ unitDisk) :
    bilateralRoot d (-z) = bilateralRoot d z :=
  congrArg principalSqrt (bilateral_radicand_neg d hz)

theorem bilateral_reciprocalRoot_coeff_odd (d : InitialData) {n : ℕ} (hn : Odd n) :
    taylorCoeff (Chart.bilateral.reciprocalRoot d) n = 0 :=
  taylorCoeff_odd_eq_zero_of_even_on_disk
    (fun _ hz => congrArg Inv.inv (bilateralRoot_neg d hz)) hn

theorem bilateral_inverseDerivative_coeff_odd (d : InitialData) {n : ℕ} (hn : Odd n) :
    taylorCoeff (deriv (Chart.bilateral.inverse d)) n = 0 :=
  taylorCoeff_odd_eq_zero_of_even_on_disk
    (fun z hz =>
      have hneg : -z ∈ unitDisk := mem_unitDisk.mpr (by
        simpa only [norm_neg] using mem_unitDisk.mp hz)
      by rw [(hasDerivAt_bilateralInverse d hneg).deriv, (hasDerivAt_bilateralInverse d hz).deriv,
        neg_sq, bilateralRoot_neg d hz]) hn

theorem forward_reciprocalRoot_zero (d : InitialData) :
    taylorCoeff (Chart.forward.reciprocalRoot d) 0 =
      (Real.sqrt (1 + baseSinh ^ 2) : ℂ)⁻¹ :=
  let a := Real.sqrt (1 + baseSinh ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hsq : (a : ℂ) ^ 2 = 1 + (baseSinh : ℂ) ^ 2 := by
    exact_mod_cast (show a ^ 2 = 1 + baseSinh ^ 2 from Real.sq_sqrt (by positivity))
  have hs : principalSqrt (1 + (baseSinh : ℂ) ^ 2) = (a : ℂ) :=
    hsq ▸ Complex.sq_cpow_two_inv (by simpa only [Complex.ofReal_re] using ha)
  by simp [taylorCoeff_zero, Chart.reciprocalRoot, forwardRoot, inverseCayley, hs, a]

@[simp] theorem bilateral_reciprocalRoot_zero (d : InitialData) :
    taylorCoeff (Chart.bilateral.reciprocalRoot d) 0 = 1 := by
  simp [Chart.reciprocalRoot, bilateralRoot, stretchedTime, complexArtanh, inverseCayley,
    principalSqrt]

private theorem taylorCoeff_monomial (a : ℂ) (j n : ℕ) :
    taylorCoeff (fun z : ℂ => a * z ^ j) n = if n = j then a else 0 :=
  have hp : AnalyticAt ℂ (fun z : ℂ => z ^ j) 0 := analyticAt_id.pow j
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    _ = a * taylorCoeff (fun z : ℂ => z ^ j) n := taylorCoeff_const_mul hp a n
    _ = a * (((if n = j then j.factorial else 0 : ℕ) : ℂ) / (n.factorial : ℂ)) :=
      congrArg (fun v : ℂ => a * (v / (n.factorial : ℂ))) iteratedDeriv_fun_pow_zero
    _ = _ := by
      by_cases he : n = j
      · subst n; simp [hn]
      · simp [he]

theorem forward_radicand_coeff (d : InitialData) (n : ℕ) :
    taylorCoeff (Chart.forward.radicand d) n =
      (if n = 0 then 1 + (baseSinh : ℂ) ^ 2 else 0) +
        (if n = 1 then 2 * ((baseSinh : ℂ) ^ 2 - 1) else 0) +
        (if n = 2 then 1 + (baseSinh : ℂ) ^ 2 else 0) :=
  let a := 1 + (baseSinh : ℂ) ^ 2
  let b := 2 * ((baseSinh : ℂ) ^ 2 - 1)
  have h₁ : AnalyticAt ℂ (fun z : ℂ => b * z ^ 1) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 1)
  have h₂ : AnalyticAt ℂ (fun z : ℂ => a * z ^ 2) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 2)
  have h₀₁ : AnalyticAt ℂ (fun z : ℂ => a + b * z ^ 1) 0 := analyticAt_const.add h₁
  have he : Chart.forward.radicand d = fun z : ℂ => a + b * z ^ 1 + a * z ^ 2 :=
    funext fun z =>
      show (1 - z) ^ 2 + (baseSinh : ℂ) ^ 2 * (1 + z) ^ 2 = _ by
        simp only [a, b, pow_one]
        ring
  by rw [he, taylorCoeff_add h₀₁ h₂, taylorCoeff_add analyticAt_const h₁, taylorCoeff_const,
    taylorCoeff_monomial, taylorCoeff_monomial]

theorem Chart.reciprocalRoot_coeff_succ (chart : Chart) (d : InitialData) (n : ℕ) :
    let B := taylorCoeff (chart.radicand d)
    let G := taylorCoeff (chart.reciprocalRoot d)
    G (n + 1) =
      (-(∑ j ∈ Finset.range (n + 1),
        (2 * (n + 1 : ℂ) - (j + 1 : ℂ)) * B (j + 1) * G (n - j))) / (2 * (n + 1 : ℂ) * B 0) :=
  let B := taylorCoeff (chart.radicand d)
  let G := taylorCoeff (chart.reciprocalRoot d)
  have he : chart.radicand d 0 * (chart.reciprocalRoot d 0) ^ 2 = 1 :=
    (chart.radicand_mul_reciprocalRoot_sq d).eq_of_nhds
  have hB : B 0 ≠ 0 := fun hz =>
    have h₀ : chart.radicand d 0 = 0 := (taylorCoeff_zero _).symm.trans hz
    (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa only [h₀, zero_mul] using he)
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hn) hB)).mpr
    ((mul_comm _ _).trans (chart.reciprocalRoot_recurrence d n))

/-- The finite radicand coefficients in Section 5.1. -/
def Chart.radicandCoefficients : Chart → InitialData → ℕ → ℂ
  | .forward, _, n =>
    (if n = 0 then 1 + (baseSinh : ℂ) ^ 2 else 0) +
      (if n = 1 then 2 * ((baseSinh : ℂ) ^ 2 - 1) else 0) +
      (if n = 2 then 1 + (baseSinh : ℂ) ^ 2 else 0)
  | .bilateral, d, n =>
    if n = 0 then 1
    else if n % 2 = 0 then
      let m := n / 2
      (d.stretchedScale : ℂ) ^ 2 / (m : ℂ) * ∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℂ)⁻¹
    else 0

theorem Chart.radicandCoefficients_eq (chart : Chart) (d : InitialData) :
    chart.radicandCoefficients d = taylorCoeff (chart.radicand d) := by
  funext n
  cases chart with
  | forward => exact (forward_radicand_coeff d n).symm
  | bilateral =>
    by_cases hz : n = 0
    · subst n
      rw [Chart.radicandCoefficients, bilateral_radicand_zero, ite_eq_left rfl]
    by_cases he : n % 2 = 0
    · have hm : 0 < n / 2 := by omega
      have hn : n = 2 * (n / 2) := by omega
      simpa only [Chart.radicandCoefficients, ite_eq_right hz, ite_eq_left he] using
        ((congrArg (taylorCoeff (Chart.bilateral.radicand d)) hn).trans
          (bilateral_radicand_coeff_even d hm)).symm
    · simp [Chart.radicandCoefficients, hz, he,
        bilateral_radicand_coeff_odd d (Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp he))]

/-- The coefficients of the reciprocal root, specified by the finite recurrence. -/
def Chart.reciprocalRootCoefficients (chart : Chart) (d : InitialData) : ℕ → ℂ
  | 0 => match chart with
    | .forward => (Real.sqrt (1 + baseSinh ^ 2) : ℂ)⁻¹
    | .bilateral => 1
  | n + 1 =>
    let B := chart.radicandCoefficients d
    (-(∑ j ∈ Finset.range (n + 1), (2 * (n + 1 : ℂ) - (j + 1 : ℂ)) * B (j + 1) *
      chart.reciprocalRootCoefficients d (n - j))) / (2 * (n + 1 : ℂ) * B 0)
termination_by n => n
decreasing_by exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_self _)

theorem Chart.reciprocalRootCoefficients_eq (chart : Chart) (d : InitialData) :
    chart.reciprocalRootCoefficients d = taylorCoeff (chart.reciprocalRoot d) := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      cases chart <;> simp only [Chart.reciprocalRootCoefficients, forward_reciprocalRoot_zero,
        bilateral_reciprocalRoot_zero]
    | succ n =>
      rw [Chart.reciprocalRootCoefficients, chart.reciprocalRoot_coeff_succ d n,
        ← chart.radicandCoefficients_eq d]
      apply congrArg (fun s : ℂ => -s / (2 * (n + 1 : ℂ) * chart.radicandCoefficients d 0))
      exact Finset.sum_congr rfl fun j _ => by
        rw [ih (n - j) ((Nat.sub_le _ _).trans_lt (Nat.lt_succ_self _))]

private theorem convolution_even (a : ℕ → ℂ) (n : ℕ) :
    convolution a (fun j => if Even j then 1 else 0) n =
      ∑ j ∈ Finset.range (n / 2 + 1), a (n - 2 * j) := by
  calc
    _ = ∑ j ∈ Finset.range (n + 1), a (n - j) * (if Even j then 1 else 0) := by
      rw [convolution, ← Finset.sum_range_reflect (fun j => a (n - j) *
        (if Even j then 1 else 0)) (n + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega : j ≤ n)]
    _ = ∑ j ∈ (Finset.range (n + 1)).filter Even, a (n - j) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split <;> simp_all
    _ = _ := by
      symm
      refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul j⟩
      · intro i _ j _ hij
        omega
      · intro j hj
        obtain ⟨hj', he⟩ := Finset.mem_filter.mp hj
        have hle := Finset.mem_range.mp hj'
        rw [Nat.even_iff] at he
        exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩

/-- The inputs to the pendulum recurrence, given by the finite sums of Section 5.1. -/
def Chart.inverseDerivativeCoefficients : Chart → InitialData → ℕ → ℂ
  | .forward, d, n => (2 * (baseSinh : ℂ) / (d.forwardRate : ℂ)) *
    ∑ j ∈ Finset.range (n + 1), Chart.forward.reciprocalRootCoefficients d j
  | .bilateral, d, n => ((d.stretchedScale : ℂ) / (d.growthRate : ℂ)) *
    ∑ j ∈ Finset.range (n / 2 + 1), Chart.bilateral.reciprocalRootCoefficients d (n - 2 * j)

theorem Chart.inverseDerivativeCoefficients_eq (chart : Chart) (d : InitialData) :
    chart.inverseDerivativeCoefficients d = taylorCoeff (deriv (chart.inverse d)) := by
  funext n
  cases chart with
  | forward =>
    rw [Chart.inverseDerivativeCoefficients, Chart.reciprocalRootCoefficients_eq,
      forward_inverseDerivative_coeff]
  | bilateral =>
    rw [Chart.inverseDerivativeCoefficients, Chart.reciprocalRootCoefficients_eq,
      bilateral_inverseDerivative_coeff, convolution_even]

end Mechanics.ExactSeries
