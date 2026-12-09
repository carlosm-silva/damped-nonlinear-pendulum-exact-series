module

public import Mechanics.ExactSeries.Domains

/-!
# Taylor coefficients and the truncation error

The coefficient of a derivative shifts by one, and the coefficient of a product is a finite
Cauchy product. The geometric remainder uses Cauchy's estimate on a larger circle.
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped NNReal ENNReal Topology

namespace Mechanics.ExactSeries

private theorem zero_mem_unitDisk : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one

private theorem factorial_cast_ne_zero (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

@[simp] theorem taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff]

theorem taylorCoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    taylorCoeff f n = taylorCoeff g n :=
  congrArg (· / (n.factorial : ℂ)) (h.iteratedDeriv_eq n)

theorem taylorCoeff_deriv (f : ℂ → ℂ) (n : ℕ) :
    (n + 1 : ℂ) * taylorCoeff f (n + 1) = taylorCoeff (deriv f) n :=
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hfac : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * (n.factorial : ℂ) :=
    by exact_mod_cast (Nat.factorial_succ n)
  calc
    _ = (n + 1 : ℂ) * (iteratedDeriv n (deriv f) 0 / ((n + 1 : ℂ) * (n.factorial : ℂ))) :=
      by rw [taylorCoeff, iteratedDeriv_succ', hfac]
    _ = _ := show _ = iteratedDeriv n (deriv f) 0 / (n.factorial : ℂ) by
      field [hn, factorial_cast_ne_zero n]

theorem taylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : taylorCoeff (fun z => f z * g z) n =
      convolution (taylorCoeff f) (taylorCoeff g) n :=
  calc
    _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
        iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0) / (n.factorial : ℂ) :=
      congrArg (· / (n.factorial : ℂ)) (iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt)
    _ = ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0) /
          (n.factorial : ℂ) := Finset.sum_div _ _ _
    _ = convolution (taylorCoeff f) (taylorCoeff g) n :=
      Finset.sum_congr rfl fun j hj =>
        have hchoose := Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        hchoose.symm ▸
          (show ((n.factorial : ℂ) / ((j.factorial : ℂ) * ((n - j).factorial : ℂ)) *
              iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0) / (n.factorial : ℂ) =
            (iteratedDeriv j f 0 / (j.factorial : ℂ)) *
              (iteratedDeriv (n - j) g 0 / ((n - j).factorial : ℂ)) by
            field [factorial_cast_ne_zero n, factorial_cast_ne_zero j,
              factorial_cast_ne_zero (n - j)])

theorem taylorCoeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : taylorCoeff (fun z => f z + g z) n = taylorCoeff f n + taylorCoeff g n :=
  calc
    _ = (iteratedDeriv n f 0 + iteratedDeriv n g 0) / (n.factorial : ℂ) :=
      congrArg (· / (n.factorial : ℂ)) (iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt)
    _ = _ := add_div _ _ _

theorem taylorCoeff_const (a : ℂ) (n : ℕ) :
    taylorCoeff (fun _ : ℂ => a) n = if n = 0 then a else 0 :=
  match n with
  | 0 => by simp
  | k + 1 => by simp [taylorCoeff, iteratedDeriv_const]

theorem taylorCoeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : taylorCoeff (fun z => f z - g z) n = taylorCoeff f n - taylorCoeff g n :=
  calc
    _ = (iteratedDeriv n f 0 - iteratedDeriv n g 0) / (n.factorial : ℂ) :=
      congrArg (· / (n.factorial : ℂ)) (iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt)
    _ = _ := sub_div _ _ _

theorem taylorCoeff_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (a : ℂ) (n : ℕ) : taylorCoeff (fun z => a * f z) n = a * taylorCoeff f n :=
  calc
    _ = (a * iteratedDeriv n f 0) / (n.factorial : ℂ) :=
      congrArg (· / (n.factorial : ℂ)) (iteratedDeriv_const_mul a hf.contDiffAt)
    _ = _ := mul_div_assoc _ _ _

theorem taylorCoeff_neg (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (fun z => -f z) n = -taylorCoeff f n :=
  calc
    _ = (-iteratedDeriv n f 0) / (n.factorial : ℂ) :=
      congrArg (· / (n.factorial : ℂ)) (iteratedDeriv_fun_neg n f 0)
    _ = _ := neg_div _ _

private theorem taylorCoeff_comp_of_zero {f h : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) (h₀ : h 0 = 0) (n : ℕ) :
    taylorCoeff (f ∘ h) n =
      ∑ m ∈ Finset.range (n + 1), taylorCoeff f m * taylorCoeff (fun z => h z ^ m) n := by
  obtain ⟨R, hR, hTaylor⟩ := hf.exists_eq_sum_add_pow_mul (n + 1)
  let P (z : ℂ) := ∑ m ∈ Finset.range (n + 1), taylorCoeff f m * h z ^ m
  let E (z : ℂ) := h z ^ (n + 1) * R (h z)
  have hterms (m : ℕ) : AnalyticAt ℂ (fun z => taylorCoeff f m * h z ^ m) 0 :=
    analyticAt_const.mul (hh.pow m)
  have hP : AnalyticAt ℂ P 0 := Finset.analyticAt_fun_sum _ fun m _ => hterms m
  have hRh : AnalyticAt ℂ (R ∘ h) 0 := (h₀.symm ▸ hR : AnalyticAt ℂ R (h 0)).comp hh
  have hE : AnalyticAt ℂ E 0 := (hh.pow _).mul hRh
  have horder : 1 ≤ analyticOrderAt h 0 :=
    Order.one_le_iff_ne_zero.mpr (hh.analyticOrderAt_ne_zero.mpr h₀)
  have horderE : (↑(n + 1) : ℕ∞) ≤ analyticOrderAt E 0 := by
    change (↑(n + 1) : ℕ∞) ≤ analyticOrderAt (h ^ (n + 1) * (R ∘ h)) 0
    rw [analyticOrderAt_mul (hh.pow _) hRh, analyticOrderAt_pow hh]
    calc
      _ = (n + 1) • (1 : ℕ∞) := (nsmul_one _).symm
      _ ≤ (n + 1) • analyticOrderAt h 0 := nsmul_le_nsmul_right horder _
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hcoeffE : taylorCoeff E n = 0 := by
    rw [taylorCoeff, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hE).mp horderE
      n (Nat.lt_succ_self n), zero_div]
  have hcomp : f ∘ h = fun z => P z + E z := by
    funext z
    rw [Function.comp_apply, hTaylor (h z)]
    simp only [P, E, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by
      unfold taylorCoeff
      ring
  rw [hcomp, taylorCoeff_add hP hE, hcoeffE, add_zero]
  calc
    _ = ∑ m ∈ Finset.range (n + 1), taylorCoeff (fun z => taylorCoeff f m * h z ^ m) n := by
      unfold P
      rw [taylorCoeff, iteratedDeriv_fun_sum (fun m _ => (hterms m).contDiffAt), Finset.sum_div]
      rfl
    _ = _ := Finset.sum_congr rfl fun m _ => taylorCoeff_const_mul (hh.pow m) _ n

/-- Finite conformal re-expansion of an analytic germ in the chosen disk coordinate. -/
theorem Chart.taylorCoeff_pullback (chart : Chart) (d : InitialData)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeff (f ∘ chart.inverse d) n =
      ∑ m ∈ Finset.range (n + 1),
        taylorCoeff f m * taylorCoeff (fun z => chart.inverse d z ^ m) n :=
  taylorCoeff_comp_of_zero hf
    ((chart.inverse_differentiable d).analyticAt (isOpen_ball.mem_nhds zero_mem_unitDisk))
    (chart.inverse_zero d) n

/-- Taylor data for the angle, speed, sine, and cosine of a disk solution. -/
def diskCoefficients (u : ℂ → ℂ × ℂ) : Coefficients where
  angle := taylorCoeff (fun z => (u z).1)
  speed := taylorCoeff (fun z => (u z).2)
  sine := taylorCoeff (fun z => Complex.sin (u z).1)
  cosine := taylorCoeff (fun z => Complex.cos (u z).1)

theorem IsDiskSolution.angle_hasDeriv {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u)
    {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt (fun w => (u w).1) (deriv (chart.inverse d) z * (u z).2) z :=
  by simpa only [Prod.smul_fst, complexField, smul_eq_mul] using!
    hasDerivAt_fst (hu.derivative z hz)

theorem IsDiskSolution.speed_hasDeriv {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u)
    {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt (fun w => (u w).2)
      (deriv (chart.inverse d) z * (-(d.damping : ℂ) * (u z).2 - Complex.sin (u z).1)) z :=
  by simpa only [Prod.smul_snd, complexField, smul_eq_mul] using!
    hasDerivAt_snd (hu.derivative z hz)

theorem IsDiskSolution.angle_differentiable {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) :
    DifferentiableOn ℂ (fun z => (u z).1) unitDisk :=
  fun _ hz => (hu.angle_hasDeriv hz).differentiableAt.differentiableWithinAt

theorem IsDiskSolution.speed_differentiable {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u) :
    DifferentiableOn ℂ (fun z => (u z).2) unitDisk :=
  fun _ hz => (hu.speed_hasDeriv hz).differentiableAt.differentiableWithinAt

/-- The scalar angle equation after changing from normalized time to the disk coordinate. -/
theorem IsDiskSolution.scalar_ode {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u)
    {z : ℂ} (hz : z ∈ unitDisk) :
    let A := fun w => (u w).1
    let D := deriv (chart.inverse d)
    D z * deriv (deriv A) z - deriv D z * deriv A z +
      (d.damping : ℂ) * D z ^ 2 * deriv A z + D z ^ 3 * Complex.sin (A z) = 0 :=
  let A (w : ℂ) := (u w).1
  let V (w : ℂ) := (u w).2
  let D := deriv (chart.inverse d)
  have hD : DifferentiableAt ℂ D z :=
    ((chart.inverse_differentiable d).analyticAt (isOpen_ball.mem_nhds hz)).deriv.differentiableAt
  have hA' : deriv A =ᶠ[𝓝 z] fun w => D w * V w :=
    (show ∀ᶠ w in 𝓝 z, w ∈ unitDisk from isOpen_ball.mem_nhds hz).mono
      fun _ hw => (hu.angle_hasDeriv hw).deriv
  have hA'' := hA'.deriv_eq.trans (hD.hasDerivAt.mul (hu.speed_hasDeriv hz)).deriv
  show D z * deriv (deriv A) z - deriv D z * deriv A z +
      (d.damping : ℂ) * D z ^ 2 * deriv A z + D z ^ 3 * Complex.sin (A z) = 0 by
    rw [hA'', (hu.angle_hasDeriv hz).deriv]
    dsimp only [A, D]
    ring

/-- The quadratic recurrence applies near zero for an analytic time derivative multiplier. -/
theorem SatisfiesRecurrence.of_complexField {d : InitialData} {u : ℂ → ℂ × ℂ}
    {D : ℂ → ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 (0 : ℂ))
    (h₀ : u 0 = complexState (d.angle, d.speed)) (hD : AnalyticAt ℂ D 0)
    (hu : ∀ z ∈ s, HasDerivAt u (D z • complexField d.damping (u z)) z) :
    SatisfiesRecurrence d (taylorCoeff D) (diskCoefficients u) :=
  let A (z : ℂ) := (u z).1
  let V (z : ℂ) := (u z).2
  let S (z : ℂ) := Complex.sin (A z)
  let C (z : ℂ) := Complex.cos (A z)
  have hevent : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ s := hs
  have hangle (z : ℂ) (hz : z ∈ s) : HasDerivAt A (D z * V z) z :=
    by simpa only [A, V, Prod.smul_fst, complexField, smul_eq_mul] using!
      hasDerivAt_fst (hu z hz)
  have hspeed (z : ℂ) (hz : z ∈ s) :
      HasDerivAt V (D z * (-(d.damping : ℂ) * V z - S z)) z :=
    by simpa only [A, V, S, Prod.smul_snd, complexField, smul_eq_mul] using!
      hasDerivAt_snd (hu z hz)
  have hA : AnalyticAt ℂ A 0 := DifferentiableOn.analyticAt
    (fun z hz => (hangle z hz).differentiableAt.differentiableWithinAt) hs
  have hV : AnalyticAt ℂ V 0 := DifferentiableOn.analyticAt
    (fun z hz => (hspeed z hz).differentiableAt.differentiableWithinAt) hs
  have hS : AnalyticAt ℂ S 0 := (Complex.differentiable_sin.analyticAt (A 0)).comp hA
  have hC : AnalyticAt ℂ C 0 := (Complex.differentiable_cos.analyticAt (A 0)).comp hA
  have hsine (z : ℂ) (hz : z ∈ s) : HasDerivAt S (D z * (V z * C z)) z :=
    ((Complex.hasDerivAt_sin (A z)).comp z (hangle z hz)).congr_deriv (by ring)
  have hcosine (z : ℂ) (hz : z ∈ s) : HasDerivAt C (D z * (-(V z * S z))) z :=
    ((Complex.hasDerivAt_cos (A z)).comp z (hangle z hz)).congr_deriv (by ring)
  { angle_zero := by simp [diskCoefficients, h₀, complexState]
    speed_zero := by simp [diskCoefficients, h₀, complexState]
    sine_zero := by simp [diskCoefficients, h₀, complexState]
    cosine_zero := by simp [diskCoefficients, h₀, complexState]
    angle_succ := fun n =>
      calc
        _ = taylorCoeff (deriv A) n := taylorCoeff_deriv A n
        _ = taylorCoeff (fun z => D z * V z) n :=
          taylorCoeff_congr (hevent.mono fun z hz => (hangle z hz).deriv) n
        _ = _ := taylorCoeff_mul hD hV n
    speed_succ := fun n =>
      let F (z : ℂ) := -(d.damping : ℂ) * V z - S z
      have hF : AnalyticAt ℂ F 0 := (analyticAt_const.mul hV).sub hS
      have he : taylorCoeff F = fun j => -(d.damping : ℂ) * taylorCoeff V j - taylorCoeff S j :=
        funext fun j => (taylorCoeff_sub (analyticAt_const.mul hV) hS j).trans
          (congrArg (· - taylorCoeff S j) (taylorCoeff_const_mul hV _ j))
      calc
        _ = taylorCoeff (deriv V) n := taylorCoeff_deriv V n
        _ = taylorCoeff (fun z => D z * F z) n :=
          taylorCoeff_congr (hevent.mono fun z hz => (hspeed z hz).deriv) n
        _ = convolution (taylorCoeff D) (taylorCoeff F) n := taylorCoeff_mul hD hF n
        _ = _ := congrArg (fun f => convolution (taylorCoeff D) f n) he
    sine_succ := fun n =>
      have he : taylorCoeff (fun z => V z * C z) =
          convolution (taylorCoeff V) (taylorCoeff C) := funext (taylorCoeff_mul hV hC)
      calc
        _ = taylorCoeff (deriv S) n := taylorCoeff_deriv S n
        _ = taylorCoeff (fun z => D z * (V z * C z)) n :=
          taylorCoeff_congr (hevent.mono fun z hz => (hsine z hz).deriv) n
        _ = convolution (taylorCoeff D) (taylorCoeff (fun z => V z * C z)) n :=
          taylorCoeff_mul hD (hV.mul hC) n
        _ = _ := congrArg (fun f => convolution (taylorCoeff D) f n) he
    cosine_succ := fun n =>
      let F (z : ℂ) := -(V z * S z)
      have he : taylorCoeff F = fun j => -convolution (taylorCoeff V) (taylorCoeff S) j :=
        funext fun j => (taylorCoeff_neg (fun z => V z * S z) j).trans
          (congrArg Neg.neg (taylorCoeff_mul hV hS j))
      calc
        _ = taylorCoeff (deriv C) n := taylorCoeff_deriv C n
        _ = taylorCoeff (fun z => D z * F z) n :=
          taylorCoeff_congr (hevent.mono fun z hz => (hcosine z hz).deriv) n
        _ = convolution (taylorCoeff D) (taylorCoeff F) n := taylorCoeff_mul hD (hV.mul hS).neg n
        _ = _ := congrArg (fun f => convolution (taylorCoeff D) f n) he }

theorem IsDiskSolution.recurrence {d : InitialData} {y : ℝ → ℝ × ℝ}
    {chart : Chart} {u : ℂ → ℂ × ℂ} (hu : IsDiskSolution d y chart u)
    (hy : IsTrajectory d y) :
    SatisfiesRecurrence d (taylorCoeff (deriv (chart.inverse d))) (diskCoefficients u) :=
  have h₀ : u 0 = complexState (d.angle, d.speed) :=
    by simpa only [chart.coordinate_zero, Complex.ofReal_zero, hy.initial] using
      hu.agrees 0 (chart.nonneg_subset_domain d (show 0 ∈ Ici (0 : ℝ) from le_rfl))
  have hs : unitDisk ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds zero_mem_unitDisk
  SatisfiesRecurrence.of_complexField hs h₀
    ((chart.inverse_differentiable d).analyticAt hs).deriv hu.derivative

private theorem convolution_congr {a b c e : ℕ → ℂ} {n : ℕ}
    (ha : ∀ j ≤ n, a j = b j) (hc : ∀ j ≤ n, c j = e j) :
    convolution a c n = convolution b e n :=
  Finset.sum_congr rfl fun j hj =>
    congrArg₂ (· * ·) (ha j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (hc (n - j) (Nat.sub_le _ _))

theorem SatisfiesRecurrence.unique {d : InitialData} {h' : ℕ → ℂ} {a b : Coefficients}
    (ha : SatisfiesRecurrence d h' a) (hb : SatisfiesRecurrence d h' b) : a = b :=
  have heq (n : ℕ) : a.angle n = b.angle n ∧ a.speed n = b.speed n ∧
      a.sine n = b.sine n ∧ a.cosine n = b.cosine n :=
    n.strong_induction_on fun n ih =>
      match n with
      | 0 => ⟨ha.angle_zero.trans hb.angle_zero.symm, ha.speed_zero.trans hb.speed_zero.symm,
          ha.sine_zero.trans hb.sine_zero.symm, ha.cosine_zero.trans hb.cosine_zero.symm⟩
      | k + 1 =>
        have hprev (j : ℕ) (h : j ≤ k) := ih j (Nat.lt_succ_of_le h)
        have cancel {x y v w : ℂ} (hx : (k + 1 : ℂ) * x = v)
            (hy : (k + 1 : ℂ) * y = w) (he : v = w) : x = y :=
          mul_left_cancel₀ (show (k + 1 : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
            (hx.trans (he.trans hy.symm))
        ⟨cancel (ha.angle_succ k) (hb.angle_succ k)
          (convolution_congr (fun _ _ => rfl) (fun j hj => (hprev j hj).2.1)),
         cancel (ha.speed_succ k) (hb.speed_succ k)
          (convolution_congr (fun _ _ => rfl) (fun j hj =>
            congrArg₂ (fun v s => -(d.damping : ℂ) * v - s)
              (hprev j hj).2.1 (hprev j hj).2.2.1)),
         cancel (ha.sine_succ k) (hb.sine_succ k)
          (convolution_congr (fun _ _ => rfl) (fun _ hj =>
            convolution_congr (fun j hj' => (hprev j (hj'.trans hj)).2.1)
              (fun j hj' => (hprev j (hj'.trans hj)).2.2.2))),
         cancel (ha.cosine_succ k) (hb.cosine_succ k)
          (convolution_congr (fun _ _ => rfl) (fun _ hj =>
            congrArg Neg.neg (convolution_congr (fun j hj' => (hprev j (hj'.trans hj)).2.1)
              (fun j hj' => (hprev j (hj'.trans hj)).2.2.1))))⟩
  show Coefficients.mk a.angle a.speed a.sine a.cosine =
      Coefficients.mk b.angle b.speed b.sine b.cosine by
    rw [funext (fun n => (heq n).1), funext (fun n => (heq n).2.1),
      funext (fun n => (heq n).2.2.1), funext (fun n => (heq n).2.2.2)]

/-- The first-order angle and speed terms and the second-order angle term. -/
theorem SatisfiesRecurrence.low_order {d : InitialData} {h' : ℕ → ℂ} {c : Coefficients}
    (h : SatisfiesRecurrence d h' c) :
    let acceleration := -((d.damping : ℂ) * d.speed + (Real.sin d.angle : ℂ))
    c.angle 1 = (d.speed : ℂ) * h' 0 ∧ c.speed 1 = acceleration * h' 0 ∧
      2 * c.angle 2 = (d.speed : ℂ) * h' 1 + acceleration * h' 0 ^ 2 := by
  have ha := h.angle_succ 0
  have hv := h.speed_succ 0
  have ha₂ := h.angle_succ 1
  norm_num [convolution, h.speed_zero] at ha
  norm_num [convolution, h.speed_zero, h.sine_zero] at hv
  norm_num [convolution, Finset.sum_range_succ, h.speed_zero] at ha₂
  refine ⟨ha.trans (mul_comm _ _), ?_, ?_⟩
  · rw [hv, Complex.ofReal_sin]
    ring
  · rw [ha₂, hv, Complex.ofReal_sin]
    ring

/-- An integer turn of the initial angle changes only the constant angle coefficient. -/
theorem SatisfiesRecurrence.shift_angle {d : InitialData} {chart : Chart} {c : Coefficients}
    (h : SatisfiesRecurrence d (taylorCoeff (deriv (chart.inverse d))) c) (m : ℤ) :
    let shift : ℝ := m * (2 * Real.pi)
    let shifted := {d with angle := d.angle + shift}
    let shiftedCoeffs :=
      {c with angle := fun n => if n = 0 then c.angle n + (shift : ℂ) else c.angle n}
    SatisfiesRecurrence shifted (taylorCoeff (deriv (chart.inverse shifted))) shiftedCoeffs := by
  dsimp only
  rw [chart.inverse_shift_angle]
  exact
    { angle_zero := by simp only [ite_true, h.angle_zero, Complex.ofReal_add]
      speed_zero := h.speed_zero
      sine_zero := h.sine_zero.trans (congrArg Complex.ofReal
        (Real.sin_add_int_mul_two_pi d.angle m)).symm
      cosine_zero := h.cosine_zero.trans (congrArg Complex.ofReal
        (Real.cos_add_int_mul_two_pi d.angle m)).symm
      angle_succ := fun n => by
        simpa only [ite_eq_right (Nat.add_one_ne_zero n)] using! h.angle_succ n
      speed_succ := h.speed_succ
      sine_succ := h.sine_succ
      cosine_succ := h.cosine_succ }

private theorem unitDisk_eq_eball : unitDisk = eball (0 : ℂ) 1 := by
  simpa only [unitDisk, ENNReal.coe_one, NNReal.coe_one] using
    (Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0))).symm

theorem hasTaylorOnDisk {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)) 0 1 :=
  have H := (hf.analyticAt (isOpen_ball.mem_nhds zero_mem_unitDisk)).hasFPowerSeriesAt
  have hball (r : ℝ≥0) (hpos : 0 < r) (hr : (r : ℝ≥0∞) < 1) :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)) 0 r :=
    have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
    have hsub : closedBall (0 : ℂ) (r : ℝ) ⊆ unitDisk :=
      fun z hz => mem_unitDisk.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr')
    match H with
    | ⟨_, hs⟩ => hs.exchange_radius ((hf.mono hsub).hasFPowerSeriesOnBall hpos)
  { r_le := ENNReal.le_of_forall_pos_nnreal_lt
      fun r hpos hr => (hball r hpos hr).r_le
    r_pos := zero_lt_one
    hasSum := fun {z} hz =>
      match ENNReal.lt_iff_exists_nnreal_btwn.mp (mem_eball_zero_iff.mp hz) with
      | ⟨r, hz', hr⟩ =>
        (hball r (ENNReal.coe_pos.mp (zero_le.trans_lt hz')) hr).hasSum
          (mem_eball_zero_iff.mpr hz') }

theorem taylor_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) {z : ℂ}
    (hz : z ∈ unitDisk) : HasSum (fun n => taylorCoeff f n * z ^ n) (f z) :=
  by simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    (hasTaylorOnDisk hf).hasSum (unitDisk_eq_eball ▸ hz)

theorem taylor_absolute {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) {z : ℂ}
    (hz : z ∈ unitDisk) : Summable (fun n => ‖taylorCoeff f n * z ^ n‖) :=
  by simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)).summable_norm_apply
      (eball_subset_eball (hasTaylorOnDisk hf).r_le (unitDisk_eq_eball ▸ hz))

theorem taylor_uniform {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    TendstoUniformlyOn (fun N => truncation (taylorCoeff f) N) f atTop (closedBall 0 r) :=
  let R : ℝ≥0 := ⟨r, hr₀⟩
  have hR : (R : ℝ≥0∞) < 1 := by exact_mod_cast (show (R : ℝ) < 1 from hr₁)
  have hs : Summable (fun n : ℕ => ‖taylorCoeff f n‖ * r ^ n) := by
    simpa only [FormalMultilinearSeries.ofScalars_norm] using!
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)).summable_norm_mul_pow
        (hR.trans_le (hasTaylorOnDisk hf).r_le)
  have h := tendstoUniformlyOn_tsum_nat (s := closedBall (0 : ℂ) r)
    (f := fun n z => taylorCoeff f n * z ^ n) hs
    (fun n z hz => calc
      ‖taylorCoeff f n * z ^ n‖ = ‖taylorCoeff f n‖ * ‖z‖ ^ n := by
        rw [Complex.norm_mul, Complex.norm_pow]
      _ ≤ ‖taylorCoeff f n‖ * r ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) n) (norm_nonneg _))
  have h' := h.congr_right (fun z hz =>
    (taylor_hasSum hf (mem_unitDisk.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr₁))).tsum_eq)
  fun v hv => (tendsto_add_atTop_nat 1).eventually (h' v hv)

theorem taylorCoeff_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {ρ H : ℝ} {c : ℂ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hb : ∀ w ∈ sphere (0 : ℂ) ρ, ‖f w - c‖ ≤ H) {n : ℕ} (hn : 0 < n) :
    ‖taylorCoeff f n‖ ≤ H / ρ ^ n :=
  let g (z : ℂ) := f z - c
  have hsub : closedBall (0 : ℂ) ρ ⊆ unitDisk :=
    fun z hz => mem_unitDisk.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hρ₁)
  have hdiff : DiffContOnCl ℂ g (ball 0 ρ) :=
    ((hf.sub_const c).mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ₀ hdiff hb
  have ha := hf.analyticAt (isOpen_ball.mem_nhds zero_mem_unitDisk)
  have he : taylorCoeff g n = taylorCoeff f n :=
    (taylorCoeff_sub ha analyticAt_const n).trans (by
      simp [taylorCoeff, iteratedDeriv_const, Nat.ne_of_gt hn])
  calc
    ‖taylorCoeff f n‖ = ‖iteratedDeriv n g 0‖ / (n.factorial : ℝ) := by
      rw [← he, taylorCoeff, norm_div, Complex.norm_natCast]
    _ ≤ ((n.factorial : ℝ) * H / ρ ^ n) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = _ := by field [show (n.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n,
      (pow_pos hρ₀ n).ne']

theorem taylor_tail {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) {ρ H : ℝ} {c : ℂ}
    (hρ : ρ < 1) (hb : ∀ w ∈ sphere (0 : ℂ) ρ, ‖f w - c‖ ≤ H)
    {z : ℂ} (hz : ‖z‖ < ρ) (N : ℕ) :
    ‖f z - truncation (taylorCoeff f) N z‖ ≤ tailBound H ρ ‖z‖ N :=
  let q := ‖z‖ / ρ
  let a (n : ℕ) := taylorCoeff f n * z ^ n
  have hρ₀ := (norm_nonneg z).trans_lt hz
  have hq₀ : 0 ≤ q := div_nonneg (norm_nonneg _) hρ₀.le
  have hq₁ : q < 1 := (div_lt_one hρ₀).mpr hz
  have hz' := mem_unitDisk.mpr (hz.trans hρ)
  have ha : Summable (fun n => ‖a n‖) := taylor_absolute hf hz'
  have ht : Summable (fun n : ℕ => ‖a (n + (N + 1))‖) :=
    (summable_nat_add_iff (N + 1)).mpr ha
  have hsplit : truncation (taylorCoeff f) N z + ∑' n : ℕ, a (n + (N + 1)) = f z :=
    (ha.of_norm.sum_add_tsum_nat_add (N + 1)).trans (taylor_hasSum hf hz').tsum_eq
  have he : f z - truncation (taylorCoeff f) N z = ∑' n : ℕ, a (n + (N + 1)) :=
    (eq_sub_of_add_eq' hsplit).symm
  calc
    ‖f z - truncation (taylorCoeff f) N z‖ = ‖∑' n : ℕ, a (n + (N + 1))‖ := congrArg norm he
    _ ≤ ∑' n : ℕ, ‖a (n + (N + 1))‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' n : ℕ, (H * q ^ (N + 1)) * q ^ n :=
      ht.tsum_le_tsum (fun n =>
        let m := n + (N + 1)
        have hm : 0 < m := by omega
        calc
          ‖a m‖ = ‖taylorCoeff f m‖ * ‖z‖ ^ m := by
            rw [show a m = taylorCoeff f m * z ^ m from rfl, Complex.norm_mul, Complex.norm_pow]
          _ ≤ (H / ρ ^ m) * ‖z‖ ^ m := mul_le_mul_of_nonneg_right
            (taylorCoeff_bound hf hρ₀ hρ hb hm) (pow_nonneg (norm_nonneg _) _)
          _ = H * q ^ m := by simp [q, div_pow, div_mul_eq_mul_div, mul_div_assoc]
          _ = (H * q ^ (N + 1)) * q ^ n := by
            simp only [m, pow_add, mul_comm, mul_left_comm])
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _)
    _ = tailBound H ρ ‖z‖ N := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, tailBound, div_eq_mul_inv]

@[simp] theorem truncation_zero_coordinate (a : ℕ → ℂ) (N : ℕ) :
    truncation a N 0 = a 0 :=
  calc
    truncation a N 0 = a 0 * (0 : ℂ) ^ (0 : ℕ) :=
      Finset.sum_eq_single 0 (fun n _ hn => by simp [zero_pow hn])
        (fun h => (h (Finset.mem_range.mpr (Nat.succ_pos N))).elim)
    _ = _ := by simp

theorem midpoint_radius {r : ℝ} (hr : r < 1) : r < (1 + r) / 2 ∧ (1 + r) / 2 < 1 :=
  ⟨by linarith, by linarith⟩

/-- The sufficient degree given by the ceiling in the manuscript. -/
def toleranceDegree (H ρ r ε : ℝ) : ℕ :=
  (⌈Real.log (H / (ε * (1 - r / ρ))) / Real.log (ρ / r)⌉ - 1 : ℤ).toNat

theorem tailBound_toleranceDegree {H ρ r ε : ℝ} (hH : 0 < H) (hr₀ : 0 < r) (hrρ : r < ρ)
    (hε : 0 < ε) :
    tailBound H ρ r (toleranceDegree H ρ r ε) ≤ ε :=
  let q := r / ρ
  let N := toleranceDegree H ρ r ε
  let B := H / (ε * (1 - q))
  let x := Real.log B / Real.log (ρ / r)
  have hρ : 0 < ρ := hr₀.trans hrρ
  have hq₀ : 0 < q := div_pos hr₀ hρ
  have hq₁ : q < 1 := (div_lt_one hρ).mpr hrρ
  have hgap : 0 < 1 - q := sub_pos.mpr hq₁
  have hB : 0 < B := div_pos hH (mul_pos hε hgap)
  have hL := Real.log_pos ((one_lt_div hr₀).mpr hrρ)
  have hceil : ⌈x⌉ ≤ (N : ℤ) + 1 :=
    show ⌈x⌉ ≤ ((⌈x⌉ - 1).toNat : ℤ) + 1 by omega
  have hceil' : (⌈x⌉ : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hceil
  have hlog : Real.log B ≤ ((N : ℝ) + 1) * Real.log (ρ / r) :=
    (div_le_iff₀ hL).mp ((Int.le_ceil x).trans hceil')
  have hpower : B ≤ (ρ / r) ^ (N + 1) :=
    calc
      B = Real.exp (Real.log B) := (Real.exp_log hB).symm
      _ ≤ Real.exp (((N : ℝ) + 1) * Real.log (ρ / r)) := Real.exp_le_exp.mpr hlog
      _ = _ := by
        rw [← Nat.cast_succ, Real.exp_natCast_mul, Real.exp_log (div_pos hρ hr₀)]
  have hmul : (ρ / r) ^ (N + 1) * q ^ (N + 1) = 1 :=
    calc
      _ = ((ρ / r) * q) ^ (N + 1) := (mul_pow _ _ _).symm
      _ = 1 :=
        (congrArg (fun t : ℝ => t ^ (N + 1))
          (show ρ / r * (r / ρ) = 1 by field [hr₀.ne', hρ.ne'])).trans (one_pow _)
  have hle : B * q ^ (N + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpower (pow_nonneg hq₀.le _)).trans_eq hmul
  show H * q ^ (N + 1) / (1 - q) ≤ ε from
    (div_le_iff₀ hgap).2
      ((div_le_one (mul_pos hε hgap)).1
        (show H * q ^ (N + 1) / (ε * (1 - q)) ≤ 1 by
          simpa only [B, div_mul_eq_mul_div] using! hle))

@[simp] theorem tailBound_zero_coordinate (H ρ : ℝ) (N : ℕ) :
    tailBound H ρ 0 N = 0 := by
  simp [tailBound, zero_pow (Nat.succ_ne_zero N)]

end Mechanics.ExactSeries
