module

public import Mechanics.ExactSeries.Series

/-!
# Mittag-Leffler polynomials

Successive truncated Taylor translations use the cutoffs from Mittag-Leffler's 1899
construction. Uniform Cauchy estimates on disks about a real interval bound their errors.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Mechanics.ExactSeries.MittagLeffler

/-- A truncated translation acting on Taylor coefficients already multiplied by the
corresponding powers of the step. -/
private def translate {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (m + 1), ((k + j).choose j : R) * a (k + j)

private def translations {R : Type*} [Semiring R] (ms : List ℕ) (a : ℕ → R) : ℕ → R :=
  ms.foldr translate a

private def cutoff (n i : ℕ) : ℕ := n ^ (2 * (i + 1))

/-- The first `i` cutoffs at stage `n`, starting with `n ^ 2`. -/
def cutoffs (n i : ℕ) : List ℕ := (List.range i).map (cutoff n)

/-- Mittag-Leffler's polynomial of stage `n` for a Taylor coefficient sequence at zero. -/
def polynomial (a : ℕ → ℂ) (n : ℕ) : Polynomial ℂ :=
  translations (cutoffs n n)
    (fun k => Polynomial.C (a k) * (Polynomial.X * Polynomial.C ((n : ℂ)⁻¹)) ^ k) 0

@[simp] theorem polynomial_zero (a : ℕ → ℂ) : polynomial a 0 = Polynomial.C (a 0) := by
  simp [polynomial, cutoffs, translations]

private def scaleTaylorData (h : ℂ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  a k / (k.factorial : ℂ) * h ^ k

private def scaledTaylor (f : ℂ → ℂ) (z h : ℂ) (k : ℕ) : ℂ :=
  scaleTaylorData h (fun j => iteratedDeriv j f z) k

private theorem choose_div_factorial (k j : ℕ) :
    ((k + j).choose j : ℂ) / ((k + j).factorial : ℂ) =
      (k.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ :=
  have h : ((k + j).choose j : ℂ) * (k.factorial : ℂ) * (j.factorial : ℂ) =
      ((k + j).factorial : ℂ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  calc
    _ = ((k + j).choose j : ℂ) /
        (((k + j).choose j : ℂ) * (k.factorial : ℂ) * (j.factorial : ℂ)) := by rw [h]
    _ = _ := by field [hk, hj,
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left j k)))]

private theorem iteratedDeriv_iteratedDeriv (f : ℂ → ℂ) (k j : ℕ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (k + j) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply, Nat.add_comm k j]

private theorem scaledTaylor_translation_hasSum {f : ℂ → ℂ} {z h : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z R)) (hh : ‖h‖ < R) (k : ℕ) :
    HasSum (fun j => ((k + j).choose j : ℂ) * scaledTaylor f z h (k + j))
      (scaledTaylor f (z + h) h k) :=
  have hd : DifferentiableOn ℂ (iteratedDeriv k f) (ball z R) :=
    by simpa only [iteratedDeriv_eq_iterate] using
      ((hf.analyticOnNhd isOpen_ball).iterated_deriv k).differentiableOn
  have hz : z + h ∈ ball z R := mem_ball_iff_norm.mpr (by simpa only [add_sub_cancel_left] using hh)
  have hsum := (Complex.hasSum_taylorSeries_on_ball hd hz).mul_right
    (h ^ k / (k.factorial : ℂ))
  have hterm (j : ℕ) :
      ((j.factorial : ℂ)⁻¹ • (z + h - z) ^ j • iteratedDeriv j (iteratedDeriv k f) z) *
          (h ^ k / (k.factorial : ℂ)) =
        ((k + j).choose j : ℂ) * scaledTaylor f z h (k + j) :=
    calc
      _ = ((k.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) *
          iteratedDeriv (k + j) f z * h ^ (k + j) := by
        simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_iteratedDeriv, pow_add,
          div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm]
      _ = _ := by
        simp only [← choose_div_factorial, scaledTaylor, scaleTaylorData, div_eq_mul_inv,
          mul_assoc, mul_left_comm]
  have hsum' : HasSum (fun j => ((k + j).choose j : ℂ) * scaledTaylor f z h (k + j))
      (iteratedDeriv k f (z + h) * (h ^ k / (k.factorial : ℂ))) :=
    (funext hterm) ▸ hsum
  by simpa only [scaledTaylor, scaleTaylorData, div_eq_mul_inv, mul_left_comm, mul_comm] using hsum'

private theorem norm_scaledTaylor_le {f : ℂ → ℂ} {z h : ℂ} {R C : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball z R))
    (hC : ∀ w ∈ sphere z R, ‖f w‖ ≤ C) (k : ℕ) :
    ‖scaledTaylor f z h k‖ ≤ C * (‖h‖ / R) ^ k :=
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hf hC
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc
    _ = (‖iteratedDeriv k f z‖ / (k.factorial : ℝ)) * ‖h‖ ^ k := by
      rw [scaledTaylor, scaleTaylorData, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ((k.factorial : ℝ) * C / R ^ k / (k.factorial : ℝ)) * ‖h‖ ^ k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hk.le)
        (pow_nonneg (norm_nonneg h) k)
    _ = _ := by
      rw [div_pow]
      field [hk.ne', hR.ne']

private theorem translation_error {f : ℂ → ℂ} {z h : ℂ} {R C : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball z R)) (hC₀ : 0 ≤ C)
    (hC : ∀ w ∈ sphere z R, ‖f w‖ ≤ C) (hh : ‖h‖ / R ≤ 1 / 16) (m k : ℕ) :
    ‖scaledTaylor f (z + h) h k - translate m (scaledTaylor f z h) k‖ ≤
      2 * C * (1 / 8 : ℝ) ^ (m + 1) :=
  let q : ℝ := 1 / 8
  let a (j : ℕ) := ((k + j).choose j : ℂ) * scaledTaylor f z h (k + j)
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hs₀ := scaledTaylor_translation_hasSum hf.differentiableOn
    ((div_lt_one hR).mp (hh.trans_lt (by norm_num))) k
  have hterm (j : ℕ) : ‖a j‖ ≤ C * q ^ j :=
    have hchoose : ((k + j).choose j : ℝ) ≤ (2 : ℝ) ^ (k + j) :=
      by exact_mod_cast Nat.choose_le_two_pow (k + j) j
    calc
      _ = ((k + j).choose j : ℝ) * ‖scaledTaylor f z h (k + j)‖ := by
        simp only [a, norm_mul, Complex.norm_natCast]
      _ ≤ 2 ^ (k + j) * (C * (‖h‖ / R) ^ (k + j)) := mul_le_mul hchoose
        (norm_scaledTaylor_le hR hf hC _) (norm_nonneg _) (by positivity)
      _ ≤ 2 ^ (k + j) * (C * (1 / 16 : ℝ) ^ (k + j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg h) hR.le) hh _) hC₀) (by positivity)
      _ = C * q ^ (k + j) := by
        rw [show q = 2 * (1 / 16 : ℝ) from by norm_num [q], mul_pow, mul_left_comm]
      _ ≤ C * q ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀ hq₁.le (Nat.le_add_left j k)) hC₀
  have hgeom := summable_geometric_of_lt_one hq₀ hq₁
  have hs : Summable (fun j => ‖a j‖) :=
    (hgeom.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have ht : Summable (fun j => ‖a (j + (m + 1))‖) :=
    (summable_nat_add_iff (m + 1)).mpr hs
  have he : scaledTaylor f (z + h) h k - translate m (scaledTaylor f z h) k =
      ∑' j, a (j + (m + 1)) :=
    (eq_sub_of_add_eq' ((hs.of_norm.sum_add_tsum_nat_add (m + 1)).trans hs₀.tsum_eq)).symm
  calc
    _ = ‖∑' j, a (j + (m + 1))‖ := congrArg norm he
    _ ≤ ∑' j, ‖a (j + (m + 1))‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' j : ℕ, (C * q ^ (m + 1)) * q ^ j :=
      ht.tsum_le_tsum
        (fun j => by
          simpa only [pow_add, mul_comm, mul_left_comm, mul_assoc] using hterm (j + (m + 1)))
        (hgeom.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
      calc
        _ ≤ (C * q ^ (m + 1)) * 2 :=
          mul_le_mul_of_nonneg_left (by norm_num [q]) (mul_nonneg hC₀ (pow_nonneg hq₀ _))
        _ = _ := by ring

private theorem norm_translate_sub_le {a b : ℕ → ℂ} {C : ℝ} {D m k : ℕ}
    (hC : 0 ≤ C) (hk : k + m ≤ D) (h : ∀ j ≤ k + m, ‖a j - b j‖ ≤ C) :
    ‖translate m a k - translate m b k‖ ≤ (2 : ℝ) ^ (2 * D) * C :=
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      ‖((k + j).choose j : ℂ) * (a (k + j) - b (k + j))‖ ≤ (2 : ℝ) ^ D * C :=
    have hkj : k + j ≤ k + m := Nat.add_le_add_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k
    have hchoose : ((k + j).choose j : ℝ) ≤ (2 : ℝ) ^ (k + j) :=
      by exact_mod_cast Nat.choose_le_two_pow (k + j) j
    calc
      _ = ((k + j).choose j : ℝ) * ‖a (k + j) - b (k + j)‖ := by
        rw [norm_mul, Complex.norm_natCast]
      _ ≤ (2 : ℝ) ^ D * C := mul_le_mul
        (hchoose.trans (pow_le_pow_right₀ (by norm_num) (hkj.trans hk)))
        (h _ hkj) (norm_nonneg _) (by positivity)
  have hm : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ D :=
    have hmD := (Nat.le_add_left m k).trans hk
    have hp : m + 1 ≤ 2 ^ D := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hmD)
    by exact_mod_cast hp
  calc
    _ = ‖∑ j ∈ Finset.range (m + 1), ((k + j).choose j : ℂ) *
        (a (k + j) - b (k + j))‖ := by simp only [translate, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ _j ∈ Finset.range (m + 1), (2 : ℝ) ^ D * C :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ D * C) := by simp
    _ ≤ (2 : ℝ) ^ D * ((2 : ℝ) ^ D * C) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (by positivity) hC)
    _ = _ := by rw [two_mul, pow_add, mul_assoc]

private theorem norm_translations_sub_le {a b : ℕ → ℂ} {C : ℝ} {D : ℕ}
    (hC : 0 ≤ C) (h : ∀ j ≤ D, ‖a j - b j‖ ≤ C) (ms : List ℕ) (k : ℕ)
    (hk : k + ms.sum ≤ D) :
    ‖translations ms a k - translations ms b k‖ ≤ (2 : ℝ) ^ (2 * D * ms.length) * C := by
  induction ms generalizing k with
  | nil => simpa [translations] using h k (by simpa using hk)
  | cons m ms ih =>
    have hk' : k + m ≤ D := by simp only [List.sum_cons] at hk; omega
    have hb (j : ℕ) (hj : j ≤ k + m) :
        ‖translations ms a j - translations ms b j‖ ≤
          (2 : ℝ) ^ (2 * D * ms.length) * C :=
      ih j (by simp only [List.sum_cons] at hk; omega)
    calc
      _ ≤ (2 : ℝ) ^ (2 * D) * ((2 : ℝ) ^ (2 * D * ms.length) * C) :=
        norm_translate_sub_le (mul_nonneg (by positivity) hC) hk' hb
      _ = _ := by
        rw [List.length_cons, Nat.mul_succ, pow_add]
        ring

private theorem cutoffs_succ (n i : ℕ) :
    cutoffs n (i + 1) = cutoffs n i ++ [cutoff n i] := by
  simp only [cutoffs, List.range_succ, List.map_append, List.map_cons, List.map_nil]

private theorem cutoffs_length (n i : ℕ) : (cutoffs n i).length = i := by
  simp [cutoffs]

private theorem cutoffs_sum_le {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (cutoffs n i).sum ≤ n * n ^ (2 * i) :=
  have he (m : ℕ) (hm : m ∈ cutoffs n i) : m ≤ n ^ (2 * i) :=
    match List.mem_map.mp hm with
    | ⟨j, hj, heq⟩ =>
      heq ▸ (show cutoff n j ≤ n ^ (2 * i) from Nat.pow_le_pow_right hn (by
        have hj' := List.mem_range.mp hj
        omega))
  calc
    _ ≤ (cutoffs n i).length • n ^ (2 * i) := List.sum_le_length_nsmul _ _ he
    _ = i * n ^ (2 * i) := by simp [cutoffs_length]
    _ ≤ _ := Nat.mul_le_mul_right _ hi

private theorem cutoff_amplification {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    2 * (cutoffs n i).sum * (cutoffs n i).length ≤ 2 * cutoff n i :=
  calc
    _ ≤ 2 * (n * n ^ (2 * i)) * n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (cutoffs_sum_le hn hi))
        (by simpa only [cutoffs_length] using hi)
    _ = _ := by
      rw [cutoff, show 2 * (i + 1) = 2 * i + 2 by omega, pow_add, pow_two]
      ring

private theorem map_translations {R S : Type*} [Semiring R] [Semiring S]
    (g : R →+* S) (ms : List ℕ) (a : ℕ → R) (k : ℕ) :
    g (translations ms a k) = translations ms (g ∘ a) k := by
  induction ms generalizing k with
  | nil => rfl
  | cons m ms ih =>
    change g (translate m (translations ms a) k) =
      translate m (translations ms (g ∘ a)) k
    simp only [translate, map_sum, map_mul, map_natCast, ih]

private theorem polynomial_eval (a : ℕ → ℂ) (n : ℕ) (x : ℂ) :
    (polynomial a n).eval x = translations (cutoffs n n) (fun k => a k * (x / n) ^ k) 0 :=
  let b (k : ℕ) := Polynomial.C (a k) * (Polynomial.X * Polynomial.C ((n : ℂ)⁻¹)) ^ k
  calc
    _ = translations (cutoffs n n) (Polynomial.evalRingHom x ∘ b) 0 :=
      map_translations (Polynomial.evalRingHom x) (cutoffs n n) b 0
    _ = _ := congrArg (fun c => translations (cutoffs n n) c 0) (funext fun k => by
      change (b k).eval x = _
      simp only [b, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, div_eq_mul_inv])

/-- A truncated Taylor translation acting on unnormalized derivatives. -/
def translateDerivatives (h : ℂ) (m : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (h ^ j / (j.factorial : ℂ)) * a (k + j)

private theorem translate_scaled (h : ℂ) (m : ℕ) (a : ℕ → ℂ) :
    translate m (scaleTaylorData h a) = scaleTaylorData h (translateDerivatives h m a) :=
  funext fun k =>
    calc
      _ = ∑ j ∈ Finset.range (m + 1), (h ^ j / (j.factorial : ℂ)) * a (k + j) *
          ((k.factorial : ℂ)⁻¹ * h ^ k) :=
        Finset.sum_congr rfl fun j _ =>
          calc
            _ = (((k + j).choose j : ℂ) / ((k + j).factorial : ℂ)) * a (k + j) *
                h ^ (k + j) := by unfold scaleTaylorData; ring
            _ = _ := by rw [choose_div_factorial, pow_add]; ring
      _ = translateDerivatives h m a k * ((k.factorial : ℂ)⁻¹ * h ^ k) :=
        (Finset.sum_mul _ _ _).symm
      _ = _ := by simp only [scaleTaylorData, div_eq_mul_inv, mul_assoc]

private theorem translations_scaled (h : ℂ) (ms : List ℕ) (a : ℕ → ℂ) :
    translations ms (scaleTaylorData h a) =
      scaleTaylorData h (ms.foldr (translateDerivatives h) a) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change translate m (translations ms (scaleTaylorData h a)) =
      scaleTaylorData h (translateDerivatives h m (ms.foldr (translateDerivatives h) a))
    rw [ih, translate_scaled]

/-- The polynomial evaluates by successive translations of the unnormalized derivatives. -/
theorem polynomial_eval_derivatives (a : ℕ → ℂ) (n : ℕ) (x : ℂ) :
    (polynomial (fun k => a k / (k.factorial : ℂ)) n).eval x =
      (cutoffs n n).foldr (translateDerivatives (x / n)) a 0 := by
  rw [polynomial_eval]
  change translations (cutoffs n n) (scaleTaylorData (x / n) a) 0 = _
  rw [translations_scaled]
  simp [scaleTaylorData]

/-- The exponential polynomial truncated at degree `m`. -/
def truncatedExponential (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j ((j.factorial : ℂ)⁻¹)

/-- The product whose coefficients give the factorial weights at stage `n`. -/
def weightPolynomial (n : ℕ) : Polynomial ℂ :=
  ((cutoffs n n).map truncatedExponential).prod

private def derivativeShift (h : ℂ) : Module.End ℂ (ℕ → ℂ) where
  toFun a k := h * a (k + 1)
  map_add' a b := funext fun k => mul_add h (a (k + 1)) (b (k + 1))
  map_smul' c a := funext fun k => by
    change h * (c * a (k + 1)) = c * (h * a (k + 1))
    ring

private theorem derivativeShift_pow_apply (h : ℂ) (j : ℕ) (a : ℕ → ℂ) (k : ℕ) :
    (derivativeShift h ^ j) a k = h ^ j * a (k + j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change h * (derivativeShift h ^ j) a (k + 1) = _
    rw [ih, pow_succ', mul_assoc, show k + 1 + j = k + (j + 1) by omega]

private theorem evaluate_monomial_sum (h : ℂ) (s : Finset ℕ) (c a : ℕ → ℂ) (k : ℕ) :
    Polynomial.aeval (derivativeShift h) (∑ j ∈ s, Polynomial.monomial j (c j)) a k =
      ∑ j ∈ s, c j * (h ^ j * a (k + j)) := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, derivativeShift_pow_apply]

private theorem translations_eq_evaluate_product (h : ℂ) (ms : List ℕ) (a : ℕ → ℂ) :
    ms.foldr (translateDerivatives h) a =
      Polynomial.aeval (derivativeShift h) (ms.map truncatedExponential).prod a := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ← ih]
    funext k
    rw [truncatedExponential, evaluate_monomial_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring

private theorem weightPolynomial_natDegree_le (n : ℕ) :
    (weightPolynomial n).natDegree ≤ (cutoffs n n).sum := by
  have h (m : ℕ) : (truncatedExponential m).natDegree ≤ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  calc
    _ ≤ (((cutoffs n n).map truncatedExponential).map Polynomial.natDegree).sum :=
      Polynomial.natDegree_list_prod_le _
    _ ≤ _ := by
      induction cutoffs n n with
      | nil => simp
      | cons m ms ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h m) ih

/-- Appendix B's product formula for the same polynomials used in the convergence proof.
The constant stage is included by the empty product convention. -/
theorem polynomial_eq_weighted_sum (a : ℕ → ℂ) (n : ℕ) :
    polynomial a n = ∑ k ∈ Finset.range ((cutoffs n n).sum + 1),
      Polynomial.monomial k
        ((k.factorial : ℂ) * a k * (weightPolynomial n).coeff k * ((n : ℂ)⁻¹) ^ k) := by
  let derivatives (k : ℕ) := (k.factorial : ℂ) * a k
  have ha : (fun k => derivatives k / (k.factorial : ℂ)) = a := funext fun k => by
    simp [derivatives, mul_comm, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hw := (weightPolynomial n).as_sum_range' ((cutoffs n n).sum + 1)
    (Nat.lt_succ_of_le (weightPolynomial_natDegree_le n))
  apply Polynomial.funext
  intro x
  have hd := polynomial_eval_derivatives derivatives n x
  rw [ha, translations_eq_evaluate_product] at hd
  rw [hd]
  change Polynomial.aeval (derivativeShift (x / n)) (weightPolynomial n) derivatives 0 = _
  conv_lhs => rw [hw]
  rw [evaluate_monomial_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_monomial]
  simp only [zero_add, derivatives, div_eq_mul_inv, mul_pow]
  ring

private theorem translations_append {R : Type*} [Semiring R] (ms ns : List ℕ) (a : ℕ → R) :
    translations (ms ++ ns) a = translations ms (translations ns a) :=
  List.foldr_append

/-- The cutoff at the current translation dominates the accumulated loss from earlier
translations. -/
private theorem stage_error {f : ℂ → ℂ} {z h : ℂ} {R C : ℝ} {n i : ℕ}
    (hn : 2 ≤ n) (hi : i < n) (hR : 0 < R) (hC₀ : 0 ≤ C)
    (hf : DiffContOnCl ℂ f (ball z R)) (hC : ∀ w ∈ sphere z R, ‖f w‖ ≤ C)
    (hh : ‖h‖ / R ≤ 1 / 16) :
    ‖translations (cutoffs n i) (scaledTaylor f (z + h) h) 0 -
        translations (cutoffs n (i + 1)) (scaledTaylor f z h) 0‖ ≤
      2 * C * (1 / 2 : ℝ) ^ (2 * n) :=
  let m := cutoff n i
  let ms := cutoffs n i
  have hn₀ : 0 < n := by omega
  have hm : 2 * n ≤ m :=
    calc
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := (pow_two n).symm
      _ ≤ m := Nat.pow_le_pow_right hn₀ (by omega)
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hq : 0 ≤ (1 / 8 : ℝ) := by norm_num
  have hq₁ : (1 / 8 : ℝ) ≤ 1 := by norm_num
  calc
    _ = ‖translations ms (scaledTaylor f (z + h) h) 0 -
        translations ms (translate m (scaledTaylor f z h)) 0‖ := by
      rw [cutoffs_succ, translations_append]
      rfl
    _ ≤ (2 : ℝ) ^ (2 * ms.sum * ms.length) * (2 * C * (1 / 8 : ℝ) ^ (m + 1)) :=
      norm_translations_sub_le (mul_nonneg (mul_nonneg (by norm_num) hC₀) (pow_nonneg hq _))
        (fun j _ => translation_error hR hf hC₀ hC hh m j) ms 0 (by simp)
    _ ≤ (2 : ℝ) ^ (2 * m) * (2 * C * (1 / 8 : ℝ) ^ m) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (cutoff_amplification hn₀ hi.le))
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq₁ (Nat.le_succ m))
          (mul_nonneg (by norm_num) hC₀)) (by positivity) (by positivity)
    _ = 2 * C * (1 / 2 : ℝ) ^ m := by
      rw [pow_mul]
      calc
        _ = 2 * C * (((2 : ℝ) ^ 2) ^ m * (1 / 8 : ℝ) ^ m) := by ring
        _ = _ := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hhalf (by norm_num) hm)
      (mul_nonneg (by norm_num) hC₀)

/-- A uniform geometric error bound once the translation step fits in the complex disks. -/
theorem polynomial_error_on_interval {f : ℂ → ℂ} {T R C : ℝ}
    (hR : 0 < R) (hC₀ : 0 ≤ C)
    (hf : ∀ x : ℝ, |x| ≤ T → DiffContOnCl ℂ f (ball (x : ℂ) R))
    (hC : ∀ x : ℝ, |x| ≤ T → ∀ w ∈ sphere (x : ℂ) R, ‖f w‖ ≤ C)
    {n : ℕ} (hn : 2 ≤ n) (hs : T / n / R ≤ 1 / 16) {x : ℝ} (hx : |x| ≤ T) :
    ‖f x - (polynomial (taylorCoeff f) n).eval (x : ℂ)‖ ≤ 2 * C * (1 / 2 : ℝ) ^ n :=
  let s : ℝ := x / n
  let h := (s : ℂ)
  let center (i : ℕ) : ℝ := x - i * s
  let approx (i : ℕ) := translations (cutoffs n i) (scaledTaylor f (center i : ℂ) h) 0
  let E := 2 * C * (1 / 2 : ℝ) ^ (2 * n)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hstep : ‖h‖ / R ≤ 1 / 16 :=
    calc
      _ = |x| / n / R := by
        simp only [h, s, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hnR]
      _ ≤ _ := (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hx hnR.le) hR.le).trans hs
  have hcenter {i : ℕ} (hi : i ≤ n) : |center i| ≤ T :=
    have hcoef : (0 : ℝ) ≤ 1 - (i : ℝ) / n :=
      sub_nonneg.mpr ((div_le_one hnR).mpr (by exact_mod_cast hi))
    have hcoef' : (1 : ℝ) - (i : ℝ) / n ≤ 1 :=
      sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hnR.le)
    calc
      |center i| = |(1 - (i : ℝ) / n) * x| := congrArg abs (by unfold center s; ring)
      _ = (1 - (i : ℝ) / n) * |x| := by rw [abs_mul, abs_of_nonneg hcoef]
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hcoef' (abs_nonneg _)
      _ ≤ T := by simpa only [one_mul] using hx
  have hcenter_step (i : ℕ) : (center (i + 1) : ℂ) + h = (center i : ℂ) :=
    have he : center (i + 1) + s = center i := by
      simp only [center, Nat.cast_add, Nat.cast_one]
      ring
    by simpa only [h, ← Complex.ofReal_add] using congrArg Complex.ofReal he
  have hinc (i : ℕ) (hi : i < n) : ‖approx i - approx (i + 1)‖ ≤ E :=
    have hb := hcenter (Nat.succ_le_of_lt hi)
    have herr := stage_error (h := h) hn hi hR hC₀ (hf _ hb) (hC _ hb) hstep
    by simpa only [approx, hcenter_step, E] using herr
  have hprefix (i : ℕ) (hi : i ≤ n) : ‖f x - approx i‖ ≤ (i : ℝ) * E := by
    induction i with
    | zero => simp [approx, cutoffs, translations, scaledTaylor, scaleTaylorData, center]
    | succ i ih =>
      calc
        _ = ‖(f x - approx i) + (approx i - approx (i + 1))‖ := congrArg norm (by ring)
        _ ≤ ‖f x - approx i‖ + ‖approx i - approx (i + 1)‖ := norm_add_le _ _
        _ ≤ (i : ℝ) * E + E := add_le_add (ih (Nat.le_of_succ_le hi)) (hinc i hi)
        _ = _ := by simp only [Nat.cast_succ, add_mul, one_mul]
  have hfinal : center n = 0 := by
    simp only [center, s, mul_div_cancel₀ _ hnR.ne', sub_self]
  have hval : (polynomial (taylorCoeff f) n).eval (x : ℂ) = approx n := by
    rw [polynomial_eval]
    have hh : (x : ℂ) / n = h := by simp [h, s, Complex.ofReal_div]
    simp only [hh, approx, hfinal, Complex.ofReal_zero]
    rfl
  have hn₂ : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hprod : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ ≤ (n : ℝ) * E := hval.symm ▸ hprefix n le_rfl
    _ ≤ (2 : ℝ) ^ n * E := mul_le_mul_of_nonneg_right hn₂
      (mul_nonneg (mul_nonneg (by norm_num) hC₀) (by positivity))
    _ = 2 * C * (((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n) := by
      simp only [E, show 2 * n = n + n from two_mul n, pow_add]
      ring
    _ = _ := by rw [hprod, one_mul]

/-- Uniform convergence on a real interval with a common radius and Cauchy bound. -/
theorem tendstoUniformlyOn_polynomial_of_disks {f : ℂ → ℂ} {T R C : ℝ}
    (hR : 0 < R) (hC₀ : 0 ≤ C)
    (hf : ∀ x : ℝ, |x| ≤ T → DiffContOnCl ℂ f (ball (x : ℂ) R))
    (hC : ∀ x : ℝ, |x| ≤ T → ∀ w ∈ sphere (x : ℂ) R, ‖f w‖ ≤ C) :
    TendstoUniformlyOn (fun n (x : ℝ) => (polynomial (taylorCoeff f) n).eval (x : ℂ))
      (fun x => f x) atTop (Icc (-T) T) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (16 * T / R)
  have hlimit : Tendsto (fun n : ℕ => 2 * C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  refine ((eventually_ge_atTop (max 2 n₀)).and (hlimit.eventually (gt_mem_nhds hε))).mono
    fun n hn x hx => ?_
  have hn₂ := (le_max_left 2 n₀).trans hn.1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h₁ : 16 * T / R ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast (le_max_right 2 n₀).trans hn.1)
  have hsmall : T / n / R ≤ 1 / 16 :=
    (div_le_iff₀ hR).mpr ((div_le_iff₀ hnR).mpr (by linarith [(div_le_iff₀ hR).mp h₁]))
  simpa only [dist_eq_norm] using
    (polynomial_error_on_interval hR hC₀ hf hC hn₂ hsmall (abs_le.mpr hx)).trans_lt hn.2

/-- The telescoping polynomial summands of Mittag-Leffler's series. -/
def term (a : ℕ → ℂ) : ℕ → Polynomial ℂ
  | 0 => polynomial a 0
  | n + 1 => polynomial a (n + 1) - polynomial a n

theorem sum_term (a : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), term a j) = polynomial a n := by
  induction n with
  | zero => simp [term]
  | succ n ih => rw [Finset.sum_range_succ, ih, term, ← add_sub_assoc, add_sub_cancel_left]

end Mechanics.ExactSeries.MittagLeffler

namespace Mechanics.ExactSeries

private theorem normalizedMittagLeffler {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) :
    ∃ c : Coefficients, SatisfiesRecurrence d (fun n => if n = 0 then 1 else 0) c ∧
      ∀ T : ℝ, 0 ≤ T →
        TendstoUniformlyOn (fun n (x : ℝ) => (MittagLeffler.polynomial c.angle n).eval (x : ℂ))
          (fun x => ((y x).1 : ℂ)) atTop (Icc (-T) T) := by
  obtain ⟨u, hu⟩ := exists_bilateralComplexExtension hy
  have hsub (x : ℝ) : ball (x : ℂ) (bilateralRadius d x) ⊆
      timeDiskUnion univ (bilateralRadius d) :=
    fun _ hw => mem_iUnion.mpr ⟨⟨x, mem_univ _⟩, hw⟩
  have hagree (x : ℝ) : u x = complexState (y x) :=
    hu.agrees x (hsub x (mem_ball_self (bilateralRadius_pos d x)))
  have h₀ : u 0 = complexState (d.angle, d.speed) := by
    simpa only [Complex.ofReal_zero, hy.initial] using hagree 0
  have hopen : IsOpen (timeDiskUnion univ (bilateralRadius d)) :=
    isOpen_iUnion fun _ => isOpen_ball
  have hs : timeDiskUnion univ (bilateralRadius d) ∈ 𝓝 (0 : ℂ) :=
    hopen.mem_nhds (by
      simpa only [Complex.ofReal_zero] using hsub 0 (mem_ball_self (bilateralRadius_pos d 0)))
  have hrec := SatisfiesRecurrence.of_complexField (D := fun _ : ℂ => (1 : ℂ))
    hs h₀ analyticAt_const (fun z hz => by simpa only [one_smul] using hu.derivative z hz)
  refine ⟨diskCoefficients u, ?_, fun T hT => ?_⟩
  · simpa only [show taylorCoeff (fun _ => (1 : ℂ)) = _ from funext (taylorCoeff_const 1)]
      using hrec
  let f (w : ℂ) := (u w).1
  let R := bilateralRadius d T / 2
  have hR : 0 < R := half_pos (bilateralRadius_pos d T)
  have hr (x : ℝ) (hx : |x| ≤ T) : R < bilateralRadius d x :=
    have hle : bilateralRadius d T ≤ bilateralRadius d x :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonneg hT] using hx)
          d.growthRate_pos.le))) (localRadius_pos d.damping_nonneg (abs_nonneg _)).le
    (half_lt_self (bilateralRadius_pos d T)).trans_le hle
  have hdiff (x : ℝ) (hx : |x| ≤ T) : DifferentiableOn ℂ f (closedBall (x : ℂ) R) :=
    fun w hw =>
      have hd := hasDerivAt_fst (hu.derivative w (hsub x (closedBall_subset_ball (hr x hx) hw)))
      hd.differentiableAt.differentiableWithinAt
  have hcont : Continuous (fun x => (y x).1) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fst (hy.hasDeriv x)).continuousAt
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc (a := -T) (b := T)).image hcont).isBounded
  have hB₀ : 0 ≤ B := (norm_nonneg ((y 0).1)).trans
    (hB _ (mem_image_of_mem _ ⟨neg_nonpos.mpr hT, hT⟩))
  have hb (x : ℝ) (hx : |x| ≤ T) (w : ℂ) (hw : w ∈ sphere (x : ℂ) R) : ‖f w‖ ≤ B + 1 :=
    have hw' := closedBall_subset_ball (hr x hx) (sphere_subset_closedBall hw)
    have hinc : ‖f w - ((y x).1 : ℂ)‖ ≤ 1 :=
      (norm_fst_le (u w - complexState (y x))).trans (hu.increment x (mem_univ _) w hw')
    have hreal : ‖((y x).1 : ℂ)‖ ≤ B := by
      simpa only [Complex.norm_real] using hB _ (mem_image_of_mem _ (abs_le.mp hx))
    calc
      ‖f w‖ ≤ ‖((y x).1 : ℂ)‖ + ‖((y x).1 : ℂ) - f w‖ := norm_le_insert _ _
      _ ≤ B + 1 := add_le_add hreal (norm_sub_rev (f w) ((y x).1 : ℂ) ▸ hinc)
  have huniform := MittagLeffler.tendstoUniformlyOn_polynomial_of_disks hR
    (add_nonneg hB₀ zero_le_one)
    (fun x hx => ((hdiff x hx).mono closure_ball_subset_closedBall).diffContOnCl) hb
  exact huniform.congr_right (fun x _ => congrArg Prod.fst (hagree x))

/-- The ordinary-time recurrence and convergence of the Mittag-Leffler polynomials. -/
structure HasMittagLefflerSeries (p : Problem) (y : ℝ → ℝ × ℝ) (c : Coefficients) : Prop where
  recurrence : SatisfiesRecurrence p.normalized (fun n => if n = 0 then 1 else 0) c
  uniform (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n t => (MittagLeffler.polynomial c.angle n).eval (p.normalizedTime t : ℂ))
      (fun t => ((y t).1 : ℂ)) atTop K

/-- The ordinary-time Mittag-Leffler series converges on every compact physical-time set. -/
theorem mittagLefflerSeries (p : Problem) :
    ∃! y : ℝ → ℝ × ℝ, IsPhysicalTrajectory p y ∧
      ∃! c : Coefficients, HasMittagLefflerSeries p y c := by
  obtain ⟨v, hv, _⟩ := existsUnique_trajectory p.normalized
  obtain ⟨c, hc, huniform⟩ := normalizedMittagLeffler hv
  let y := p.physicalTrajectory v
  have hy := p.isPhysicalTrajectory hv
  have htime : Continuous p.normalizedTime :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hseries : HasMittagLefflerSeries p y c := by
    refine ⟨hc, fun K hK => ?_⟩
    obtain ⟨T, hT⟩ := (hK.image htime).isBounded.subset_closedBall (0 : ℝ)
    let T' := max 0 T
    have hsub : K ⊆ p.normalizedTime ⁻¹' Icc (-T') T' :=
      fun t ht => abs_le.mp ((show |p.normalizedTime t| ≤ T from
        by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using
          hT (mem_image_of_mem p.normalizedTime ht)).trans (le_max_right _ _))
    exact ((huniform T' (le_max_left _ _)).comp p.normalizedTime).mono hsub
  exact ⟨y, ⟨hy, ⟨c, hseries, fun _ hc' => hc'.recurrence.unique hc⟩⟩,
    fun _ hy' => hy'.1.unique hy⟩

theorem HasMittagLefflerSeries.uniform_sum {p : Problem} {y : ℝ → ℝ × ℝ}
    {c : Coefficients} (h : HasMittagLefflerSeries p y c) (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n t => (∑ j ∈ Finset.range (n + 1), MittagLeffler.term c.angle j).eval
        (p.normalizedTime t : ℂ))
      (fun t => ((y t).1 : ℂ)) atTop K :=
  by simpa only [MittagLeffler.sum_term] using h.uniform K hK

theorem HasMittagLefflerSeries.tendsto_sum {p : Problem} {y : ℝ → ℝ × ℝ}
    {c : Coefficients} (h : HasMittagLefflerSeries p y c) (t : ℝ) :
    Tendsto (fun n => (∑ j ∈ Finset.range (n + 1), MittagLeffler.term c.angle j).eval
      (p.normalizedTime t : ℂ)) atTop (𝓝 ((y t).1 : ℂ)) :=
  (h.uniform_sum {t} isCompact_singleton).tendsto_at (mem_singleton t)

end Mechanics.ExactSeries
