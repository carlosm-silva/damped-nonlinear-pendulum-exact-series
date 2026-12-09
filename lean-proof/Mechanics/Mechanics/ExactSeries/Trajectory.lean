module

public import Mechanics.ExactSeries.Model

/-!
# Real trajectories

Mathlib's real Picard–Lindelöf theorem gives solutions on finite intervals after clipping
the velocity. A Grönwall bound keeps the solutions inside the unclipped range.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped NNReal Topology

namespace Mechanics.ExactSeries

theorem hasDerivAt_fst {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → E × F} {f' : E × F} {x : 𝕜} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).1) f'.1 x :=
  (ContinuousLinearMap.fst 𝕜 E F).hasFDerivAt.comp_hasDerivAt x h

theorem hasDerivAt_snd {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → E × F} {f' : E × F} {x : 𝕜} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).2) f'.2 x :=
  (ContinuousLinearMap.snd 𝕜 E F).hasFDerivAt.comp_hasDerivAt x h

private theorem speed_growth_nonneg {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) {p p' : ℝ → ℝ}
    (hp : ∀ t ∈ Icc 0 x, HasDerivAt p (p' t) t)
    (hb : ∀ t ∈ Icc 0 x, |p' t| ≤ κ * (2 + |p t|)) :
    2 + |p x| ≤ (2 + |p 0|) * Real.exp (κ * x) :=
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn hp)
    (fun t ht => (hp t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖p 0‖ ≤ |p 0| by simp [Real.norm_eq_abs])
    (fun t ht => show ‖p' t‖ ≤ κ * ‖p t‖ + 2 * κ by
      simpa only [Real.norm_eq_abs, mul_add, mul_comm κ 2, add_comm] using
        hb t (Ico_subset_Icc_self ht))
    x ⟨hx, le_rfl⟩
  calc
    2 + |p x| ≤ 2 + gronwallBound |p 0| κ (2 * κ) x := by
      simpa only [Real.norm_eq_abs, sub_zero, add_le_add_iff_left] using hg
    _ = 2 + (|p 0| * Real.exp (κ * x) + 2 * (Real.exp (κ * x) - 1)) := by
      simp only [gronwallBound_of_K_ne_0 hκ.ne', mul_div_cancel_right₀ _ hκ.ne']
    _ = (2 + |p 0|) * Real.exp (κ * x) := by ring

/-- Bound a real speed over a segment in either direction from the origin. -/
private theorem speed_growth_on_segment {κ x : ℝ} (hκ : 0 < κ) {p p' : ℝ → ℝ}
    (hp : ∀ t ∈ uIcc 0 x, HasDerivAt p (p' t) t)
    (hb : ∀ t ∈ uIcc 0 x, |p' t| ≤ κ * (2 + |p t|)) :
    2 + |p x| ≤ (2 + |p 0|) * Real.exp (κ * |x|) :=
  if hx : 0 ≤ x then
    by simpa only [abs_of_nonneg hx] using
      speed_growth_nonneg hκ hx (uIcc_of_le hx ▸ hp) (uIcc_of_le hx ▸ hb)
  else
    have hneg := (le_of_not_ge hx)
    have hmem (t : ℝ) (ht : t ∈ Icc 0 (-x)) : -t ∈ uIcc 0 x :=
      mem_uIcc_of_ge (by linarith [ht.2]) (neg_nonpos.mpr ht.1)
    have h := speed_growth_nonneg hκ (neg_nonneg.mpr hneg)
      (p := fun t => p (-t)) (p' := fun t => -p' (-t))
      (fun t ht => by
        simpa only [smul_eq_mul, mul_neg, mul_one, Function.comp_def] using
          (hp (-t) (hmem t ht)).comp t (hasDerivAt_neg t))
      (fun t ht => by simpa only [abs_neg] using hb (-t) (hmem t ht))
    by simpa only [neg_neg, neg_zero, abs_of_nonpos hneg] using h

private theorem pendulumField_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    LipschitzWith (Real.toNNReal (max 1 (a + b)))
      (fun w : ℝ × ℝ => (w.2, -a * w.2 - b * Real.sin w.1)) :=
  lipschitzWith_iff_norm_sub_le.mpr fun w v =>
    have hw := norm_snd_le (w - v)
    have hsin : |Real.sin w.1 - Real.sin v.1| ≤ ‖w - v‖ :=
      (Real.abs_sin_sub_sin_le _ _).trans
        ((Real.norm_eq_abs _).symm ▸ norm_fst_le (w - v))
    have hmax : 1 ≤ max 1 (a + b) := le_max_left _ _
    have hcoeff : (Real.toNNReal (max 1 (a + b)) : ℝ) = max 1 (a + b) :=
      Real.coe_toNNReal _ (zero_le_one.trans hmax)
    hcoeff.symm ▸ norm_prod_le_iff.mpr
      ⟨hw.trans (le_mul_of_one_le_left (norm_nonneg _) hmax),
       calc
         ‖(-a * w.2 - b * Real.sin w.1) - (-a * v.2 - b * Real.sin v.1)‖ =
             |-a * (w.2 - v.2) - b * (Real.sin w.1 - Real.sin v.1)| :=
           (Real.norm_eq_abs _).trans (congrArg abs (by ring))
         _ ≤ a * ‖w - v‖ + b * ‖w - v‖ := (abs_sub _ _).trans (by
           simpa only [abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb, ← Real.norm_eq_abs,
             Prod.snd_sub]
             using add_le_add (mul_le_mul_of_nonneg_left hw ha)
               (mul_le_mul_of_nonneg_left hsin hb))
         _ ≤ max 1 (a + b) * ‖w - v‖ :=
           add_mul a b _ ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)⟩

theorem realField_lipschitz (d : InitialData) :
    LipschitzWith (Real.toNNReal d.growthRate) (realField d.damping) :=
  show LipschitzWith (Real.toNNReal (d.damping + 1))
    (fun w : ℝ × ℝ => (w.2, -d.damping * w.2 - Real.sin w.1)) by
      simpa only [one_mul, max_eq_right (show 1 ≤ d.damping + 1 by linarith [d.damping_nonneg])]
        using pendulumField_lipschitz (a := d.damping) (b := 1) d.damping_nonneg zero_le_one

theorem InitialData.growthRate_pos (d : InitialData) : 0 < d.growthRate :=
  show 0 < d.damping + 1 by linarith [d.damping_nonneg]

private def clip (B q : ℝ) : ℝ := max (-B) (min B q)

private theorem clip_eq {B q : ℝ} (h : |q| ≤ B) : clip B q = q :=
  show max (-B) (min B q) = q by simp [min_eq_right (abs_le.mp h).2,
    max_eq_right (abs_le.mp h).1]

private theorem abs_clip_le {B : ℝ} (hB : 0 ≤ B) (q : ℝ) :
    |clip B q| ≤ B ∧ |clip B q| ≤ |q| := by
  grind [clip, abs_le, neg_abs_le, le_abs_self]

private def clippedField (d : InitialData) (B : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  realField d.damping (w.1, clip B w.2)

private theorem clippedField_lipschitz (d : InitialData) (B : ℝ) :
    LipschitzWith (Real.toNNReal d.growthRate) (clippedField d B) :=
  have h : LipschitzWith 1 (fun q : ℝ => clip B q) :=
    (LipschitzWith.id.const_min B).const_max (-B)
  have hp : LipschitzWith 1 (fun w : ℝ × ℝ => (w.1, clip B w.2)) := by
    simpa only [max_self, Function.comp_def, one_mul] using
      LipschitzWith.prod_fst.prodMk (h.comp LipschitzWith.prod_snd)
  show LipschitzWith (Real.toNNReal d.growthRate)
      (fun w : ℝ × ℝ => realField d.damping (w.1, clip B w.2)) by
    simpa only [mul_one, Function.comp_def] using (realField_lipschitz d).comp hp

private theorem abs_acceleration_le {γ q θ Q : ℝ} (hγ : 0 ≤ γ) (hq : |q| ≤ Q) :
    |-γ * q - Real.sin θ| ≤ γ * Q + 1 :=
  (abs_sub _ _).trans (by
    simpa [abs_mul, abs_of_nonneg hγ] using
      add_le_add (mul_le_mul_of_nonneg_left hq hγ) (Real.abs_sin_le_one θ))

private theorem exists_trajectory_interval (d : InitialData) {T : ℝ} (hT : 0 < T) :
    ∃ y : ℝ → ℝ × ℝ, y 0 = (d.angle, d.speed) ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt y (realField d.damping (y t)) t := by
  refine
    have hκ := d.growthRate_pos
    let B := (2 + |d.speed|) * Real.exp (d.growthRate * T)
    have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.exp_pos _).le
    let L : ℝ≥0 := ⟨max B (d.damping * B + 1), hB.trans (le_max_left _ _)⟩
    let a : ℝ≥0 := ⟨(L : ℝ) * T, mul_nonneg L.property hT.le⟩
    let t₀ : Icc (-T) T := ⟨0, ⟨(neg_nonpos.mpr hT.le), hT.le⟩⟩
    have hf : IsPicardLindelof (fun _ => clippedField d B) t₀ (d.angle, d.speed) a 0 L
        (Real.toNNReal d.growthRate) :=
      IsPicardLindelof.of_time_independent
        (fun (w : ℝ × ℝ) _ => norm_prod_le_iff.mpr
          ⟨(show ‖clip B w.2‖ ≤ (L : ℝ) from
              (Real.norm_eq_abs _).symm ▸ (abs_clip_le hB _).1.trans (le_max_left _ _)),
            (show ‖-d.damping * clip B w.2 - Real.sin w.1‖ ≤ (L : ℝ) from
              (Real.norm_eq_abs _).symm ▸
                (abs_acceleration_le d.damping_nonneg (abs_clip_le hB w.2).1).trans
                  (le_max_right _ _))⟩)
        (clippedField_lipschitz d B).lipschitzOnWith
        (show (L : ℝ) * max (T - 0) (0 - -T) ≤ (L : ℝ) * T - 0 by simp)
    match hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ with
    | ⟨y, hy₀, hderiv⟩ =>
      have hd (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt y (clippedField d B (y t)) t :=
        (hderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      ⟨y, hy₀, fun t ht =>
        have hseg : uIcc 0 t ⊆ Ioo (-T) T :=
          (inferInstance : OrdConnected (Ioo (-T) T)).uIcc_subset
            ⟨neg_lt_zero.mpr hT, hT⟩ ht
        have hspeed := speed_growth_on_segment hκ (fun s hs => hasDerivAt_snd (hd s (hseg hs)))
          (fun s _ => calc
            |(clippedField d B (y s)).2| ≤ d.damping * |(y s).2| + 1 :=
              abs_acceleration_le d.damping_nonneg (abs_clip_le hB (y s).2).2
            _ ≤ d.growthRate * (2 + |(y s).2|) :=
              show d.damping * |(y s).2| + 1 ≤ (d.damping + 1) * (2 + |(y s).2|) by
                nlinarith [d.damping_nonneg, abs_nonneg (y s).2])
        have hB' : |(y t).2| ≤ B := calc
          |(y t).2| ≤ 2 + |(y t).2| := by linarith
          _ ≤ (2 + |d.speed|) * Real.exp (d.growthRate * |t|) := by
            simpa only [(show y 0 = (d.angle, d.speed) from hy₀), Prod.snd] using hspeed
          _ ≤ B := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) hκ.le)) (by positivity)
        have hclip : clippedField d B (y t) = realField d.damping (y t) :=
          congrArg (realField d.damping) (Prod.ext rfl (clip_eq hB'))
        hclip ▸ hd t ht⟩

/-- The real initial-value problem has exactly one global solution. -/
theorem existsUnique_trajectory (d : InitialData) :
    ∃! y : ℝ → ℝ × ℝ, IsTrajectory d y := by
  refine
    let intervalSolution (T : ℝ) (hT : 0 < T) := (exists_trajectory_interval d hT).choose
    have hlocal (T : ℝ) (hT : 0 < T) :=
      (exists_trajectory_interval d hT).choose_spec
    let radius (t : ℝ) := |t| + 1
    have hr (t : ℝ) : 0 < radius t := by positivity
    have htr (t : ℝ) : t ∈ Ioo (-radius t) (radius t) :=
      abs_lt.mp (lt_add_of_pos_right _ one_pos)
    let y (t : ℝ) := intervalSolution (radius t) (hr t) t
    have hlocalEq (T : ℝ) (hT : 0 < T) : EqOn y (intervalSolution T hT) (Ioo (-T) T) :=
      fun t ht =>
        let r := radius t
        have hA : Ioo (max (-r) (-T)) (min r T) ⊆ Ioo (-r) r := fun _ hs =>
          ⟨(lt_of_le_of_lt (le_max_left _ _) hs.1), lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        have hB : Ioo (max (-r) (-T)) (min r T) ⊆ Ioo (-T) T := fun _ hs =>
          ⟨(lt_of_le_of_lt (le_max_right _ _) hs.1), lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        ODE_solution_unique_of_mem_Ioo
          (s := fun _ => univ)
          (fun _ _ => (realField_lipschitz d).lipschitzOnWith)
          (show 0 ∈ Ioo (max (-r) (-T)) (min r T) from
            ⟨max_lt (neg_lt_zero.mpr (hr t)) (neg_lt_zero.mpr hT), lt_min (hr t) hT⟩)
          (fun s hs => ⟨(hlocal r (hr t)).2 s (hA hs), mem_univ _⟩)
          (fun s hs => ⟨(hlocal T hT).2 s (hB hs), mem_univ _⟩)
          ((hlocal r (hr t)).1.trans (hlocal T hT).1.symm)
          (show t ∈ Ioo (max (-r) (-T)) (min r T) from
            ⟨max_lt (htr t).1 ht.1, lt_min (htr t).2 ht.2⟩)
    have hy : IsTrajectory d y :=
      ⟨(hlocal (radius 0) (hr 0)).1,
        fun t =>
          have heq := hlocalEq (radius t) (hr t)
          (heq (htr t)).symm ▸
            ((hlocal (radius t) (hr t)).2 t (htr t)).congr_of_eventuallyEq
              (heq.eventuallyEq_of_mem (Ioo_mem_nhds (htr t).1 (htr t).2))⟩
    ⟨y, hy, fun v hv =>
      ODE_solution_unique_univ (s := fun _ => univ) (t₀ := 0)
        (fun _ => (realField_lipschitz d).lipschitzOnWith)
        (fun t => ⟨hv.hasDeriv t, mem_univ _⟩) (fun t => ⟨hy.hasDeriv t, mem_univ _⟩)
        (hv.initial.trans hy.initial.symm)⟩

theorem IsTrajectory.speed_growth {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) (x : ℝ) :
    2 + |(y x).2| ≤ (2 + |d.speed|) * Real.exp (d.growthRate * |x|) :=
  have h := speed_growth_on_segment d.growthRate_pos (fun t _ => hasDerivAt_snd (hy.hasDeriv t))
    (fun t _ => calc
      |(realField d.damping (y t)).2| ≤ d.damping * |(y t).2| + 1 :=
        abs_acceleration_le d.damping_nonneg le_rfl
      _ ≤ d.growthRate * (2 + |(y t).2|) :=
        show d.damping * |(y t).2| + 1 ≤ (d.damping + 1) * (2 + |(y t).2|) by
          nlinarith [d.damping_nonneg, abs_nonneg (y t).2])
  by simpa only [hy.initial, Prod.snd] using h

theorem IsTrajectory.forward_speed {d : InitialData} {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory d y) {x : ℝ} (hx : 0 ≤ x) : |(y x).2| ≤ d.forwardSpeed :=
  let E (t : ℝ) := (y t).2 ^ 2 / 2 + 1 - Real.cos (y t).1
  have hE (t : ℝ) : HasDerivAt E (-d.damping * (y t).2 ^ 2) t :=
    have h := (((hasDerivAt_snd (hy.hasDeriv t)).pow 2).div_const 2).add_const 1
      |>.sub ((hasDerivAt_fst (hy.hasDeriv t)).cos)
    have heq : (2 * (y t).2 ^ (2 - 1) * (-d.damping * (y t).2 - Real.sin (y t).1)) / 2
        + 0 - (-Real.sin (y t).1 * (y t).2) = -d.damping * (y t).2 ^ 2 := by ring
    heq ▸ (show HasDerivAt E
      ((2 * (y t).2 ^ (2 - 1) * (-d.damping * (y t).2 - Real.sin (y t).1)) / 2
        + 0 - (-Real.sin (y t).1 * (y t).2)) t by
          simpa only [E, realField, Nat.cast_ofNat, add_zero, Pi.pow_apply, Pi.sub_apply] using! h)
  have hanti : AntitoneOn E (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (hE t).continuousAt.continuousWithinAt)
      (fun t _ => (hE t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hE t).deriv.symm ▸
        (show -d.damping * (y t).2 ^ 2 ≤ 0 from
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.damping_nonneg) (sq_nonneg _)))
  have henergy : E x ≤ d.speed ^ 2 / 2 + 1 - Real.cos d.angle := by
    simpa only [E, hy.initial, Prod.fst, Prod.snd] using
      hanti (show 0 ∈ Ici (0 : ℝ) from le_rfl) hx hx
  have hsq : d.forwardSpeed ^ 2 = d.speed ^ 2 + 2 * (1 - Real.cos d.angle) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg d.speed, Real.cos_le_one d.angle])
  have henergy' : (y x).2 ^ 2 / 2 + 1 - Real.cos (y x).1 ≤
      d.speed ^ 2 / 2 + 1 - Real.cos d.angle := henergy
  (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ d.forwardSpeed from Real.sqrt_nonneg _)).mp
    (by nlinarith [henergy', Real.cos_le_one (y x).1, sq_abs (y x).2])

theorem IsTrajectory.forward_angle {d : InitialData} {y : ℝ → ℝ × ℝ} (hy : IsTrajectory d y)
    {x : ℝ} (hx : 0 ≤ x) : |(y x).1 - d.angle| ≤ d.forwardSpeed * x :=
  have h := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc 0 x)
    (fun t _ => (hasDerivAt_fst (hy.hasDeriv t)).hasDerivWithinAt)
    (fun t ht => show ‖(y t).2‖ ≤ d.forwardSpeed from
      (Real.norm_eq_abs _).symm ▸ hy.forward_speed ht.1)
    ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
  by simpa only [Real.norm_eq_abs, sub_zero, hy.initial, Prod.fst, abs_of_nonneg hx] using h

theorem IsTrajectory.angle_growth {d : InitialData} {y : ℝ → ℝ × ℝ} (hy : IsTrajectory d y)
    (x : ℝ) : |(y x).1 - d.angle| ≤
      (2 + |d.speed|) / d.growthRate * (Real.exp (d.growthRate * |x|) - 1) :=
  let σ : ℝ := if 0 ≤ x then 1 else -1
  have hσ : |σ| = 1 :=
    show |if 0 ≤ x then (1 : ℝ) else -1| = 1 by split <;> simp
  have hσx : σ * |x| = x :=
    if hx : 0 ≤ x then by simp [σ, hx, abs_of_nonneg hx]
    else by simp [σ, hx, abs_of_nonpos (le_of_not_ge hx)]
  let q (s : ℝ) := (y (σ * s)).1 - d.angle
  have hq (s : ℝ) : HasDerivAt q ((y (σ * s)).2 * σ) s :=
    (((hasDerivAt_fst (hy.hasDeriv (σ * s))).comp s
      ((hasDerivAt_id s).const_mul σ)).sub_const d.angle) |>.congr_deriv
        (by simp [realField])
  let B (s : ℝ) := (2 + |d.speed|) / d.growthRate * (Real.exp (d.growthRate * s) - 1)
  have hB (s : ℝ) : HasDerivAt B ((2 + |d.speed|) * Real.exp (d.growthRate * s)) s :=
    (((((hasDerivAt_id s).const_mul d.growthRate).exp).sub_const 1).const_mul
      ((2 + |d.speed|) / d.growthRate)).congr_deriv
        (show (2 + |d.speed|) / d.growthRate * (Real.exp (d.growthRate * s) *
          (d.growthRate * 1)) = (2 + |d.speed|) * Real.exp (d.growthRate * s) by
          field [d.growthRate_pos.ne'])
  have hz : ‖q 0‖ ≤ B 0 := by simp [q, B, hy.initial]
  have hg := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (HasDerivAt.continuousOn fun s _ => hq s) (fun s _ => (hq s).hasDerivWithinAt)
    hz hB (fun s hs =>
      calc
        ‖(y (σ * s)).2 * σ‖ = |(y (σ * s)).2| := by simp [Real.norm_eq_abs, hσ]
        _ ≤ 2 + |(y (σ * s)).2| := by linarith
        _ ≤ (2 + |d.speed|) * Real.exp (d.growthRate * s) := by
          simpa only [abs_mul, hσ, one_mul, abs_of_nonneg hs.1] using hy.speed_growth (σ * s))
    (show |x| ∈ Icc (0 : ℝ) |x| from ⟨abs_nonneg _, le_rfl⟩)
  by simpa only [q, B, hσx, Real.norm_eq_abs] using hg

/-- Undo the time and velocity scaling in the normalized initial-value problem. -/
def Problem.physicalTrajectory (p : Problem) (y : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((y (p.normalizedTime t)).1, Real.sqrt p.gravity * (y (p.normalizedTime t)).2)

theorem Problem.isPhysicalTrajectory (p : Problem) {y : ℝ → ℝ × ℝ}
    (hy : IsTrajectory p.normalized y) : IsPhysicalTrajectory p (p.physicalTrajectory y) :=
  ⟨by simp [Problem.physicalTrajectory, Problem.normalizedTime, hy.initial, Problem.normalized,
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr p.gravity_pos).ne'],
    fun t =>
      let α := Real.sqrt p.gravity
      let x := p.normalizedTime t
      have hα : α ≠ 0 := (Real.sqrt_pos.mpr p.gravity_pos).ne'
      have htime : HasDerivAt p.normalizedTime α t :=
        by simpa only [Problem.normalizedTime, id, mul_one] using!
          ((hasDerivAt_id t).sub_const p.initialTime).const_mul α
      have hangle := (hasDerivAt_fst (hy.hasDeriv x)).comp t htime
      have hspeed := ((hasDerivAt_snd (hy.hasDeriv x)).comp t htime).const_mul α
      have heq : α * ((-(p.damping / α) * (y x).2 - Real.sin (y x).1) * α) =
          -p.damping * (α * (y x).2) - p.gravity * Real.sin (y x).1 :=
        calc
          _ = -p.damping * (α * (y x).2) - α ^ 2 * Real.sin (y x).1 := by field [hα]
          _ = _ := (Real.sq_sqrt p.gravity_pos.le) ▸ rfl
      have hangle' : HasDerivAt (fun s => (y (p.normalizedTime s)).1) ((y x).2 * α) t :=
        hangle
      have hspeed' : HasDerivAt (fun s => α * (y (p.normalizedTime s)).2)
          (α * ((-(p.damping / α) * (y x).2 - Real.sin (y x).1) * α)) t := hspeed
      (hangle'.congr_deriv (mul_comm _ _)).prodMk (heq ▸ hspeed')⟩

theorem IsPhysicalTrajectory.angle_deriv {p : Problem} {y : ℝ → ℝ × ℝ}
    (hy : IsPhysicalTrajectory p y) (t : ℝ) : deriv (fun s => (y s).1) t = (y t).2 :=
  (hasDerivAt_fst (hy.hasDeriv t)).deriv

/-- The lifted angle satisfies the physical second-order initial-value problem. -/
theorem IsPhysicalTrajectory.scalar_ivp {p : Problem} {y : ℝ → ℝ × ℝ}
    (hy : IsPhysicalTrajectory p y) :
    let θ := fun t => (y t).1
    θ p.initialTime = p.initialAngle ∧ deriv θ p.initialTime = p.initialVelocity ∧
      ∀ t, deriv (deriv θ) t + p.damping * deriv θ t + p.gravity * Real.sin (θ t) = 0 :=
  ⟨congrArg Prod.fst hy.initial,
    (hy.angle_deriv p.initialTime).trans (congrArg Prod.snd hy.initial),
    fun t => by
      rw [funext hy.angle_deriv, (hasDerivAt_snd (hy.hasDeriv t)).deriv]
      ring⟩

/-- A twice-differentiable scalar solution gives a trajectory of the first-order system. -/
theorem IsPhysicalTrajectory.of_scalar_ivp {p : Problem} {θ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) (hθ' : Differentiable ℝ (deriv θ))
    (hinit : θ p.initialTime = p.initialAngle)
    (hvelocity : deriv θ p.initialTime = p.initialVelocity)
    (hode : ∀ t, deriv (deriv θ) t + p.damping * deriv θ t + p.gravity * Real.sin (θ t) = 0) :
    IsPhysicalTrajectory p (fun t => (θ t, deriv θ t)) :=
  ⟨Prod.ext hinit hvelocity, fun t =>
    have hacc : deriv (deriv θ) t = -p.damping * deriv θ t - p.gravity * Real.sin (θ t) := by
      linear_combination hode t
    (hθ t).hasDerivAt.prodMk ((hθ' t).hasDerivAt.congr_deriv hacc)⟩

theorem IsPhysicalTrajectory.unique {p : Problem} {y v : ℝ → ℝ × ℝ}
    (hy : IsPhysicalTrajectory p y) (hv : IsPhysicalTrajectory p v) : y = v :=
  ODE_solution_unique_univ (s := fun _ => univ)
    (fun _ => (pendulumField_lipschitz p.damping_nonneg p.gravity_pos.le).lipschitzOnWith)
    (fun t => ⟨hy.hasDeriv t, mem_univ _⟩) (fun t => ⟨hv.hasDeriv t, mem_univ _⟩)
    (hy.initial.trans hv.initial.symm)

end Mechanics.ExactSeries
