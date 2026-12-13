import Model

noncomputable section
open Set MeasureTheory Adiabatic

set_option linter.unusedVariables false

private theorem adjSub {n : ℕ} (a b : Op n) : star (a - b) = star a - star b := star_sub a b
private theorem adjMul {n : ℕ} (a b : Op n) : star (a * b) = star b * star a := star_mul a b

private theorem tangent {n : ℕ} {p d : Op n} (hp : p * p = p)
    (hd : d * p + p * d = d) : p * d * p = 0 ∧ comm (comm d p) p = d := by
  have h := congrArg (p * ·) hd
  simp only [mul_add, ← mul_assoc, hp, add_eq_right] at h
  refine ⟨h, ?_⟩
  unfold Adiabatic.comm
  rw [sub_mul, mul_sub, ← mul_assoc p d, h, mul_assoc d, hp, ← mul_assoc p p, hp]
  simpa using hd

/-- R1: tangent geometry of a moving orthogonal projection, including the Kato lift. -/
theorem projection_geometry {n : ℕ} (hn : 0 < n) (P : Path n)
    (hP : ContDiff ℝ 1 P) (hp : ∀ s, IsProjection (P s)) (s : ℝ) :
    P s * deriv P s * P s = 0 ∧
    deriv P s = (1 - P s) * deriv P s * P s + P s * deriv P s * (1 - P s) ∧
    star (deriv P s) = deriv P s ∧
    star (kato P s) = -kato P s ∧ comm (kato P s) (P s) = deriv P s ∧
    ∀ X : Op n, P s * X * P s = 0 → (1 - P s) * X * (1 - P s) = 0 →
      Adiabatic.comm X (P s) = deriv P s → X = kato P s := by
  have hd := (hP.differentiable one_ne_zero s).hasDerivAt
  have hh := (product_derivative hd hd).unique
    (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hp t).1))
  have hs := hd.star.unique
    (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hp t).2))
  obtain ⟨hz, hc⟩ := tangent (hp s).1 hh
  refine ⟨hz, ?_, hs, ?_, hc, ?_⟩
  · rw [sub_mul, one_mul, sub_mul, hz, mul_sub, mul_one, hz, sub_zero, sub_zero, hh]
  · unfold kato Adiabatic.comm
    rw [adjSub, adjMul, adjMul, hs, (hp s).2, neg_sub]
  · intro X h₁ h₂ hx
    unfold kato
    rw [← hx]
    unfold Adiabatic.comm
    rw [sub_mul, mul_sub, ← mul_assoc (P s) X, h₁, mul_assoc X, (hp s).1,
      ← mul_assoc (P s) (P s), (hp s).1]
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, h₁] at h₂
    rw [sub_zero, sub_eq_zero] at h₂
    rw [sub_zero, zero_sub, sub_neg_eq_add, ← h₂, sub_add_cancel]

open scoped NNReal
open Filter Topology

private theorem inside {s : ℝ} (hs : s ∈ runInterval) : s ∈ window :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem win0 : (0 : ℝ) ∈ window := by norm_num [window]

private theorem constWin {n : ℕ} {F : Adiabatic.Path n}
    (hd : ∀ t ∈ window, HasDerivAt F 0 t) {s : ℝ} (hs : s ∈ window) : F s = F 0 := by
  apply (convex_Ioo (-1 : ℝ) 2).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) _ hs win0
  intro t ht
  rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hd t ht).hasFDerivAt.fderiv]
  ext; simp

private theorem reverseInv {n : ℕ} {a b : Op n} (h : a * b = 1) : b * a = 1 := by
  have he : (a.toLinearMap : Module.End ℂ (State n)) * b.toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap h
  exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.mp he)

private theorem adjNorm {n : ℕ} (a : Op n) : ‖star a * a‖ = ‖a‖ * ‖a‖ :=
  CStarRing.norm_star_mul_self (x := a)

private theorem adjSmul {n : ℕ} (c : ℂ) (a : Op n) : star (c • a) = star c • star a := star_smul c a

private theorem mneg {n : ℕ} (a b : Op n) : a * -b = -(a * b) := mul_neg a b
private theorem negm {n : ℕ} (a b : Op n) : -a * b = -(a * b) := neg_mul a b
private theorem cms {n : ℕ} (c : ℂ) (a b : Op n) : a * (c • b) = c • (a * b) := mul_smul_comm c a b
private theorem csm {n : ℕ} (c : ℂ) (a b : Op n) : (c • a) * b = c • (a * b) := smul_mul_assoc c a b
private theorem realCastOp {n : ℕ} (r : ℝ) (a : Op n) : (r : ℂ) • a = r • a := by
  ext x; simp [Complex.coe_smul]

private theorem unitBound {n : ℕ} {a : Op n} (h : star a * a = 1) : ‖a‖ ≤ 1 := by
  have hh := adjNorm a
  rw [h] at hh
  nlinarith [show ‖(1 : Op n)‖ ≤ 1 from ContinuousLinearMap.norm_id_le]

private theorem unitFlow {n : ℕ} {A W : Adiabatic.Path n} (hw : Evolves A W)
    (ha : ∀ t ∈ window, star (A t) = -A t) {s : ℝ} (hs : s ∈ window) : IsUnitary (W s) := by
  have hh : star (W s) * W s = 1 := by
    have he := constWin (F := fun t => star (W t) * W t) (by
      intro t ht
      convert (product_derivative (hw.2 t ht).star (hw.2 t ht)) using 1
      rw [adjMul, ha t ht, mneg, negm, mul_assoc, neg_add_cancel]) hs
    rw [he, hw.1, show star (1 : Op n) = 1 from star_one _, one_mul]
  exact ⟨hh, reverseInv hh⟩

private def clip {n : ℕ} (x : Op n) := (max 1 ‖x‖)⁻¹ • x

private theorem clipCancel {n : ℕ} (x : Op n) : max 1 ‖x‖ • clip x = x :=
  smul_inv_smul₀ (by positivity) _

private theorem clipBound {n : ℕ} (x : Op n) : ‖clip x‖ ≤ 1 := by
  rw [clip, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (max 1 ‖x‖)⁻¹),
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact le_max_right _ _

private theorem clipLip {n : ℕ} (x y : Op n) : ‖clip x - clip y‖ ≤ 2 * ‖x - y‖ := by
  have hm : |max 1 ‖y‖ - max 1 ‖x‖| ≤ ‖x - y‖ := by
    have h := abs_le.mp (abs_norm_sub_norm_le x y)
    rw [abs_le]; constructor <;> simp only [max_def] <;> split_ifs <;> linarith [norm_nonneg (x-y)]
  calc
    _ ≤ max 1 ‖x‖ * ‖clip x - clip y‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    _ = ‖x - y + (max 1 ‖y‖ - max 1 ‖x‖) • clip y‖ := by
      rw [← Real.norm_of_nonneg (by positivity : 0 ≤ max 1 ‖x‖), ← norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max 1 ‖x‖), smul_sub,
        clipCancel, show ∀ a b : ℝ, (a-b) • clip y = a • clip y - b • clip y from
          fun a b => sub_smul a b (clip y), clipCancel, sub_add_sub_cancel]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, two_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (clipBound y) |>.trans hm)

private theorem skewFlow {n : ℕ} {A : Adiabatic.Path n} (hc : Continuous A)
    (ha : ∀ t, star (A t) = -A t) : ∃ W, Evolves A W := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (-1) 2))
  have hm := (norm_nonneg _).trans (hM 0 (by norm_num))
  have pl : IsPicardLindelof (fun t x => A t * clip x)
      (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 2) 1 ⟨2*M, by positivity⟩ 0 ⟨M, hm⟩ ⟨M*2, by positivity⟩ := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro x y
      change _ ≤ M * 2 * _
      rw [← mul_sub, mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul (hM t ht) (clipLip x y) (norm_nonneg _) hm)
    · exact fun x _ => (hc.mul continuous_const).continuousOn
    · exact fun t ht x _ => (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (clipBound x)).trans (hM t ht))
    · change M * max (2-0) (0 - -1) ≤ 2*M - 0
      norm_num; linarith
  obtain ⟨W, hw, hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hh (t : ℝ) (ht : t ∈ window) : HasDerivAt W (A t * clip (W t)) t :=
    (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  let B := fun t => (max 1 ‖W t‖)⁻¹ • A t
  have hb : Evolves B W := by
    refine ⟨hw, fun t ht => ?_⟩
    unfold B
    convert hh t ht using 1
    unfold clip
    rw [← realCastOp, ← realCastOp, csm, cms]
  have hs (t : ℝ) (_ : t ∈ window) : star (B t) = -B t := by
    unfold B
    rw [← realCastOp, adjSmul, Complex.star_def, Complex.conj_ofReal, ha]
    exact smul_neg _ _
  refine ⟨W, hw, fun t ht => ?_⟩
  simpa only [clip, max_eq_left (unitBound (unitFlow hb hs ht).1), inv_one, one_smul] using hh t ht

/-- R2: existence of the unitary Kato transport, with exact intertwining. -/
theorem kato_transport {n : ℕ} (hn : 0 < n) (P : Path n)
    (hP : ContDiff ℝ 2 P) (hp : ∀ s, IsProjection (P s)) :
    ∃ W : Path n, Evolves (kato P) W ∧
      ∀ s ∈ runInterval, IsUnitary (W s) ∧ W s * P 0 = P s * W s := by
  have geo := projection_geometry hn P (hP.of_le (by norm_num)) hp
  have hc : Continuous (kato P) := by
    have hd := hP.continuous_deriv (by norm_num)
    exact (hd.mul hP.continuous).sub (hP.continuous.mul hd)
  have ha := fun t => (geo t).2.2.2.1
  obtain ⟨W, hw⟩ := skewFlow hc ha
  refine ⟨W, hw, fun s hs => ?_⟩
  have hu := unitFlow hw (fun t _ => ha t) (inside hs)
  refine ⟨hu, ?_⟩
  have he := constWin (F := fun t => star (W t) * P t * W t) (by
    intro t ht
    have hd := hw.2 t ht
    have dp := (hP.differentiable (by norm_num) t).hasDerivAt
    convert product_derivative (product_derivative hd.star dp) hd using 1
    rw [adjMul, ha, ← (geo t).2.2.2.2.1]
    unfold Adiabatic.comm
    rw [mneg, negm, mul_sub, mul_assoc, ← add_sub_assoc, neg_add_cancel,
      zero_sub, negm, mul_assoc, mul_assoc, mul_assoc, neg_add_cancel]) (inside hs)
  rw [hw.1, show star (1 : Op n) = 1 from star_one _, one_mul, mul_one] at he
  rw [← he, ← mul_assoc, ← mul_assoc, hu.2, one_mul]

section Spectral
variable {n k : ℕ} {g : ℝ}

private theorem projBound {p : Op n} (hp : IsProjection p) : ‖p‖ ≤ 1 := by
  have hh := adjNorm p
  rw [hp.2, hp.1] at hh
  nlinarith

private theorem complement {p : Op n} (hp : IsProjection p) : IsProjection (1-p) := by
  constructor
  · rw [sub_mul, one_mul, mul_sub, mul_one, hp.1, sub_self, sub_zero]
  · rw [adjSub, hp.2, show star (1 : Op n) = 1 from star_one _]

private def shift (D : SpectralPath n k g) (s : ℝ) := D.H s - (D.E s : ℂ) • (1 : Op n)
private def res (D : SpectralPath n k g) (s : ℝ) := Ring.inverse (shift D s + D.P s) - D.P s

private structure Resolves (a p r : Op n) : Prop where
  proj : IsProjection p
  herm : star a = a
  ap : a * p = 0
  pa : p * a = 0
  unit : IsUnit (a+p)
  ar : a * r = 1-p
  ra : r * a = 1-p
  rp : r * p = 0
  pr : p * r = 0
  self : star r = r

private theorem resolveAux {a p : Op n} (hp : IsProjection p) (ha : star a = a)
    (hz : a*p = 0) (hker : ∀ v : State n, p v = 0 → a v = 0 → v = 0) :
    Resolves a p (Ring.inverse (a+p) - p) := by
  have hpa := congrArg star hz
  rw [adjMul, hp.2, ha, show star (0 : Op n) = 0 from star_zero (Op n)] at hpa
  have hleft : p * (a+p) = p := by rw [mul_add, hpa, hp.1, zero_add]
  have hright : (a+p) * p = p := by rw [add_mul, hz, hp.1, zero_add]
  have hi : Function.Injective (a+p).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change (a+p) v = 0 at hv
    have hvp : p v = 0 := by
      calc
        _ = (p * (a+p)) v := by rw [hleft]
        _ = 0 := by change p ((a+p) v) = 0; rw [hv, map_zero]
    apply hker v hvp
    change a v + p v = 0 at hv
    rwa [hvp, add_zero] at hv
  let equiv := (LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv
  have hu : IsUnit (a+p) := by
    refine ⟨⟨a+p, equiv.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
    · exact ContinuousLinearMap.ext fun x => equiv.apply_symm_apply x
    · exact ContinuousLinearMap.ext fun x => equiv.symm_apply_apply x
  let b := Ring.inverse (a+p)
  have hb : b * (a+p) = 1 := Ring.inverse_mul_cancel _ hu
  have hc : (a+p) * b = 1 := Ring.mul_inverse_cancel _ hu
  have bp : b*p = p := by simpa only [← mul_assoc, hb, one_mul] using
    (congrArg (b * ·) hright).symm
  have pb : p*b = p := by simpa only [mul_assoc, hc, mul_one] using
    (congrArg (· * b) hleft).symm
  have bs : star b = b := by
    have h := congrArg star hb
    rw [adjMul, show star (a+p) = star a + star p from star_add a p, ha, hp.2,
      show star (1 : Op n) = 1 from star_one _] at h
    calc
      _ = b * ((a+p) * star b) := by rw [← mul_assoc, hb, one_mul]
      _ = b := by rw [h, mul_one]
  change Resolves a p (b-p)
  refine ⟨hp, ha, hz, hpa, hu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_sub, hz, sub_zero, eq_sub_iff_add_eq, ← pb, ← add_mul, hc]
  · rw [sub_mul, hpa, sub_zero, eq_sub_iff_add_eq, ← bp, ← mul_add, hb]
  · rw [sub_mul, bp, hp.1, sub_self]
  · rw [mul_sub, pb, hp.1, sub_self]
  · rw [adjSub, bs, hp.2]

private theorem resolve (D : SpectralPath n k g) {s : ℝ} (hs : s ∈ window) :
    Resolves (shift D s) (D.P s) (res D s) := by
  obtain ⟨γ, hγ, hh, hp, _, he, hv⟩ := D.spectral s hs
  apply resolveAux hp
  · unfold shift
    rw [adjSub, hh, adjSmul, Complex.star_def, Complex.conj_ofReal,
      show star (1 : Op n) = 1 from star_one _]
  · unfold shift
    rw [sub_mul, he, csm, one_mul, sub_self]
  · intro v hpv hav
    have hb : γ * ‖v‖ ≤ ‖shift D s v‖ := hv v hpv
    rw [hav, norm_zero] at hb
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hb hγ)

private theorem resBound (D : SpectralPath n k g) {s : ℝ} (hs : s ∈ runInterval) :
    ‖res D s‖ ≤ g⁻¹ := by
  have hr := resolve D (inside hs)
  have hg := D.gap_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [inv_mul_eq_div, le_div_iff₀ hg, mul_comm]
  have hp : D.P s (res D s v) = 0 := by change (D.P s * res D s) v = 0; rw [hr.pr]; rfl
  refine (D.uniformGap s hs _ hp).trans ?_
  change ‖(shift D s * res D s) v‖ ≤ _
  rw [hr.ar]
  exact ((1-D.P s).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _)
    (projBound (complement hr.proj)))

private theorem invNear {F : Adiabatic.Path n} {s : ℝ} (hc : ContinuousAt F s) (he : F s = 1) :
    ContinuousAt (fun t => Ring.inverse (F t)) s ∧ ∀ᶠ t in 𝓝 s, IsUnit (F t) := by
  constructor
  · have h : ContinuousAt Ring.inverse (F s) := by
      rw [he]; exact NormedRing.inverse_continuousAt (1 : (Op n)ˣ)
    exact h.comp hc
  · exact hc.eventually (Units.isOpen.mem_nhds (show IsUnit (F s) by rw [he]; exact isUnit_one))

private theorem sandZero {F A B : Adiabatic.Path n} {s : ℝ} {d : Op n}
    (hd : HasDerivAt F d s) (hz : F s = 0) (ha : ContinuousAt A s) (hb : ContinuousAt B s) :
    HasDerivAt (fun t => A t * F t * B t) (A s * d * B s) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  refine ((ha.continuousWithinAt.tendsto.mul hd).mul hb.continuousWithinAt.tendsto).congr' ?_
  filter_upwards with t
  rw [slope_def_module, slope_def_module, hz, mul_zero, zero_mul, sub_zero, sub_zero,
    ← realCastOp, ← realCastOp, cms, csm]

private theorem specDeriv (D : SpectralPath n k g) (hk : 1 ≤ k) {s : ℝ} (hs : s ∈ window) :
    HasDerivAt D.P (-(res D s * deriv D.H s * D.P s + D.P s * deriv D.H s * res D s)) s := by
  have hr := resolve D hs
  have hw : window ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have cp := D.continuousP.continuousAt hw
  have ce := D.continuousE.continuousAt hw
  have dh := ((D.smooth.differentiableOn (by exact_mod_cast (show k ≠ 0 by omega))) s hs).differentiableAt hw |>.hasDerivAt
  let A := fun t => 1 - ((D.E t : ℂ) - D.E s) • res D s
  let B := fun t => 1 + (D.P t - D.P s)
  have ea : A s = 1 := by unfold A; rw [sub_self, show (0 : ℂ) • res D s = 0 from zero_smul ℂ (res D s), sub_zero]
  have eb : B s = 1 := by simp [B]
  obtain ⟨ca, ua⟩ := invNear (F := A) (continuousAt_const.sub
    (((Complex.continuous_ofReal.continuousAt.comp ce).sub continuousAt_const).smul continuousAt_const)) ea
  obtain ⟨cb, ub⟩ := invNear (F := B) (continuousAt_const.add (cp.sub continuousAt_const)) eb
  have hq : HasDerivAt (fun t => (1-D.P s)*D.P t) (-(res D s * deriv D.H s * D.P s)) s := by
    have h := sandZero (dh.sub_const (D.H s)) (sub_self _)
      (ca.mul (continuousAt_const (y := res D s))) cp
    simp only [Pi.mul_apply, ea, Ring.inverse_one, one_mul] at h
    apply h.neg.congr_of_eventuallyEq
    filter_upwards [hw, ua] with t ht hu
    have ht' := (resolve D ht).ap
    have he : A t * ((1-D.P s)*D.P t) = -(res D s * (D.H t - D.H s) * D.P t) := by
      have ht'' : D.H t * D.P t = (D.E t : ℂ) • D.P t := by
        unfold shift at ht'; rwa [sub_mul, csm, one_mul, sub_eq_zero] at ht'
      have hx : res D s * (1-D.P s) = res D s := by rw [mul_sub, mul_one, hr.rp, sub_zero]
      unfold A
      rw [sub_mul, one_mul, csm, ← mul_assoc (res D s) (1-D.P s), hx,
        ← hr.ra, mul_assoc (res D s) (shift D s)]
      unfold shift
      rw [sub_mul, csm, one_mul, mul_sub, cms, mul_assoc (res D s) (_-_), sub_mul,
        ht'', mul_sub, cms, show ∀ a b : ℂ, (a-b) • (res D s * D.P t) =
          a • (res D s * D.P t) - b • (res D s * D.P t) from fun a b => sub_smul a b (res D s * D.P t)]
      abel
    change _ = -(Ring.inverse (A t) * res D s * (D.H t - D.H s) * D.P t)
    rw [mul_assoc, mul_assoc, ← mul_assoc (res D s), ← mneg, ← he, ← mul_assoc,
      Ring.inverse_mul_cancel _ hu, one_mul]
  have hstar : star (deriv D.H s) = deriv D.H s := by
    apply dh.star.unique
    apply dh.congr_of_eventuallyEq
    filter_upwards [hw] with t ht
    exact (D.spectral t ht).choose_spec.2.1
  have hsum := hq.add hq.star
  have hz : (1-D.P s)*D.P s = 0 := by rw [sub_mul, one_mul, hr.proj.1, sub_self]
  have h := sandZero hsum (by rw [Pi.add_apply, hz, show star (0 : Op n) = 0 from star_zero (Op n), add_zero]) (continuousAt_const (y := (1 : Op n))) cb
  rw [eb, Ring.inverse_one, one_mul, mul_one, show ∀ a : Op n, star (-a) = -star a from
    fun a => star_neg a, adjMul, adjMul, hstar, hr.self, hr.proj.2, ← mul_assoc, ← neg_add] at h
  have he := h.add_const (D.P s)
  apply he.congr_of_eventuallyEq
  filter_upwards [hw, ub] with t ht hu
  have ht' := (resolve D ht).proj
  change D.P t = 1 * ((1-D.P s)*D.P t + star ((1-D.P s)*D.P t)) * Ring.inverse (B t) + D.P s
  rw [one_mul, adjMul, ht'.2, (complement hr.proj).2, ← sub_eq_iff_eq_add]
  have hid : (1-D.P s)*D.P t + D.P t*(1-D.P s) = (D.P t-D.P s)*B t := by
    unfold B
    rw [mul_add, mul_one, sub_mul, one_mul, mul_sub, mul_one, sub_mul, mul_sub, mul_sub,
      ht'.1, hr.proj.1]
    abel
  rw [hid, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end Spectral

/-- R3: reduced resolvent, its inverse-gap bound and spectral differentiation. -/
theorem reduced_resolvent {n : ℕ} (hn : 0 < n) (g : ℝ)
    (D : SpectralPath n 1 g) (s : ℝ) (hs : s ∈ runInterval) :
    ∃ R : Op n,
      (D.H s - (D.E s : ℂ) • (1 : Op n)) * R = 1 - D.P s ∧
      R * (D.H s - (D.E s : ℂ) • (1 : Op n)) = 1 - D.P s ∧
      R * D.P s = 0 ∧ D.P s * R = 0 ∧ ‖R‖ ≤ g⁻¹ ∧
      HasDerivAt D.P (-(R * deriv D.H s * D.P s + D.P s * deriv D.H s * R)) s := by
  have hr := resolve D (inside hs)
  exact ⟨res D s, hr.ar, hr.ra, hr.rp, hr.pr, resBound D hs, specDeriv D le_rfl (inside hs)⟩

private theorem runSeg {s t : ℝ} (hs : s ∈ runInterval) (ht : t ∈ uIcc 0 s) : t ∈ runInterval := by
  rw [uIcc_of_le hs.1] at ht
  exact ⟨ht.1, ht.2.trans hs.2⟩

private theorem flowCont {n : ℕ} {A U : Adiabatic.Path n} (hu : Evolves A U) : ContinuousOn U window :=
  fun t ht => (hu.2 t ht).continuousAt.continuousWithinAt

private theorem starPhys {n : ℕ} {H : Adiabatic.Path n} {s : ℝ} (hh : star (H s) = H s) (T : ℝ) :
    star (physicalGenerator H T s) = (Complex.I * (T : ℂ)) • H s := by
  unfold physicalGenerator
  rw [adjSmul, hh, Complex.star_def, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]

private theorem timesNeg {n : ℕ} (c : ℂ) (a : Op n) : (-c) • a = -(c • a) := neg_smul c a
private theorem timesSub {n : ℕ} (c : ℂ) (a b : Op n) : c • (a-b) = c • a - c • b := smul_sub c a b
private theorem timesTimes {n : ℕ} (c d : ℂ) (a : Op n) : c • d • a = (c*d) • a := smul_smul c d a
private theorem timesOne {n : ℕ} (a : Op n) : (1 : ℂ) • a = a := one_smul ℂ a
private theorem timesZero {n : ℕ} (c : ℂ) : c • (0 : Op n) = 0 := by
  simpa only [sub_self] using timesSub c (0 : Op n) 0

private theorem derivativeBox {n : ℕ} {V X U : Adiabatic.Path n} {a b d : Op n} {t : ℝ}
    (hv : HasDerivAt V (a * V t) t) (hx : HasDerivAt X d t) (hu : HasDerivAt U (b * U t) t) :
    HasDerivAt (fun y => star (V y) * X y * U y)
      (star (V t) * (star a * X t + d + X t * b) * U t) t := by
  convert product_derivative (product_derivative hv.star hx) hu using 1
  rw [adjMul, mul_add, mul_add, add_mul, ← mul_assoc, ← mul_assoc, mul_assoc (star (V t) * X t)]

/-- R4: full noncommuting integration-by-parts identity, not a scalar analogue. -/
theorem comparison_identity {n : ℕ} (hn : 0 < n) (H P X U V : Path n)
    (hH : ContDiff ℝ 1 H) (hHerm : ∀ s, star (H s) = H s)
    (hP : ContDiff ℝ 2 P) (hp : ∀ s, IsProjection (P s))
    (hX : ContDiff ℝ 1 X) (T : ℝ) (hT : 0 < T)
    (hU : Evolves (physicalGenerator H T) U)
    (hV : Evolves (adiabaticGenerator H P T) V)
    (hcomm : ∀ s ∈ window, comm (H s) (X s) = kato P s)
    (s : ℝ) (hs : s ∈ runInterval) :
    star (V s) * U s - 1 = (Complex.I / (T : ℂ)) •
      (star (V s) * X s * U s - X 0 -
        ∫ t in (0 : ℝ)..s, star (V t) * (deriv X t - kato P t * X t) * U t) := by
  let c := Complex.I * (T : ℂ)
  let F := fun t => star (V t) * X t * U t + c • (star (V t) * U t)
  let G := fun t => star (V t) * (deriv X t - kato P t * X t) * U t
  have hd (t : ℝ) (ht : t ∈ window) : HasDerivAt F (G t) t := by
    have hk := (projection_geometry hn P (hP.of_le (by norm_num)) hp t).2.2.2.1
    have hv := hV.2 t ht
    have hu := hU.2 t ht
    have he : star (adiabaticGenerator H P T t) = c • H t - kato P t := by
      unfold adiabaticGenerator
      rw [show ∀ a b : Op n, star (a+b) = star a + star b from fun a b => star_add a b,
        starPhys (hHerm t), hk, ← sub_eq_add_neg]
    have hb : physicalGenerator H T t = -(c • H t) := by
      unfold physicalGenerator c
      rw [neg_mul, timesNeg]
    have hw := product_derivative hv.star hu
    rw [adjMul, he, hb, mul_sub, sub_mul, negm, mneg, ← mul_assoc, ← sub_eq_add_neg,
      sub_right_comm, sub_self, zero_sub] at hw
    have hx := derivativeBox hv ((hX.differentiable one_ne_zero t).hasDerivAt) hu
    rw [he, hb, sub_mul, csm, mneg, cms] at hx
    have heq : c • (H t * X t) - kato P t * X t + deriv X t + -(c • (X t * H t)) =
        deriv X t - kato P t * X t + c • kato P t := by
      have hm := congrArg (c • ·) (hcomm t ht)
      unfold Adiabatic.comm at hm
      rw [timesSub] at hm
      rw [← hm]; abel
    rw [heq, mul_add, cms, add_mul, csm] at hx
    convert hx.add (hw.const_smul c) using 1
    unfold G
    rw [show ∀ a : Op n, c • (-a) = -(c • a) from fun a => smul_neg c a, add_neg_cancel_right]
  have ck : Continuous (kato P) := by
    have dp := hP.continuous_deriv (by norm_num)
    exact (dp.mul hP.continuous).sub (hP.continuous.mul dp)
  have cv : ContinuousOn (fun t => star (V t)) window := fun t ht =>
    (hV.2 t ht).star.continuousAt.continuousWithinAt
  have cg : ContinuousOn G window := (cv.mul
    ((hX.continuous_deriv le_rfl).continuousOn.sub (ck.mul hX.continuous).continuousOn)).mul (flowCont hU)
  have sub : uIcc 0 s ⊆ window := fun _ ht => inside (runSeg hs ht)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := G)
    (fun t ht => hd t (sub ht)) (cg.mono sub).intervalIntegrable
  unfold F G at hi
  rw [hU.1, hV.1, show star (1 : Op n) = 1 from star_one _, one_mul, mul_one, one_mul] at hi
  rw [hi, show ∀ a b d e : Op n, a - b - (a + d - (b + e)) = e - d from fun a b d e => by abel,
    ← timesSub, timesTimes]
  have hc : Complex.I / (T : ℂ) * c = -1 := by
    unfold c
    rw [div_mul_eq_mul_div, ← mul_assoc, Complex.I_mul_I, mul_div_cancel_right₀ _
      (by exact_mod_cast hT.ne')]
  rw [hc, timesNeg, timesOne, neg_sub]

section Higher
variable {n k j : ℕ} {g : ℝ}

private def energy (D : SpectralPath n k g) (t : ℝ) : ℂ := D.E t

private theorem nonzeroP (D : SpectralPath n k g) {s : ℝ} (hs : s ∈ window) : D.P s ≠ 0 := by
  obtain ⟨v, hv, he, _⟩ := (D.spectral s hs).choose_spec.2.2.2.1
  intro hz
  rw [hz] at he
  exact hv he.symm

private theorem energySmooth (D : SpectralPath n k g) (hj : j ≤ k)
    (hp : ContDiffOn ℝ j D.P window) : ContDiffOn ℝ j (energy D) window := by
  apply isOpen_Ioo.contDiffOn_iff.mpr
  intro s hs
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) (nonzeroP D hs)
  have hw : window ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hP := hp.contDiffAt hw
  have hH := (D.smooth.of_le (show (j : WithTop ℕ∞) ≤ k by exact_mod_cast hj)).contDiffAt hw
  have cf : ContDiff ℝ j (f.restrictScalars ℝ) := ContinuousLinearMap.contDiff _
  have den : ContDiffAt ℝ j (fun t => f (D.P t)) s := cf.contDiffAt.comp s hP
  have num : ContDiffAt ℝ j (fun t => f (D.H t * D.P t)) s := cf.contDiffAt.comp s (hH.mul hP)
  have hn : f (D.P s) ≠ 0 := by rw [hf]; exact one_ne_zero
  apply (num.mul (den.inv hn)).congr_of_eventuallyEq
  filter_upwards [hw, den.continuousAt.eventually_ne hn] with t ht hne
  change energy D t = f (D.H t * D.P t) * (f (D.P t))⁻¹
  rw [(D.spectral t ht).choose_spec.2.2.2.2.1, map_smul, smul_eq_mul, mul_inv_cancel_right₀ hne]
  rfl

private theorem shiftSmooth (D : SpectralPath n k g) (hj : j ≤ k)
    (hp : ContDiffOn ℝ j D.P window) : ContDiffOn ℝ j (shift D) window :=
  (D.smooth.of_le (by exact_mod_cast hj)).sub ((energySmooth D hj hp).smul contDiffOn_const)

private theorem resSmooth (D : SpectralPath n k g) (hj : j ≤ k)
    (hp : ContDiffOn ℝ j D.P window) : ContDiffOn ℝ j (res D) window := by
  have hc := (shiftSmooth D hj hp).add hp
  apply isOpen_Ioo.contDiffOn_iff.mpr
  intro s hs
  have hw : window ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hi : ContDiffAt ℝ j Ring.inverse (shift D s + D.P s) :=
    contDiffAt_ringInverse ℝ (resolve D hs).unit.unit
  exact (hi.comp s (hc.contDiffAt hw)).sub (hp.contDiffAt hw)

private theorem smoothStep {S : Set ℝ} (ho : IsOpen S) {F G : Adiabatic.Path n}
    (hd : ∀ t ∈ S, HasDerivAt F (G t) t) (hg : ContDiffOn ℝ j G S) : ContDiffOn ℝ (↑(j+1)) F S := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen ho]
  exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
    fun h => (WithTop.coe_ne_top h).elim, hg.congr fun t ht => (hd t ht).deriv⟩

private theorem diffDown {S : Set ℝ} (ho : IsOpen S) {F : Adiabatic.Path n}
    (hf : ContDiffOn ℝ k F S) (hj : j < k) : ContDiffOn ℝ j (deriv F) S :=
  hf.deriv_of_isOpen ho (by exact_mod_cast (show j+1 ≤ k from hj))

private theorem smoothP (D : SpectralPath n k g) (hj : j ≤ k) : ContDiffOn ℝ j D.P window := by
  induction j with
  | zero => simpa using D.continuousP
  | succ j ih =>
    have hp := ih (by omega)
    have hr := resSmooth D (by omega : j ≤ k) hp
    have dh := diffDown isOpen_Ioo D.smooth hj
    exact smoothStep isOpen_Ioo (fun t ht => specDeriv D (by omega) ht)
      (((hr.mul dh).mul hp).add ((hp.mul dh).mul hr)).neg

private theorem diffAtOp {S : Set ℝ} (ho : IsOpen S) {F : Adiabatic.Path n}
    (hf : ContDiffOn ℝ k F S) (hk : 1 ≤ k) {s : ℝ} (hs : s ∈ S) : HasDerivAt F (deriv F s) s :=
  ((hf.differentiableOn (by exact_mod_cast (show k ≠ 0 by omega))) s hs).differentiableAt
    (ho.mem_nhds hs) |>.hasDerivAt

private def zone : Set ℝ := Ioo (-1/2) (3/2)
private theorem zoneOpen : IsOpen zone := isOpen_Ioo
private theorem zoneWin : zone ⊆ window := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
private theorem runZone : runInterval ⊆ zone := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
private theorem run0 : (0 : ℝ) ∈ runInterval := by norm_num [runInterval]
private theorem run1 : (1 : ℝ) ∈ runInterval := by norm_num [runInterval]

private theorem localFlow {A : Adiabatic.Path n} (hc : ContinuousOn A window)
    (ha : ∀ t ∈ window, star (A t) = -A t) :
    ∃ W : Adiabatic.Path n, W 0 = 1 ∧ (∀ t ∈ zone, HasDerivAt W (A t * W t) t) ∧
      ∀ t ∈ zone, IsUnitary (W t) := by
  let f := fun t : ℝ => (projIcc (-1/2 : ℝ) (3/2) (by norm_num) t : ℝ)
  have hf (t : ℝ) : f t ∈ window := by
    have ht : f t ∈ Icc (-1/2 : ℝ) (3/2) := (projIcc _ _ _ t).property
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have cf : Continuous f := continuous_subtype_val.comp continuous_projIcc
  obtain ⟨W, hw⟩ := skewFlow (hc.comp_continuous cf hf) (fun t => ha _ (hf t))
  refine ⟨W, hw.1, ?_, fun t ht => unitFlow hw (fun y _ => ha _ (hf y)) (zoneWin ht)⟩
  intro t ht
  have h := hw.2 t (zoneWin ht)
  change HasDerivAt W (A (f t) * W t) t at h
  rwa [show f t = t by unfold f; rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]] at h

private structure Frame (D : SpectralPath n k g) (W : Adiabatic.Path n) : Prop where
  init : W 0 = 1
  ode : ∀ t ∈ zone, HasDerivAt W (kato D.P t * W t) t
  unit : ∀ t ∈ zone, IsUnitary (W t)
  smooth : ContDiffOn ℝ k W zone
  adj : ContDiffOn ℝ k (fun t => star (W t)) zone

private theorem makeFrame (D : SpectralPath n k g) (hk : 1 ≤ k) : ∃ W, Frame D W := by
  have hp := smoothP D le_rfl
  have hc (m : ℕ) (hm : m < k) : ContDiffOn ℝ m (kato D.P) window := by
    have hd := diffDown isOpen_Ioo hp hm
    have h := smoothP D hm.le
    exact (hd.mul h).sub (h.mul hd)
  have ha (t : ℝ) (ht : t ∈ window) : star (kato D.P t) = -kato D.P t := by
    have hd := diffAtOp isOpen_Ioo hp hk ht
    have he := hd.star.unique (hd.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact (resolve D hy).proj.2))
    unfold kato Adiabatic.comm
    rw [adjSub, adjMul, adjMul, he, (resolve D ht).proj.2, neg_sub]
  obtain ⟨W, hw, hd, hu⟩ := localFlow (hc 0 hk).continuousOn ha
  have had (t : ℝ) (ht : t ∈ zone) : HasDerivAt (fun y => star (W y))
      (-(star (W t) * kato D.P t)) t := by
    have h := (hd t ht).star
    rwa [adjMul, ha t (zoneWin ht), mneg] at h
  have h (m : ℕ) (hm : m ≤ k) : ContDiffOn ℝ m W zone ∧
      ContDiffOn ℝ m (fun t => star (W t)) zone := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero, contDiffOn_zero]
      exact ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt,
        fun t ht => (had t ht).continuousAt.continuousWithinAt⟩
    | succ m ih =>
      obtain ⟨hl, hr⟩ := ih (by omega)
      have hK := (hc m hm).mono zoneWin
      exact ⟨smoothStep zoneOpen hd (hK.mul hl), smoothStep zoneOpen had (hr.mul hK).neg⟩
  exact ⟨W, hw, hd, hu, (h k le_rfl).1, (h k le_rfl).2⟩

private def base (D : SpectralPath n k g) (W : Adiabatic.Path n) (t : ℝ) := D.P t * W t

private theorem baseSmooth {D : SpectralPath n k g} {W : Adiabatic.Path n} (hw : Frame D W) :
    ContDiffOn ℝ k (base D W) zone := ((smoothP D le_rfl).mono zoneWin).mul hw.smooth

private theorem baseRange (D : SpectralPath n k g) (W : Adiabatic.Path n) {t : ℝ} (ht : t ∈ zone) :
    D.P t * base D W t = base D W t := by
  unfold base; rw [← mul_assoc, (resolve D (zoneWin ht)).proj.1]

private theorem baseZero (D : SpectralPath n k g) (W : Adiabatic.Path n) {t : ℝ} (ht : t ∈ zone) :
    shift D t * base D W t = 0 := by
  unfold base; rw [← mul_assoc, (resolve D (zoneWin ht)).ap, zero_mul]

private theorem baseDeriv {D : SpectralPath n k g} {W : Adiabatic.Path n} (hw : Frame D W)
    (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ zone) :
    deriv (base D W) t = -(res D t * deriv D.H t * base D W t) := by
  have hr := resolve D (zoneWin ht)
  have dp := specDeriv D hk (zoneWin ht)
  have he := (product_derivative dp (hw.ode t ht)).deriv
  change deriv (base D W) t = _ at he
  rw [he, kato, Adiabatic.comm, dp.deriv]
  unfold base
  have hz : D.P t * (res D t * deriv D.H t * D.P t) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hr.pr, zero_mul, zero_mul]
  have hp : D.P t * (D.P t * deriv D.H t * res D t) = D.P t * deriv D.H t * res D t := by
    rw [← mul_assoc, ← mul_assoc, hr.proj.1]
  rw [← mul_assoc (D.P t) (_-_), mul_sub, ← mul_assoc (D.P t) (-_),
    ← mul_assoc (D.P t) (D.P t), hr.proj.1, mneg, mul_add, hz, hp, zero_add,
    negm (D.P t * deriv D.H t * res D t), mul_assoc (D.P t * deriv D.H t), hr.rp, mul_zero, neg_zero, zero_sub,
    neg_neg, negm, add_mul, mul_assoc (res D t * deriv D.H t)]
  abel

private theorem baseOff {D : SpectralPath n k g} {W : Adiabatic.Path n} (hw : Frame D W)
    (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ zone) : D.P t * deriv (base D W) t = 0 := by
  rw [baseDeriv hw hk ht, mneg, ← mul_assoc, ← mul_assoc, (resolve D (zoneWin ht)).pr,
    zero_mul, zero_mul, neg_zero]

private def small (T : ℝ) := Complex.I / (T : ℂ)
private def freq (T : ℝ) := Complex.I * (T : ℂ)

private theorem smallNorm {T : ℝ} (ht : 0 < T) : ‖small T‖ = T⁻¹ := by
  simp [small, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]

private theorem scaleCancel {T : ℝ} (ht : 0 < T) : freq T * small T = -1 := by
  unfold freq small
  rw [mul_comm, div_mul_eq_mul_div, ← mul_assoc, Complex.I_mul_I,
    mul_div_cancel_right₀ _ (by exact_mod_cast ht.ne')]

private def defect (D : SpectralPath n k g) (T : ℝ) (F : Adiabatic.Path n) (t : ℝ) :=
  deriv F t + freq T • (shift D t * F t)

private theorem correction (D : SpectralPath n k g) {T : ℝ} (ht : 0 < T)
    {F B : Adiabatic.Path n} {t : ℝ} (hf : DifferentiableAt ℝ F t) (hb : DifferentiableAt ℝ B t)
    (c : ℂ) (he : defect D T F t = c • (shift D t * B t)) :
    defect D T (fun y => F y + (c * small T) • B y) t = (c * small T) • deriv B t := by
  have hd : HasDerivAt (fun y => F y + (c * small T) • B y)
      (deriv F t + (c * small T) • deriv B t) t := hf.hasDerivAt.add (hb.hasDerivAt.const_smul (c * small T))
  unfold defect at he ⊢
  rw [hd.deriv, mul_add, cms, show ∀ a b : Op n, freq T • (a+b) = freq T • a + freq T • b
    from fun a b => smul_add _ a b, timesTimes, mul_left_comm, scaleCancel ht, mul_neg_one, timesNeg, ← he]
  abel

private theorem opMulBound {a b : Op n} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a*b‖ ≤ x*y :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem leftContr {a : Op n} (ha : ‖a‖ ≤ 1) (b : Op n) : ‖a*b‖ ≤ ‖b‖ := by
  simpa only [one_mul] using opMulBound ha (le_rfl : ‖b‖ ≤ ‖b‖)

private theorem rightContr (a : Op n) {b : Op n} (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ ‖a‖ := by
  simpa only [mul_one] using opMulBound (le_rfl : ‖a‖ ≤ ‖a‖) hb

private theorem adjBound {a : Op n} (ha : IsUnitary a) : ‖star a‖ ≤ 1 := by
  apply unitBound
  rw [show star (star a) = a from star_star a, ha.2]

private theorem waveBound (D : SpectralPath n k g) (T : ℝ) {U : Adiabatic.Path n}
    (hu : Evolves (physicalGenerator D.H T) U) (F : Adiabatic.Path n)
    (hf : ∀ t ∈ runInterval, DifferentiableAt ℝ F t) {C : ℝ}
    (hc : ∀ t ∈ runInterval, ‖defect D T F t‖ ≤ C) {s : ℝ} (hs : s ∈ runInterval) :
    leakage D.P U s ≤ ‖(1-D.P s)*F s‖ + (C + ‖F 0 - D.P 0‖) := by
  let A := fun t => (-freq T) • ((D.E t : ℂ) • (1 : Op n))
  have ca : ContinuousOn A window := (continuousOn_const (c := -freq T)).smul
    ((Complex.continuous_ofReal.comp_continuousOn D.continuousE).smul (continuousOn_const (c := (1 : Op n))))
  have ha (t : ℝ) (_ : t ∈ window) : star (A t) = -A t := by
    unfold A freq
    rw [adjSmul, adjSmul, show star (1 : Op n) = 1 from star_one _, Complex.star_def,
      map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
      neg_mul, neg_neg, timesNeg, neg_neg]
  obtain ⟨Z, hz, dz, uz⟩ := localFlow ca ha
  have uu (t : ℝ) (ht : t ∈ runInterval) : IsUnitary (U t) := by
    apply unitFlow hu _ (inside ht)
    intro y hy
    rw [starPhys (D.spectral y hy).choose_spec.2.1]
    unfold physicalGenerator
    rw [neg_mul, timesNeg, neg_neg]
  let L := fun t => star (U t) * F t * Z t
  let G := fun t => star (U t) * defect D T F t * Z t
  have hd (t : ℝ) (ht : t ∈ runInterval) : HasDerivAt L (G t) t := by
    have h := derivativeBox (hu.2 t (inside ht)) (hf t ht).hasDerivAt (dz t (runZone ht))
    rw [starPhys (D.spectral t (inside ht)).choose_spec.2.1] at h
    have he : freq T • D.H t * F t + deriv F t + F t * A t = defect D T F t := by
      unfold A defect shift
      rw [csm, cms, cms, mul_one, timesNeg, sub_mul, csm, one_mul, timesSub]; abel
    exact h.congr_deriv (by unfold G; unfold freq at he; rw [he])
  have hg (t : ℝ) (ht : t ∈ runInterval) : ‖G t‖ ≤ C :=
    (rightContr _ (unitBound (uz t (runZone ht)).1)).trans
      ((leftContr (adjBound (uu t ht)) _).trans (hc t ht))
  have hl : ‖L s - L 0‖ ≤ C := by
    have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hg run0 hs
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at hb
    exact hb.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hc 0 run0)) hs.2)
  have he : L 0 = F 0 := by
    unfold L; rw [hu.1, hz, show star (1 : Op n) = 1 from star_one _, one_mul, mul_one]
  rw [he] at hl
  have hb : ‖L s - D.P 0‖ ≤ C + ‖F 0 - D.P 0‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (F 0) _).trans (add_le_add hl le_rfl)
  have hq := projBound (complement (resolve D (inside hs)).proj)
  have hi : U s * L s = F s * Z s := by
    unfold L; rw [← mul_assoc, ← mul_assoc, (uu s hs).2, one_mul]
  unfold leakage
  rw [mul_assoc, ← sub_sub_cancel (L s) (D.P 0), mul_sub, hi, mul_sub,
    ← mul_assoc (1-D.P s) (F s), sub_sub_cancel]
  exact (norm_sub_le _ _).trans (add_le_add (rightContr _ (unitBound (uz s (runZone hs)).1))
    ((leftContr hq _).trans ((leftContr (unitBound (uu s hs).1) _).trans hb)))

private theorem deriveZero {F : Adiabatic.Path n} {d : Op n} {t : ℝ} (hd : HasDerivAt F d t)
    (he : ∀ᶠ y in 𝓝 t, F y = 0) : d = 0 :=
  hd.unique ((hasDerivAt_const t (0 : Op n)).congr_of_eventuallyEq he)

private theorem normScale (c : ℂ) (a : Op n) : ‖c • a‖ = ‖c‖ * ‖a‖ := norm_smul c a

private theorem shiftD (D : SpectralPath n 2 g) {t : ℝ} (ht : t ∈ window) :
    deriv (shift D) t = deriv D.H t - deriv (energy D) t • (1 : Op n) := by
  have he := energySmooth D le_rfl (smoothP D le_rfl)
  have hd := ((he.differentiableOn (by norm_num)) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  exact ((diffAtOp isOpen_Ioo D.smooth (by decide) ht).sub
    (hd.hasDerivAt.smul_const (1 : Op n))).deriv

private theorem shiftDD (D : SpectralPath n 2 g) {t : ℝ} (ht : t ∈ window) :
    deriv (deriv (shift D)) t = deriv (deriv D.H) t - deriv (deriv (energy D)) t • (1 : Op n) := by
  have he := energySmooth D le_rfl (smoothP D le_rfl)
  have de : ContDiffOn ℝ 1 (deriv (energy D)) window := he.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd := ((de.differentiableOn one_ne_zero) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have dh := diffAtOp isOpen_Ioo (diffDown isOpen_Ioo D.smooth (by decide : 1 < 2)) le_rfl ht
  apply HasDerivAt.deriv
  apply (dh.sub (hd.hasDerivAt.smul_const (1 : Op n))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using shiftD D hy

private theorem shiftDBound (D : SpectralPath n 2 g) {t : ℝ} (ht : t ∈ window)
    {M : ℝ} (hm : ‖deriv D.H t‖ ≤ M) : ‖deriv (shift D) t‖ ≤ 2*M := by
  have hp := smoothP D le_rfl
  have hr := resolve D ht
  have da := diffAtOp isOpen_Ioo (shiftSmooth D le_rfl hp) (by decide) ht
  have dp := diffAtOp isOpen_Ioo hp (by decide) ht
  have hz := deriveZero (product_derivative da dp) (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using (resolve D hy).ap)
  have he := congrArg (D.P t * ·) hz
  rw [mul_add, ← mul_assoc (D.P t) (shift D t), hr.pa, zero_mul, add_zero, mul_zero,
    shiftD D ht, sub_mul, csm, one_mul, mul_sub, cms, hr.proj.1, sub_eq_zero] at he
  have hp1 : ‖D.P t‖ = 1 := by
    have hh := adjNorm (D.P t)
    rw [hr.proj.2, hr.proj.1] at hh
    nlinarith [norm_pos_iff.mpr (nonzeroP D ht), projBound hr.proj]
  have hb := (leftContr (projBound hr.proj) _).trans ((rightContr (deriv D.H t) (projBound hr.proj)).trans hm)
  rw [he, normScale, hp1, mul_one] at hb
  rw [shiftD D ht, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add hm ?_)
  rw [normScale]
  exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖(1 : Op n)‖ ≤ 1 from
    ContinuousLinearMap.norm_id_le)).trans hb

private def liftPath (D : SpectralPath n k g) (B : Adiabatic.Path n) (t : ℝ) := res D t * deriv B t

private theorem liftSmooth (D : SpectralPath n k g) {B : Adiabatic.Path n} (hj : j < k)
    (hb : ContDiffOn ℝ (↑(j+1)) B zone) : ContDiffOn ℝ j (liftPath D B) zone :=
  ((resSmooth D hj.le (smoothP D hj.le)).mono zoneWin).mul (diffDown zoneOpen hb (by omega : j < j+1))

private theorem liftRange (D : SpectralPath n k g) (B : Adiabatic.Path n) {t : ℝ} (ht : t ∈ zone) :
    D.P t * liftPath D B t = 0 := by
  unfold liftPath; rw [← mul_assoc, (resolve D (zoneWin ht)).pr, zero_mul]

private theorem liftEq (D : SpectralPath n k g) {B : Adiabatic.Path n} {t : ℝ} (ht : t ∈ zone)
    (hb : D.P t * deriv B t = 0) : shift D t * liftPath D B t = deriv B t := by
  unfold liftPath; rw [← mul_assoc, (resolve D (zoneWin ht)).ar, sub_mul, one_mul, hb, sub_zero]

private theorem baseBound {D : SpectralPath n k g} {W : Adiabatic.Path n} (hw : Frame D W)
    {t : ℝ} (ht : t ∈ zone) : ‖base D W t‖ ≤ 1 :=
  (leftContr (projBound (resolve D (zoneWin ht)).proj) _).trans (unitBound (hw.unit t ht).1)

private theorem baseDBound {D : SpectralPath n 2 g} {W : Adiabatic.Path n} (hw : Frame D W)
    {t : ℝ} (ht : t ∈ runInterval) {M : ℝ} (hm : ‖deriv D.H t‖ ≤ M) :
    ‖deriv (base D W) t‖ ≤ g⁻¹ * M := by
  rw [baseDeriv hw (by decide) (runZone ht), norm_neg]
  exact (rightContr _ (baseBound hw (runZone ht))).trans (opMulBound (resBound D ht) hm)

private theorem liftBound {D : SpectralPath n 2 g} {W : Adiabatic.Path n} (hw : Frame D W)
    {t : ℝ} (ht : t ∈ runInterval) {M : ℝ} (hm : ‖deriv D.H t‖ ≤ M) :
    ‖liftPath D (base D W) t‖ ≤ g⁻¹ * (g⁻¹ * M) :=
  opMulBound (resBound D ht) (baseDBound hw ht hm)

private theorem acceleration {D : SpectralPath n 2 g} {W : Adiabatic.Path n} (hw : Frame D W)
    {t : ℝ} (ht : t ∈ runInterval) {M N : ℝ} (hm : ‖deriv D.H t‖ ≤ M)
    (hn : ‖deriv (deriv D.H) t‖ ≤ N) :
    ‖res D t * deriv (deriv (base D W)) t‖ ≤ g⁻¹ * (g⁻¹ * N +
      (g⁻¹ * (2*M)) * (g⁻¹ * M) + (g⁻¹ * (2*M)) * (g⁻¹ * M)) := by
  let B := base D W
  have hz := runZone ht
  have hr := resolve D (inside ht)
  have sa := (shiftSmooth D le_rfl (smoothP D le_rfl)).mono zoneWin
  have sb : ContDiffOn ℝ (↑(2 : ℕ)) B zone := baseSmooth hw
  have da := diffAtOp zoneOpen sa (by decide) hz
  have db := diffAtOp zoneOpen sb (by decide) hz
  have dda := diffAtOp zoneOpen (diffDown zoneOpen sa (by decide : 1 < 2)) le_rfl hz
  have ddb := diffAtOp zoneOpen (diffDown zoneOpen sb (by decide : 1 < 2)) le_rfl hz
  have he := deriveZero ((product_derivative dda db).add (product_derivative da ddb)) (by
    filter_upwards [zoneOpen.mem_nhds hz] with y hy
    exact deriveZero (product_derivative (diffAtOp zoneOpen sa (by decide) hy)
      (diffAtOp zoneOpen sb (by decide) hy)) (by
        filter_upwards [zoneOpen.mem_nhds hy] with z hzz using baseZero D W hzz))
  have heq := congrArg (res D t * ·) he
  have hzb : res D t * B t = 0 := by
    unfold B base; rw [← mul_assoc, hr.rp, zero_mul]
  rw [mul_add, mul_add, mul_add, mul_zero, ← mul_assoc (res D t) (shift D t), hr.ra,
    shiftDD D (inside ht), sub_mul, csm, one_mul, mul_sub, cms, hzb,
    timesZero, sub_zero,
    ← mul_assoc (res D t) (deriv (deriv D.H) t), ← mul_assoc (res D t) (deriv (shift D) t),
    ← add_assoc, add_eq_zero_iff_eq_neg'] at heq
  have hrr : res D t * (1-D.P t) = res D t := by rw [mul_sub, mul_one, hr.rp, sub_zero]
  change ‖res D t * deriv (deriv B) t‖ ≤ _
  have hb := opMulBound (opMulBound (resBound D ht) (shiftDBound D (inside ht) hm)) (baseDBound hw ht hm)
  have hN := (rightContr _ (baseBound hw hz)).trans (opMulBound (resBound D ht) hn)
  have hh := norm_add_le_of_le (norm_add_le_of_le hN hb) hb
  have hq := congrArg (res D t * ·) heq
  rw [← mul_assoc, hrr, mneg] at hq
  rw [hq, norm_neg]
  exact opMulBound (resBound D ht) hh

private theorem liftDBound {D : SpectralPath n 2 g} {W : Adiabatic.Path n} (hw : Frame D W)
    {t : ℝ} (ht : t ∈ runInterval) {M N : ℝ} (hm : ‖deriv D.H t‖ ≤ M)
    (hn : ‖deriv (deriv D.H) t‖ ≤ N) :
    ‖deriv (liftPath D (base D W)) t‖ ≤ N / g^2 + 7*M^2 / g^3 := by
  let B := base D W
  let Y := liftPath D B
  have hz := runZone ht
  have hr := resolve D (inside ht)
  have hp := smoothP D le_rfl
  have da := diffAtOp isOpen_Ioo (shiftSmooth D le_rfl hp) (by decide) (inside ht)
  have dp := diffAtOp isOpen_Ioo hp (by decide) (inside ht)
  have sb : ContDiffOn ℝ (↑(2 : ℕ)) B zone := baseSmooth hw
  have dy : HasDerivAt Y (deriv Y t) t := diffAtOp zoneOpen
    (liftSmooth D (by decide : 1 < 2) sb) le_rfl hz
  have ddb := diffAtOp zoneOpen (diffDown zoneOpen sb (by decide : 1 < 2)) le_rfl hz
  have eq := (product_derivative da dy).unique (ddb.congr_of_eventuallyEq (by
    filter_upwards [zoneOpen.mem_nhds hz] with y hy using liftEq D hy (baseOff hw (by decide) hy)))
  have off := deriveZero (product_derivative dp dy) (by
    filter_upwards [zoneOpen.mem_nhds hz] with y hy using liftRange D B hy)
  have hq := congrArg (res D t * ·) eq
  rw [mul_add, ← mul_assoc, ← mul_assoc, hr.ra, sub_mul, one_mul, add_eq_zero_iff_eq_neg'.mp off,
    sub_neg_eq_add] at hq
  have hid : deriv Y t = res D t * deriv (deriv B) t - res D t * deriv (shift D) t * Y t -
      deriv D.P t * Y t := by rw [← hq]; abel
  have hyp : D.P t * Y t = 0 := liftRange D B hz
  have hpY : ‖deriv D.P t * Y t‖ ≤ (M * g⁻¹) * (g⁻¹ * (g⁻¹ * M)) := by
    rw [(specDeriv D (by decide) (inside ht)).deriv, negm, norm_neg, add_mul,
      mul_assoc (res D t * deriv D.H t), hyp, mul_zero, zero_add]
    exact opMulBound (opMulBound ((leftContr (projBound hr.proj) _).trans hm) (resBound D ht))
      (liftBound hw ht hm)
  have haY := opMulBound (opMulBound (resBound D ht) (shiftDBound D (inside ht) hm)) (liftBound hw ht hm)
  change ‖deriv Y t‖ ≤ _
  rw [hid]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (acceleration hw ht hm hn) haY)) hpY).trans ?_)
  exact le_of_eq (by ring)

private theorem startDefect {D : SpectralPath n k g} {W : Adiabatic.Path n} (hw : Frame D W)
    (T : ℝ) {t : ℝ} (ht : t ∈ zone) : defect D T (base D W) t = deriv (base D W) t := by
  rw [defect, baseZero D W ht, timesZero, add_zero]

end Higher

/-- R5: dimension-independent first-order transition AMPLITUDE bound. -/
theorem quantitative_adiabatic {n : ℕ} (hn : 0 < n) (g : ℝ)
    (D : SpectralPath n 2 g) (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hfirst : ∀ s ∈ runInterval, ‖deriv D.H s‖ ≤ M₁)
    (hsecond : ∀ s ∈ runInterval, ‖deriv (deriv D.H) s‖ ≤ M₂)
    (T : ℝ) (hT : 0 < T) (U : Path n)
    (hU : Evolves (physicalGenerator D.H T) U) :
    ∀ s ∈ runInterval, leakage D.P U s ≤
      T⁻¹ * (2 * M₁ / g^2 + M₂ / g^2 + 7 * M₁^2 / g^3) := by
  obtain ⟨W, hw⟩ := makeFrame D (by decide)
  let B := base D W
  let Y := liftPath D B
  let F := fun t => B t + small T • Y t
  have sb : ContDiffOn ℝ (↑(2 : ℕ)) B zone := baseSmooth hw
  have sy : ContDiffOn ℝ (↑(1 : ℕ)) Y zone := liftSmooth D (by decide : 1 < 2) sb
  have db (t : ℝ) (ht : t ∈ runInterval) := diffAtOp zoneOpen sb (by decide) (runZone ht)
  have dy (t : ℝ) (ht : t ∈ runInterval) := diffAtOp zoneOpen sy le_rfl (runZone ht)
  have df (t : ℝ) (ht : t ∈ runInterval) : DifferentiableAt ℝ F t :=
    ((db t ht).add ((dy t ht).const_smul (small T))).differentiableAt
  have hf (t : ℝ) (ht : t ∈ runInterval) : ‖defect D T F t‖ ≤
      T⁻¹ * (M₂ / g^2 + 7*M₁^2 / g^3) := by
    have he := correction D hT (db t ht).differentiableAt (dy t ht).differentiableAt 1 (by
      rw [timesOne, show shift D t * Y t = deriv B t from liftEq D (runZone ht)
        (baseOff hw (by decide) (runZone ht))]
      exact startDefect hw T (runZone ht))
    rw [one_mul] at he
    unfold F
    rw [he, normScale, smallNorm hT]
    exact mul_le_mul_of_nonneg_left (liftDBound hw ht (hfirst t ht) (hsecond t ht)) (by positivity)
  have hy (t : ℝ) (ht : t ∈ runInterval) : ‖small T • Y t‖ ≤ T⁻¹ * (g⁻¹ * (g⁻¹ * M₁)) := by
    rw [normScale, smallNorm hT]
    exact mul_le_mul_of_nonneg_left (liftBound hw ht (hfirst t ht)) (by positivity)
  intro s hs
  have hb := waveBound D T hU F df hf hs
  have h0 : F 0 - D.P 0 = small T • Y 0 := by
    have hi : B 0 = D.P 0 := by unfold B base; rw [hw.init, mul_one]
    unfold F; rw [hi, add_sub_cancel_left]
  have he : (1-D.P s)*F s = small T • Y s := by
    have hr : D.P s * B s = B s := baseRange D W (runZone hs)
    have hz : D.P s * Y s = 0 := liftRange D B (runZone hs)
    unfold F
    rw [mul_add, sub_mul, one_mul, hr, sub_self, zero_add, cms, sub_mul, one_mul, hz, sub_zero]
  rw [he, h0] at hb
  refine hb.trans ((add_le_add (hy s hs) (add_le_add le_rfl (hy 0 run0))).trans ?_)
  exact le_of_eq (by ring)

section Switching
variable {n k m : ℕ} {g : ℝ}

private def FlatEnds (B : Adiabatic.Path n) : Prop :=
  ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ᶠ t in 𝓝 x, deriv B t = 0

private theorem endpointZone {x : ℝ} (hx : x = 0 ∨ x = 1) : x ∈ zone := by
  rcases hx with rfl | rfl
  · exact runZone run0
  · exact runZone run1

private theorem baseFlat {D : SpectralPath n k g} {W : Adiabatic.Path n} (hw : Frame D W)
    (hk : 1 ≤ k) (hs : Switched D.H) : FlatEnds (base D W) := by
  obtain ⟨δ, hd, _, hl, hr⟩ := hs
  intro x hx
  have he : D.H =ᶠ[𝓝 x] fun _ => D.H x := by
    rcases hx with rfl | rfl
    · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hd) hd] with y hy using hl y hy
    · filter_upwards [Ioo_mem_nhds (show 1-δ < 1 by linarith) (show 1 < 1+δ by linarith)]
        with y hy using hr y hy
  filter_upwards [he.deriv, zoneOpen.mem_nhds (endpointZone hx)] with t ht hz
  rw [baseDeriv hw hk hz, ht, deriv_const, mul_zero, zero_mul, neg_zero]

private def primitiveOp (F : Adiabatic.Path n) (t : ℝ) := ∫ y in (0 : ℝ)..t, F y

private theorem primitiveD {F : Adiabatic.Path n} (hf : ContinuousOn F zone) (t : ℝ) (ht : t ∈ zone) :
    HasDerivAt (primitiveOp F) (F t) t := by
  have hs : uIcc 0 t ⊆ zone := by
    intro y hy
    rcases mem_uIcc.mp hy with hy | hy <;> constructor <;> linarith [ht.1, ht.2, hy.1, hy.2]
  exact intervalIntegral.integral_hasDerivAt_right (hf.mono hs).intervalIntegrable
    (hf.stronglyMeasurableAtFilter zoneOpen t ht) (hf.continuousAt (zoneOpen.mem_nhds ht))

private theorem nextTerm {D : SpectralPath n k g} {W B : Adiabatic.Path n} (hw : Frame D W)
    (hk : m+2 ≤ k) (hflat : FlatEnds (base D W)) (hb : ContDiffOn ℝ (↑(m+2)) B zone)
    (hoff : ∀ t ∈ zone, D.P t * deriv B t = 0) (hf : FlatEnds B) :
    ∃ C : Adiabatic.Path n, ContDiffOn ℝ (↑(m+1)) C zone ∧
      (∀ t ∈ zone, D.P t * deriv C t = 0) ∧ FlatEnds C ∧
      (∀ t ∈ zone, shift D t * C t = deriv B t) ∧ C 0 = 0 ∧ (1-D.P 1)*C 1 = 0 := by
  let Y := liftPath D B
  let L := base D W
  let G := fun t => star (W t) * deriv Y t
  let J := primitiveOp G
  let C := fun t => Y t - L t * J t
  have sy : ContDiffOn ℝ (↑(m+1)) Y zone := liftSmooth D (by omega : m+1 < k) hb
  have sg : ContDiffOn ℝ m G zone :=
    (hw.adj.of_le (by exact_mod_cast (show m ≤ k by omega))).mul (diffDown zoneOpen sy (by omega))
  have dj : ∀ t ∈ zone, HasDerivAt J (G t) t := primitiveD sg.continuousOn
  have sj : ContDiffOn ℝ (↑(m+1)) J zone := smoothStep zoneOpen dj sg
  have sl : ContDiffOn ℝ (↑(m+1)) L zone :=
    (baseSmooth hw).of_le (by exact_mod_cast (show m+1 ≤ k by omega))
  have dc (t : ℝ) (ht : t ∈ zone) : deriv C t =
      deriv Y t - (deriv L t * J t + L t * G t) :=
    ((diffAtOp zoneOpen sy (by omega) ht).sub (product_derivative
      (diffAtOp zoneOpen sl (by omega) ht) (dj t ht))).deriv
  have hye (x : ℝ) (hx : x = 0 ∨ x = 1) : Y =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hf x hx] with t ht
    change res D t * deriv B t = 0
    rw [ht, mul_zero]
  refine ⟨C, sy.sub (sl.mul sj), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have he : L t * G t = D.P t * deriv Y t := by
      unfold L base G
      rw [← mul_assoc, mul_assoc (D.P t) (W t), (hw.unit t ht).2, mul_one]
    have ho : D.P t * deriv L t = 0 := baseOff hw (by omega) ht
    rw [dc t ht, mul_sub, mul_add, ← mul_assoc (D.P t) (deriv L t), ho, zero_mul,
      zero_add, ← mul_assoc, show D.P t * L t = L t from baseRange D W ht, he, sub_self]
  · intro x hx
    filter_upwards [(hye x hx).deriv, hflat x hx, zoneOpen.mem_nhds (endpointZone hx)] with t hy hl ht
    change deriv L t = 0 at hl
    rw [deriv_const] at hy
    rw [dc t ht, hl, hy, zero_mul, zero_add]
    unfold G
    rw [hy, mul_zero, mul_zero, sub_zero]
  · intro t ht
    unfold C
    rw [mul_sub, ← mul_assoc (shift D t) (L t), show shift D t * L t = 0 from baseZero D W ht,
      zero_mul, sub_zero]
    exact liftEq D ht (hoff t ht)
  · have hy : Y 0 = 0 := (hye 0 (Or.inl rfl)).eq_of_nhds
    have hj : J 0 = 0 := intervalIntegral.integral_same
    unfold C; rw [hy, hj, mul_zero, sub_zero]
  · have hy : Y 1 = 0 := (hye 1 (Or.inr rfl)).eq_of_nhds
    have hl : D.P 1 * L 1 = L 1 := baseRange D W (runZone run1)
    unfold C; rw [hy, mul_sub, mul_zero, ← mul_assoc, sub_mul, one_mul, hl, sub_self, zero_mul, sub_zero]

private def Approximation (D : SpectralPath n k g) (j : ℕ) (B : Adiabatic.Path n) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ F : Adiabatic.Path n,
    (∀ t ∈ runInterval, DifferentiableAt ℝ F t) ∧ F 0 = D.P 0 ∧ (1-D.P 1)*F 1 = 0 ∧
      ∀ t ∈ runInterval, defect D T F t = (small T)^j • deriv B t

private theorem expandPath {D : SpectralPath n k g} {W : Adiabatic.Path n} (hw : Frame D W)
    (hk : 1 ≤ k) (hs : Switched D.H) (j : ℕ) (hj : j < k) :
    ∃ B : Adiabatic.Path n, ContDiffOn ℝ (↑(k-j)) B zone ∧
      (∀ t ∈ zone, D.P t * deriv B t = 0) ∧ FlatEnds B ∧ Approximation D j B := by
  have hf := baseFlat hw hk hs
  induction j with
  | zero =>
    rw [Nat.sub_zero]
    refine ⟨base D W, baseSmooth hw, fun _ ht => baseOff hw hk ht, hf, ?_⟩
    intro T _
    refine ⟨base D W, fun _ ht => (diffAtOp zoneOpen (baseSmooth hw) hk (runZone ht)).differentiableAt,
      ?_, ?_, ?_⟩
    · unfold base; rw [hw.init, mul_one]
    · rw [sub_mul, one_mul, baseRange D W (runZone run1), sub_self]
    · intro t ht
      rw [pow_zero, timesOne, startDefect hw T (runZone ht)]
  | succ j ih =>
    obtain ⟨B, sb, ob, fb, ab⟩ := ih (by omega)
    have he : k-j = (k-j-2)+2 := by omega
    rw [he] at sb
    obtain ⟨C, sc, oc, fc, ec, c0, c1⟩ := nextTerm hw (by omega : (k-j-2)+2 ≤ k) hf sb ob fb
    rw [show k-j.succ = (k-j-2)+1 by omega]
    refine ⟨C, sc, oc, fc, ?_⟩
    intro T ht
    obtain ⟨F, df, f0, f1, ef⟩ := ab T ht
    let c := small T ^ j * small T
    have dc (t : ℝ) (hy : t ∈ runInterval) := diffAtOp zoneOpen sc (by omega) (runZone hy)
    refine ⟨fun t => F t + c • C t, fun t hy =>
      ((df t hy).hasDerivAt.add ((dc t hy).const_smul c)).differentiableAt, ?_, ?_, ?_⟩
    · change F 0 + c • C 0 = D.P 0
      rw [f0, c0, timesZero, add_zero]
    · change (1-D.P 1) * (F 1 + c • C 1) = 0
      rw [mul_add, f1, cms, c1, timesZero, add_zero]
    · intro t hy
      rw [pow_succ]
      exact correction D ht (df t hy) (dc t hy).differentiableAt (small T ^ j)
        (by rw [ec t (runZone hy), ef t hy])

end Switching

/-- R6: a single constant works for all runtimes and all physical propagators. -/
theorem switching_adiabatic {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 2 ≤ k)
    (g : ℝ) (D : SpectralPath n k g) (hswitch : Switched D.H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ U : Path n,
      Evolves (physicalGenerator D.H T) U →
        leakage D.P U 1 ≤ C / T^(k - 1) := by
  obtain ⟨W, hw⟩ := makeFrame D (by omega)
  obtain ⟨B, sb, _, _, ab⟩ := expandPath hw (by omega) hswitch (k-1) (by omega)
  have hd := (diffDown zoneOpen sb (by omega : 0 < k-(k-1))).continuousOn.mono runZone
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨C, (norm_nonneg _).trans (hc 0 run0), ?_⟩
  intro T ht U hu
  have hp : 0 < T := by linarith
  obtain ⟨F, df, f0, f1, ef⟩ := ab T hp
  have bound (t : ℝ) (hy : t ∈ runInterval) : ‖defect D T F t‖ ≤ C / T^(k-1) := by
    rw [ef t hy, normScale, norm_pow, smallNorm hp, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hc t hy) (by positivity)
  have h := waveBound D T hu F df bound run1
  rwa [f0, f1, sub_self, norm_zero, zero_add, add_zero] at h
