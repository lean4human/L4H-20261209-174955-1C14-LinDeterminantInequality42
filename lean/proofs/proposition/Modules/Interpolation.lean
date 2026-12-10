import Mathlib

open NormedSpace Complex.HadamardThreeLines

theorem exp_sandwich_norm_le {E : Type*} [CStarAlgebra E]
    (H B : E) (hH : IsSelfAdjoint H) {c l u t : ℝ} (hlu : l < u)
    (ht : t ∈ Set.Icc l u)
    (hl : ‖exp ((l : ℂ) • H) * B * exp (((c : ℂ) - l) • H)‖ ≤ 1)
    (hu : ‖exp ((u : ℂ) • H) * B * exp (((c : ℂ) - u) • H)‖ ≤ 1) :
    ‖exp ((t : ℂ) • H) * B * exp (((c : ℂ) - t) • H)‖ ≤ 1 := by
  let : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  let f : ℂ → E := fun z => exp (z • H) * B * exp (((c : ℂ) - z) • H)
  have addExp (x y : ℂ) : exp ((x + y) • H) = exp (x • H) * exp (y • H) := by
    rw [add_smul, exp_add_of_commute (((Commute.refl H).smul_left x).smul_right y)]
  have huExp (x : ℝ) : exp (((x : ℂ) * Complex.I) • H) ∈ unitary E := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    apply IsSelfAdjoint.smul_mem_skewAdjoint _ hH
    rw [skewAdjoint.mem_iff]
    change (starRingEnd ℂ) ((x : ℂ) * Complex.I) = _
    simp
  have hnorm (z : ℂ) : ‖f z‖ = ‖f z.re‖ := by
    let y := (z.im : ℂ) * Complex.I
    have hz : (z.re : ℂ) + y = z := Complex.re_add_im z
    have hlz : exp (z • H) = exp (y • H) * exp ((z.re : ℂ) • H) := by
      calc
        _ = exp ((y + (z.re : ℂ)) • H) := by rw [add_comm, hz]
        _ = _ := addExp _ _
    have hrz : exp (((c : ℂ) - z) • H) =
        exp (((c : ℂ) - z.re) • H) * exp (-y • H) := by
      calc
        _ = exp ((((c : ℂ) - z.re) + -y) • H) := by
          have he : (c : ℂ) - z = ((c : ℂ) - z.re) + -y := by
            linear_combination hz
          rw [he]
        _ = _ := addExp _ _
    have hy : exp (-y • H) ∈ unitary E := by
      simpa [y] using huExp (-z.im)
    change ‖exp (z • H) * B * exp (((c : ℂ) - z) • H)‖ = ‖f z.re‖
    rw [hlz, hrz]
    calc
      _ = ‖exp (y • H) * f z.re * exp (-y • H)‖ := by simp only [f, mul_assoc]
      _ = ‖exp (y • H) * f z.re‖ := CStarRing.norm_mul_mem_unitary _ hy
      _ = ‖f z.re‖ := CStarRing.norm_mem_unitary_mul _ (huExp z.im)
  have hdexp : Differentiable ℂ (exp : E → E) := fun x =>
    (exp_analytic (𝕂 := ℂ) x).differentiableAt
  have hd₁ : Differentiable ℂ (fun z : ℂ => exp (z • H)) :=
    hdexp.comp (differentiable_id.smul_const H)
  have hd₂ : Differentiable ℂ (fun z : ℂ => exp (((c : ℂ) - z) • H)) :=
    hdexp.comp ((differentiable_id.const_sub (c : ℂ)).smul_const H)
  have hd : Differentiable ℂ f := (hd₁.mul_const B).mul hd₂
  have hcompact : IsCompact ((fun x : ℝ => ‖f x‖) '' Set.Icc l u) :=
    isCompact_Icc.image (hd.continuous.comp Complex.continuous_ofReal).norm
  have hbound : BddAbove ((norm ∘ f) '' verticalClosedStrip l u) := by
    refine hcompact.bddAbove.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.re, hz, (hnorm z).symm⟩
  have hl' : ∀ z ∈ Complex.re ⁻¹' {l}, ‖f z‖ ≤ (1 : ℝ) := by
    intro z hz
    have hz' : z.re = l := hz
    rw [hnorm, hz']
    exact hl
  have hu' : ∀ z ∈ Complex.re ⁻¹' {u}, ‖f z‖ ≤ (1 : ℝ) := by
    intro z hz
    have hz' : z.re = u := hz
    rw [hnorm, hz']
    exact hu
  have ht' : (t : ℂ) ∈ verticalClosedStrip l u := by
    simpa [verticalClosedStrip] using ht
  simpa [f] using norm_le_interp_of_mem_verticalClosedStrip'
    hlu ht' hd.diffContOnCl hbound hl' hu'

section Ordered

variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

private theorem norm_le_one_iff_star_mul_le_one (X : E) :
    ‖X‖ ≤ 1 ↔ star X * X ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X),
    CStarRing.norm_star_mul_self, ← sq]
  exact (sq_le_one_iff₀ (norm_nonneg X)).symm

private theorem exp_log_smul_rpow (S : E) (hS : IsStrictlyPositive S) (x : ℝ) :
    exp ((x : ℂ) • CFC.log S) = S ^ x := by
  change exp (x • CFC.log S) = _
  have hlog : ContinuousOn Real.log (spectrum ℝ S) :=
    Real.continuousOn_log.mono fun r hr => (hS.spectrum_pos hr).ne'
  rw [← CFC.real_exp_eq_normedSpace_exp, CFC.log,
    ← cfc_const_mul x Real.log S hlog,
    ← cfc_comp' Real.exp (fun t => x * Real.log t) S,
    CFC.rpow_eq_cfc_real hS.nonneg]
  apply cfc_congr
  intro r hr
  change Real.exp (x * Real.log r) = r ^ x
  rw [Real.rpow_def_of_pos (hS.spectrum_pos hr), mul_comm]

private theorem star_rpow (S : E) (x : ℝ) : star (S ^ x) = S ^ x :=
  CFC.rpow_nonneg.isSelfAdjoint.star_eq

theorem order_of_abs_power_le {A B S : E}
    (hB : 0 ≤ B) (hS : IsStrictlyPositive S) (hdef : S * S = B * (A ^ 2) * B)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) (hAS : S ^ (2 * r) ≤ A ^ 2)
    (hA : 0 ≤ A) : B ^ (2 * r) ≤ A ^ (2 * (1 - r)) := by
  have hSB : B * (S ^ (2 * r)) * B ≤ S * S := by
    rw [hdef]
    exact hB.isSelfAdjoint.conjugate_le_conjugate hAS
  have hSinv : S ^ (-1 : ℝ) * S = 1 := by
    simpa [CFC.rpow_one S hS.nonneg] using CFC.rpow_neg_mul_rpow (a := S) 1 hS
  have hSSinv : S * S ^ (-1 : ℝ) = 1 := by
    simpa [CFC.rpow_one S hS.nonneg] using CFC.rpow_mul_rpow_neg (a := S) 1 hS
  have hn : ‖S ^ r * B * S ^ (-1 : ℝ)‖ ≤ 1 := by
    apply (norm_le_one_iff_star_mul_le_one _).2
    simp only [star_mul, star_rpow, hB.isSelfAdjoint.star_eq]
    have h := star_left_conjugate_le_conjugate hSB (S ^ (-1 : ℝ))
    rw [star_rpow] at h
    have hright : S ^ (-1 : ℝ) * (S * S) * S ^ (-1 : ℝ) = 1 := by
      calc
        _ = (S ^ (-1 : ℝ) * S) * (S * S ^ (-1 : ℝ)) := by simp only [mul_assoc]
        _ = 1 := by rw [hSinv, hSSinv, one_mul]
    rw [hright] at h
    convert h using 1
    rw [show (2 : ℝ) * r = r + r by ring, CFC.rpow_add hS.isUnit]
    simp only [mul_assoc]
  have hadj : ‖S ^ (-1 : ℝ) * B * S ^ r‖ ≤ 1 := by
    simpa only [star_mul, star_rpow, hB.isSelfAdjoint.star_eq, mul_assoc] using
      (norm_star (S ^ r * B * S ^ (-1 : ℝ))).trans_le hn
  have hmid : ‖B * S ^ (r - 1)‖ ≤ 1 := by
    have hm := exp_sandwich_norm_le (CFC.log S) B IsSelfAdjoint.log
      (l := -1) (u := r) (t := 0) (c := r - 1) (by linarith [hr.1]) (by
        exact ⟨by norm_num, hr.1⟩)
      (by
        simp only [← Complex.ofReal_sub, exp_log_smul_rpow _ hS]
        rw [show r - 1 - (-1 : ℝ) = r by ring]
        exact hadj)
      (by
        simp only [← Complex.ofReal_sub, exp_log_smul_rpow _ hS]
        rw [show r - 1 - r = (-1 : ℝ) by ring]
        exact hn)
    simpa only [← Complex.ofReal_sub, exp_log_smul_rpow _ hS, CFC.rpow_zero S hS.nonneg,
      one_mul, sub_zero] using hm
  have hconj := (norm_le_one_iff_star_mul_le_one _).1 hmid
  have hcancel : S ^ (r - 1) * S ^ (1 - r) = 1 := by
    rw [← CFC.rpow_add hS.isUnit, show r - 1 + (1 - r) = 0 by ring,
      CFC.rpow_zero S hS.nonneg]
  have hcancel' : S ^ (1 - r) * S ^ (r - 1) = 1 := by
    rw [← CFC.rpow_add hS.isUnit, show 1 - r + (r - 1) = 0 by ring,
      CFC.rpow_zero S hS.nonneg]
  have hBS : B ^ (2 : ℕ) ≤ S ^ (2 * (1 - r)) := by
    have h := star_left_conjugate_le_conjugate hconj (S ^ (1 - r))
    simp only [star_mul, star_rpow, hB.isSelfAdjoint.star_eq, mul_one] at h
    calc
      B ^ (2 : ℕ) =
          (S ^ (1 - r) * S ^ (r - 1)) * (B * B) * (S ^ (r - 1) * S ^ (1 - r)) := by
        rw [hcancel, hcancel', one_mul, mul_one, pow_two]
      _ ≤ S ^ (1 - r) * S ^ (1 - r) := by simpa only [mul_assoc] using h
      _ = _ := by rw [← CFC.rpow_add hS.isUnit]; congr 1; ring
  have h₁ := CFC.rpow_le_rpow hr hBS
  have h₂ := CFC.rpow_le_rpow (p := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ hAS
  have hnonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have htwo : (↑(2 : ℕ) : ℝ) = 2 := by norm_num
  rw [← CFC.rpow_natCast B 2 hB, htwo,
    CFC.rpow_rpow_of_exponent_nonneg B (2 : ℝ) r (by norm_num) hr.1 hB,
    CFC.rpow_rpow_of_exponent_nonneg S _ r (by positivity) hr.1 hS.nonneg] at h₁
  rw [CFC.rpow_rpow_of_exponent_nonneg S _ _ (by linarith [hr.1]) hnonneg hS.nonneg,
    ← CFC.rpow_natCast A 2 hA, htwo,
    CFC.rpow_rpow_of_exponent_nonneg A (2 : ℝ) _ (by norm_num) hnonneg hA] at h₂
  rw [show 2 * (1 - r) * r = 2 * r * (1 - r) by ring] at h₁
  simpa using h₁.trans h₂

private theorem rpow_smul_positive {a : E} (ha : IsStrictlyPositive a)
    {c : ℝ} (hc : 0 < c) (r : ℝ) : (c • a) ^ r = (c ^ r) • (a ^ r) := by
  have hfun : ContinuousOn (fun x : ℝ => x ^ r) (spectrum ℝ a) :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl (ha.spectrum_pos hx).ne')
  have hfun' : ContinuousOn (fun x : ℝ => x ^ r) ((c * ·) '' spectrum ℝ a) :=
    continuousOn_id.rpow_const (by
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inl (mul_pos hc (ha.spectrum_pos hx)).ne')
  rw [CFC.rpow_eq_cfc_real (smul_nonneg hc.le ha.nonneg),
    ← cfc_comp_const_mul c (fun x : ℝ => x ^ r) a hfun' ha.nonneg.isSelfAdjoint,
    CFC.rpow_eq_cfc_real ha.nonneg, ← cfc_const_mul (c ^ r) (fun x : ℝ => x ^ r) a hfun]
  exact cfc_congr fun x hx => Real.mul_rpow hc.le (ha.spectrum_pos hx).le

private theorem norm_power_contraction {A B : E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (h : ‖CFC.abs (A * B) ^ r * A ^ (-1 : ℝ)‖ ≤ 1) :
    ‖B ^ r * A ^ (r - 1)‖ ≤ 1 := by
  let S := CFC.abs (A * B)
  have hS : IsStrictlyPositive S := (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr
    ((hA.isUnit.mul hB.isUnit).star.mul (hA.isUnit.mul hB.isUnit) |>.isStrictlyPositive
      (star_mul_self_nonneg _))).isStrictlyPositive (CFC.abs_nonneg _)
  have hdef : S * S = B * (A ^ (2 : ℕ)) * B := by
    dsimp [S]
    rw [CFC.abs_mul_abs, star_mul, hA.nonneg.isSelfAdjoint.star_eq,
      hB.nonneg.isSelfAdjoint.star_eq, pow_two]
    simp only [mul_assoc]
  have hAinv : A * A ^ (-1 : ℝ) = 1 ∧ A ^ (-1 : ℝ) * A = 1 := by
    exact ⟨by simpa [CFC.rpow_one A hA.nonneg] using
        CFC.rpow_mul_rpow_neg (a := A) 1 hA,
      by simpa [CFC.rpow_one A hA.nonneg] using CFC.rpow_neg_mul_rpow (a := A) 1 hA⟩
  have ht := (norm_le_one_iff_star_mul_le_one _).1 h
  change star (S ^ r * A ^ (-1 : ℝ)) * (S ^ r * A ^ (-1 : ℝ)) ≤ 1 at ht
  have hAS : S ^ (2 * r) ≤ A ^ (2 : ℕ) := by
    have h' := star_left_conjugate_le_conjugate ht A
    simp only [star_mul, star_rpow, hA.nonneg.isSelfAdjoint.star_eq, mul_one] at h'
    rw [show (2 : ℝ) * r = r + r by ring, CFC.rpow_add hS.isUnit, pow_two]
    calc
      _ = (A * A ^ (-1 : ℝ)) * (S ^ r * S ^ r) * (A ^ (-1 : ℝ) * A) := by
        rw [hAinv.1, hAinv.2, one_mul, mul_one]
      _ ≤ A * A := by simpa only [mul_assoc] using h'
  have hBA := order_of_abs_power_le hB.nonneg hS hdef hr hAS hA.nonneg
  apply (norm_le_one_iff_star_mul_le_one _).2
  have h' := star_left_conjugate_le_conjugate hBA (A ^ (r - 1))
  rw [star_rpow, ← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hA.isUnit,
    show (r - 1) + 2 * (1 - r) + (r - 1) = 0 by ring, CFC.rpow_zero A hA.nonneg] at h'
  simp only [star_mul, star_rpow]
  rw [show (2 : ℝ) * r = r + r by ring, CFC.rpow_add hB.isUnit] at h'
  simpa only [mul_assoc] using h'

theorem norm_power_comparison [Nontrivial E] {A B : E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    ‖B ^ r * A ^ (r - 1)‖ ≤ ‖CFC.abs (A * B) ^ r * A ^ (-1 : ℝ)‖ := by
  let S := CFC.abs (A * B)
  have hS : IsStrictlyPositive S := (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr
    ((hA.isUnit.mul hB.isUnit).star.mul (hA.isUnit.mul hB.isUnit) |>.isStrictlyPositive
      (star_mul_self_nonneg _))).isStrictlyPositive (CFC.abs_nonneg _)
  let q := ‖S ^ r * A ^ (-1 : ℝ)‖
  have hq : 0 < q := norm_pos_iff.mpr
    (((hS.isUnit.cfcRpow r hS.nonneg).mul (hA.isUnit.cfcRpow (-1) hA.nonneg)).ne_zero)
  let c := (q⁻¹) ^ r⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hq) _
  have hcr : c ^ r = q⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_mul (inv_pos.mpr hq).le, inv_mul_cancel₀ hr.1.ne', Real.rpow_one]
  have habs : CFC.abs (A * (c • B)) = c • S := by
    rw [mul_smul_comm, CFC.abs_smul, Real.norm_of_nonneg hc.le]
  have hn := norm_power_contraction hA (hB.smul hc) (r := r) ⟨hr.1.le, hr.2⟩
  rw [habs, rpow_smul_positive hS hc, rpow_smul_positive hB hc, hcr,
    smul_mul_assoc, smul_mul_assoc, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hq).le] at hn
  change q⁻¹ * q ≤ 1 → q⁻¹ * ‖B ^ r * A ^ (r - 1)‖ ≤ 1 at hn
  have hscaled := hn (by simp [hq.ne'])
  change ‖B ^ r * A ^ (r - 1)‖ ≤ q
  have hmul := mul_le_mul_of_nonneg_left hscaled (le_of_lt hq)
  rwa [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul, mul_one] at hmul

end Ordered
