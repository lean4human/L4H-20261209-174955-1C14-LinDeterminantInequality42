import Target
import Compound
import Interpolation
import Majorization

open Matrix Module Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

private theorem gram_strict {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ} (hT : IsUnit T) :
    IsStrictlyPositive (Tᴴ * T) :=
  (hT.star.mul hT).isStrictlyPositive (star_mul_self_nonneg T)

private theorem det_one_add_eq_prod {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) :
    (1 + G).det = (↑(∏ i, (1 + hG.eigenvalues₀ i)) : ℂ) := by
  classical
  let U := hG.eigenvectorUnitary
  let D := Matrix.diagonal (fun i : n => (hG.eigenvalues i : ℂ))
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hp : 1 + G = φ (1 + D) := by rw [map_add, map_one]; exact congrArg (1 + ·) hG.spectral_theorem
  rw [hp]
  change det ((U : Matrix n n ℂ) * (1 + D) * (U : Matrix n n ℂ)ᴴ) = _
  rw [Matrix.det_mul_comm, ← mul_assoc]
  change det ((star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * (1 + D)) = _
  rw [Unitary.coe_star_mul_self, one_mul]
  have hD : (1 + D) = Matrix.diagonal (fun i : n => ((1 + hG.eigenvalues i : ℝ) : ℂ)) := by
    change (1 : Matrix n n ℂ) + Matrix.diagonal _ = _
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
    congr 1
    ext i
    simp [Complex.ofReal_add]
  rw [hD, Matrix.det_diagonal, ← Complex.ofReal_prod]
  congr 1
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _
    (fun i => rfl)

private theorem compare_gram_determinants {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
    {Y X : Matrix n n ℂ} (hY : IsUnit Y) (hX : IsUnit X)
    (hcomp : ∀ k ≤ Fintype.card n, ‖compound k Y‖ ≤ ‖compound k X‖) :
    (det (1 + Yᴴ * Y)).re ≤ (det (1 + Xᴴ * X)).re := by
  let Gy := Yᴴ * Y
  let Gx := Xᴴ * X
  have hy := gram_strict hY
  have hx := gram_strict hX
  let vy := hy.nonneg.isSelfAdjoint.isHermitian.eigenvalues₀
  let vx := hx.nonneg.isSelfAdjoint.isHermitian.eigenvalues₀
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hvy (i) : 0 < vy i := by
    simpa [vy, Matrix.IsHermitian.eigenvalues, e] using hy.posDef.eigenvalues_pos (e i)
  have hvx (i) : 0 < vx i := by
    simpa [vx, Matrix.IsHermitian.eigenvalues, e] using hx.posDef.eigenvalues_pos (e i)
  have hs (T : Matrix n n ℂ) (k : ℕ) :
      ‖compound k (Tᴴ * T)‖ = ‖compound k T‖ * ‖compound k T‖ := by
    rw [map_mul, compound_conjTranspose]
    exact CStarRing.norm_star_mul_self
  have hp (k : ℕ) (hk : k ≤ Fintype.card n) :
      (∏ i : Fin k, vy (Fin.castLE hk i)) ≤ ∏ i : Fin k, vx (Fin.castLE hk i) := by
    rw [← norm_compound_nonneg Gy hy.nonneg hk, ← norm_compound_nonneg Gx hx.nonneg hk, hs, hs]
    exact mul_le_mul (hcomp k hk) (hcomp k hk) (norm_nonneg _) (norm_nonneg _)
  rw [det_one_add_eq_prod hy.nonneg.isSelfAdjoint.isHermitian,
    det_one_add_eq_prod hx.nonneg.isSelfAdjoint.isHermitian, Complex.ofReal_re, Complex.ofReal_re]
  exact prod_one_add_mono_of_prod_prefix Fintype.card_pos vy vx hvy hvx
    hy.nonneg.isSelfAdjoint.isHermitian.eigenvalues₀_antitone hp

private theorem strict_compare {n : ℕ} (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 1) :
    (det (A ^ (2 : ℕ) + A ^ (2 * r) * B ^ (2 * r))).re ≤
      (det (A ^ (2 : ℕ) + CFC.abs (A * B) ^ (2 * r))).re := by
  let S := CFC.abs (A * B)
  have hS := gram_strict (hA.isUnit.mul hB.isUnit)
  have hSpos : IsStrictlyPositive S :=
    (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hS).isStrictlyPositive (CFC.abs_nonneg _)
  let Y := B ^ r * A ^ (r - 1)
  let X := S ^ r * A ^ (-1 : ℝ)
  have hY : IsUnit Y :=
    (hB.isUnit.cfcRpow r hB.nonneg).mul (hA.isUnit.cfcRpow (r - 1) hA.nonneg)
  have hX : IsUnit X :=
    (hSpos.isUnit.cfcRpow r hSpos.nonneg).mul (hA.isUnit.cfcRpow (-1) hA.nonneg)
  have hcomp (k : ℕ) (hk : k ≤ Fintype.card (Fin n)) :
      ‖compound k Y‖ ≤ ‖compound k X‖ := by
    let ii : Fin k ↪ Fin n := (Fin.castLEEmb hk).trans (Fintype.equivFin (Fin n)).symm.toEmbedding
    let : Nonempty (powersetCard (Fin n) k) := ⟨⟨Finset.univ.map ii, by simp⟩⟩
    have hAk := (hA.isUnit.map (compound k)).isStrictlyPositive (compound_nonneg hA.nonneg)
    have hBk := (hB.isUnit.map (compound k)).isStrictlyPositive (compound_nonneg hB.nonneg)
    have h := norm_power_comparison hAk hBk hr
    dsimp [X, Y, S]
    rw [map_mul, map_mul, compound_rpow hA.nonneg, compound_rpow hA.nonneg,
      compound_rpow hB.nonneg, compound_rpow hSpos.nonneg, compound_abs, map_mul]
    exact h
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := compare_gram_determinants hY hX hcomp
  have hstar (M : Matrix (Fin n) (Fin n) ℂ) (u : ℝ) : (M ^ u)ᴴ = M ^ u :=
    CFC.rpow_nonneg.isSelfAdjoint.star_eq
  have hdouble (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsStrictlyPositive M) :
      M ^ (2 * r) = M ^ r * M ^ r := by
    rw [← CFC.rpow_add hM.isUnit]; congr 1; ring
  have hAinv : A * A ^ (-1 : ℝ) = 1 ∧ A ^ (-1 : ℝ) * A = 1 := by
    exact ⟨by simpa [CFC.rpow_one A hA.nonneg] using CFC.rpow_mul_rpow_neg (a := A) 1 hA,
      by simpa [CFC.rpow_one A hA.nonneg] using CFC.rpow_neg_mul_rpow (a := A) 1 hA⟩
  have hAr : A * A ^ (r - 1) = A ^ r ∧ A ^ (r - 1) * A = A ^ r := by
    conv => lhs; lhs; lhs; rw [← CFC.rpow_one A hA.nonneg]
    conv => rhs; lhs; rhs; rw [← CFC.rpow_one A hA.nonneg]
    simp only [← CFC.rpow_add hA.isUnit]
    constructor <;> congr 1 <;> ring
  have hXeq : A * (1 + Xᴴ * X) * A = A ^ (2 : ℕ) + S ^ (2 * r) := by
    simp only [X, conjTranspose_mul, hstar, mul_add, add_mul, mul_one, pow_two]
    congr 1
    rw [hdouble S hSpos]
    calc
      _ = (A * A ^ (-1 : ℝ)) * (S ^ r * S ^ r) * (A ^ (-1 : ℝ) * A) := by simp only [mul_assoc]
      _ = _ := by simp only [hAinv.1, hAinv.2, one_mul, mul_one]
  have hYeq : A * (1 + Yᴴ * Y) * A =
      A ^ (2 : ℕ) + A ^ r * B ^ (2 * r) * A ^ r := by
    simp only [Y, conjTranspose_mul, hstar, mul_add, add_mul, mul_one, pow_two]
    congr 1
    rw [hdouble B hB]
    calc
      _ = (A * A ^ (r - 1)) * (B ^ r * B ^ r) * (A ^ (r - 1) * A) := by simp only [mul_assoc]
      _ = _ := by simp only [hAr.1, hAr.2]
  have hAfact : A ^ (2 - r : ℝ) * A ^ r = A ^ (2 : ℕ) ∧
      A ^ r * A ^ (2 - r : ℝ) = A ^ (2 : ℕ) := by
    simp only [← CFC.rpow_add hA.isUnit]
    constructor
    · rw [show 2 - r + r = 2 by ring]
      exact_mod_cast CFC.rpow_natCast A 2 hA.nonneg
    · rw [show r + (2 - r) = 2 by ring]
      exact_mod_cast CFC.rpow_natCast A 2 hA.nonneg
  have hdet : det (A ^ (2 : ℕ) + A ^ r * B ^ (2 * r) * A ^ r) =
      det (A ^ (2 : ℕ) + A ^ (2 * r) * B ^ (2 * r)) := by
    simpa only [add_mul, mul_add, hAfact.1, hAfact.2, ← mul_assoc, ← hdouble A hA] using
      Matrix.det_mul_comm (A ^ (2 - r : ℝ) + A ^ r * B ^ (2 * r)) (A ^ r)
  have hAreal : (det A).im = 0 := by
    rw [hA.nonneg.isSelfAdjoint.isHermitian.det_eq_prod_eigenvalues]
    change (∏ i, (hA.nonneg.isSelfAdjoint.isHermitian.eigenvalues i : ℂ)).im = 0
    rw [← Complex.ofReal_prod]
    exact Complex.ofReal_im _
  have hscale (Z : Matrix (Fin n) (Fin n) ℂ) :
      (det (A * Z * A)).re = ((det A).re * (det A).re) * (det Z).re := by
    rw [Matrix.det_mul, Matrix.det_mul]
    simp only [Complex.mul_re, Complex.mul_im, hAreal, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  change (det (A ^ (2 : ℕ) + A ^ (2 * r) * B ^ (2 * r))).re ≤
    (det (A ^ (2 : ℕ) + S ^ (2 * r))).re
  rw [← hdet, ← hYeq, ← hXeq, hscale, hscale]
  exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)


open Filter Topology

private theorem nonneg_compare {n : ℕ} (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) :
    (det (A ^ (2 : ℕ) + A ^ p * B ^ p)).re ≤
      (det (A ^ (2 : ℕ) + CFC.abs (A * B) ^ p)).re := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let At (t : ℝ) : M := A + t • (1 : M)
  let Bt (t : ℝ) : M := B + t • (1 : M)
  let St (t : ℝ) : M := CFC.abs (At t * Bt t)
  have hAt : Continuous At := by unfold At; fun_prop
  have hBt : Continuous Bt := by unfold Bt; fun_prop
  have hSt : Continuous St := CFC.continuous_abs.comp (hAt.mul hBt)
  have hAt' : MapsTo At (Ici 0) (Ici 0) :=
    fun _ ht => add_nonneg hA (smul_nonneg ht zero_le_one)
  have hBt' : MapsTo Bt (Ici 0) (Ici 0) :=
    fun _ ht => add_nonneg hB (smul_nonneg ht zero_le_one)
  have hSt' : MapsTo St (Ici 0) (Ici 0) := by
    intro t _
    exact (CFC.abs_nonneg (At t * Bt t) : 0 ≤ St t)
  have hpcont : ContinuousOn (fun C : M => C ^ p) (Ici 0) := by
    let r : ℝ≥0 := ⟨p, hp.le⟩
    apply (CFC.continuousOn_nnrpow r).congr
    intro C hC
    exact (CFC.nnrpow_eq_rpow (a := C) (show 0 < r from hp)).symm
  let L (t : ℝ) := (det (At t ^ (2 : ℕ) + At t ^ p * Bt t ^ p)).re
  let R (t : ℝ) := (det (At t ^ (2 : ℕ) + St t ^ p)).re
  have hdet : Continuous (Matrix.det : M → ℂ) := continuous_id.matrix_det
  have hL : ContinuousOn L (Ici 0) := by
    unfold L
    apply Complex.continuous_re.comp_continuousOn (hdet.comp_continuousOn _)
    exact (hAt.continuousOn.pow 2).add
      ((hpcont.comp hAt.continuousOn hAt').mul (hpcont.comp hBt.continuousOn hBt'))
  have hR : ContinuousOn R (Ici 0) := by
    unfold R
    apply Complex.continuous_re.comp_continuousOn (hdet.comp_continuousOn _)
    exact (hAt.continuousOn.pow 2).add (hpcont.comp hSt.continuousOn hSt')
  have hL₀ := (hL.continuousWithinAt (show (0 : ℝ) ∈ Ici 0 by simp)).mono Ioi_subset_Ici_self
  have hR₀ := (hR.continuousWithinAt (show (0 : ℝ) ∈ Ici 0 by simp)).mono Ioi_subset_Ici_self
  have hevent : L ≤ᶠ[𝓝[>] (0 : ℝ)] R := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hT : IsStrictlyPositive (t • (1 : M)) := isStrictlyPositive_one.smul ht
    have htA : IsStrictlyPositive (At t) := IsStrictlyPositive.nonneg_add hA hT
    have htB : IsStrictlyPositive (Bt t) := IsStrictlyPositive.nonneg_add hB hT
    have h := strict_compare hn htA htB (r := p / 2) ⟨by linarith, by linarith⟩
    rw [show 2 * (p / 2) = p by ring] at h
    exact h
  have h := le_of_tendsto_of_tendsto hL₀ hR₀ hevent
  simpa [L, R, St, At, Bt] using h

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn A B hA hB p hp hp'
  rw [LinConjecture42.spectralPow, LinConjecture42.spectralPow, LinConjecture42.spectralPow,
    ← CFC.rpow_eq_cfc_real hA.nonneg, ← CFC.rpow_eq_cfc_real hB.nonneg,
    ← CFC.rpow_eq_cfc_real (CFC.sqrt_nonneg _)]
  change (det (A ^ (2 : ℕ) + A ^ p * B ^ p)).re ≤
    (det (A ^ (2 : ℕ) + CFC.abs (A * B) ^ p)).re
  rcases hp.eq_or_lt with hp₀ | hp₀
  · subst p
    simp [CFC.rpow_zero _ hA.nonneg, CFC.rpow_zero _ hB.nonneg,
      CFC.rpow_zero (CFC.abs (A * B)) (CFC.abs_nonneg (A * B))]
  · exact nonneg_compare hn hA.nonneg hB.nonneg hp₀ hp'
