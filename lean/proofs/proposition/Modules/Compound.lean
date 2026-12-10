import Mathlib

open Matrix Module Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [LinearOrder n] {k : ℕ}

private def wedgeBasis (n : Type*) [Fintype n] [LinearOrder n] (k : ℕ) :
    Basis (powersetCard n k) ℂ (⋀[ℂ]^k (n → ℂ)) :=
  (Pi.basisFun ℂ n).exteriorPower k

/-- Matrix of the induced endomorphism on the exterior power in the coordinate wedge basis. -/
def compound (k : ℕ) : Matrix n n ℂ →* Matrix (powersetCard n k) (powersetCard n k) ℂ where
  toFun A := LinearMap.toMatrix (wedgeBasis n k) (wedgeBasis n k)
    (exteriorPower.map k A.toLin')
  map_one' := by rw [Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]
  map_mul' A B := by
    rw [Matrix.toLin'_mul A B, exteriorPower.map_comp,
      LinearMap.toMatrix_comp (wedgeBasis n k) (wedgeBasis n k) (wedgeBasis n k)]

private theorem compound_entry (A : Matrix n n ℂ) (s t : powersetCard n k) :
    compound k A s t =
      (A.submatrix (powersetCard.ofFinEmbEquiv.symm s) (powersetCard.ofFinEmbEquiv.symm t)).det := by
  change LinearMap.toMatrix (wedgeBasis n k) (wedgeBasis n k)
    (exteriorPower.map k A.toLin') s t = _
  rw [LinearMap.toMatrix_apply]
  unfold wedgeBasis
  rw [exteriorPower.basis_apply, exteriorPower.basis_repr_apply,
    exteriorPower.map_apply_ιMulti_family]
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose
      (A.submatrix (powersetCard.ofFinEmbEquiv.symm s) (powersetCard.ofFinEmbEquiv.symm t))]
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.toLin'_apply]

theorem compound_conjTranspose (A : Matrix n n ℂ) :
    compound k Aᴴ = (compound k A)ᴴ := by
  ext s t
  rw [Matrix.conjTranspose_apply, compound_entry, compound_entry, ← Matrix.det_conjTranspose]
  congr 1

theorem compound_diagonal (v : n → ℂ) :
    compound k (Matrix.diagonal v) =
      Matrix.diagonal (fun s => ∏ j, v (powersetCard.ofFinEmbEquiv.symm s j)) := by
  classical
  ext s t
  rw [compound_entry]
  by_cases hst : s = t
  · subst t
    rw [Matrix.diagonal_apply_eq]
    have hdiag :
        (Matrix.diagonal v).submatrix (powersetCard.ofFinEmbEquiv.symm s)
          (powersetCard.ofFinEmbEquiv.symm s) =
        Matrix.diagonal (fun j => v (powersetCard.ofFinEmbEquiv.symm s j)) := by
      ext i j
      simp [Matrix.diagonal_apply, (powersetCard.ofFinEmbEquiv.symm s).injective.eq_iff]
    rw [hdiag, Matrix.det_diagonal]
  · rw [Matrix.diagonal_apply_ne _ hst]
    obtain ⟨i, his, hit⟩ := (powersetCard.exists_mem_notMem_iff_ne s t).mp hst
    obtain ⟨j, rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr his
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro l
    simp only [Matrix.submatrix_apply]
    apply Matrix.diagonal_apply_ne
    intro h
    apply hit
    rw [h]
    exact (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨l, rfl⟩

theorem compound_mem_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    compound k U ∈ unitary (Matrix (powersetCard n k) (powersetCard n k) ℂ) := by
  rw [Unitary.mem_iff] at hU ⊢
  change (compound k U)ᴴ * compound k U = 1 ∧
    compound k U * (compound k U)ᴴ = 1
  rw [← compound_conjTranspose, ← map_mul, ← map_mul]
  change Uᴴ * U = 1 ∧ U * Uᴴ = 1 at hU
  rw [hU.1, hU.2, map_one]
  exact ⟨rfl, rfl⟩


private def diagonalStarAlgHom (n : Type*) [Fintype n] [DecidableEq n] :
    (n → ℂ) →⋆ₐ[ℝ] Matrix n n ℂ :=
  { Matrix.diagonalAlgHom ℝ (n := n) (α := ℂ) with
    map_star' := by
      intro a
      change Matrix.diagonal (star a) = (Matrix.diagonal a)ᴴ
      simp [Matrix.diagonal_conjTranspose] }

private theorem cfc_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i => (v i : ℂ)) = Matrix.diagonal fun i => (f (v i) : ℂ) := by
  classical
  rcases isEmpty_or_nonempty n with h | h
  · exact Subsingleton.elim _ _
  let : ContinuousFunctionalCalculus ℂ (n → ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  let : ContinuousFunctionalCalculus ℝ (n → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let z : n → ℂ := fun i => algebraMap ℝ ℂ (v i)
  let D := diagonalStarAlgHom n
  have hz : ∀ i, IsSelfAdjoint (z i) := by intro i; simp [z, IsSelfAdjoint]
  have hz' : IsSelfAdjoint z := by
    ext i
    exact hz i
  have hfinite : (⋃ i, spectrum ℝ (z i)).Finite := by
    apply Set.finite_iUnion
    intro i
    change (spectrum ℝ (algebraMap ℝ ℂ (v i))).Finite
    rw [spectrum.scalar_eq]
    exact Set.finite_singleton _
  change cfc f (D z) = D (fun i => algebraMap ℝ ℂ (f (v i)))
  rw [← D.map_cfc f z (by rw [Pi.spectrum_eq]; exact hfinite.continuousOn f)
    (by change Continuous (Matrix.diagonal : (n → ℂ) → Matrix n n ℂ); fun_prop) hz' (hz'.map D)]
  rw [cfc_map_pi (S := ℝ) f z (hfinite.continuousOn f) hz' hz]
  apply congrArg D
  funext i
  change cfc f (algebraMap ℝ ℂ (v i)) = algebraMap ℝ ℂ (f (v i))
  exact cfc_algebraMap (v i) f


variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem cfc_unitary_conjugate (U : unitary (Matrix m m ℂ)) (A : Matrix m m ℂ)
    (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    cfc f ((U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)ᴴ) =
      (U : Matrix m m ℂ) * cfc f A * (U : Matrix m m ℂ)ᴴ := by
  let φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix m m ℂ :=
    (Unitary.conjStarAlgAut ℂ _ U).toStarAlgHom
  change cfc f (φ A) = φ (cfc f A)
  exact (φ.map_cfc f A (A.finite_real_spectrum.continuousOn f) (by
    change Continuous fun (X : Matrix m m ℂ) => (U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)ᴴ
    fun_prop) hA (hA.map φ)).symm

theorem compound_nonneg {A : Matrix n n ℂ} (hA : 0 ≤ A) :
    0 ≤ compound k A := by
  let W := CFC.sqrt A
  have hW : star W = W := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hAW : A = star W * W := by rw [hW]; exact (CFC.sqrt_mul_sqrt_self A hA).symm
  rw [hAW, map_mul]
  change 0 ≤ compound k Wᴴ * compound k W
  rw [compound_conjTranspose]
  exact star_mul_self_nonneg _

theorem compound_rpow {A : Matrix n n ℂ} (hA : 0 ≤ A) (r : ℝ) :
    compound k (A ^ r) = (compound k A) ^ r := by
  classical
  have hH := hA.isSelfAdjoint.isHermitian
  let U := hH.eigenvectorUnitary
  let evals := hH.eigenvalues
  let W := Matrix.diagonal (fun i => (evals i : ℂ))
  have hU : (U : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := U.prop
  have hAU : A = (U : Matrix n n ℂ) * W * (U : Matrix n n ℂ)ᴴ := hH.spectral_theorem
  have heval (i : n) : 0 ≤ evals i := hA.posSemidef.eigenvalues_nonneg i
  have hWA : IsSelfAdjoint W := by
    change Wᴴ = W
    simp [W, Matrix.diagonal_conjTranspose]
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real (compound_nonneg hA)]
  conv_lhs => rw [hAU, cfc_unitary_conjugate U W hWA, map_mul, map_mul,
    compound_conjTranspose, show W = Matrix.diagonal (fun i => (evals i : ℂ)) by rfl,
    cfc_diagonal_real, compound_diagonal]
  conv_rhs => rw [hAU, map_mul, map_mul, compound_conjTranspose,
    show W = Matrix.diagonal (fun i => (evals i : ℂ)) by rfl, compound_diagonal]
  let V : unitary (Matrix (powersetCard n k) (powersetCard n k) ℂ) :=
    ⟨compound k (U : Matrix n n ℂ), compound_mem_unitary hU⟩
  let μ : powersetCard n k → ℝ := fun s => ∏ j, evals (powersetCard.ofFinEmbEquiv.symm s j)
  have hμ : (fun s => ∏ j, (evals (powersetCard.ofFinEmbEquiv.symm s j) : ℂ)) =
      (fun s => (μ s : ℂ)) := by ext s; simp [μ, Complex.ofReal_prod]
  rw [hμ]
  change _ = cfc (fun x : ℝ => x ^ r)
    ((V : Matrix (powersetCard n k) (powersetCard n k) ℂ) *
      Matrix.diagonal (fun s => (μ s : ℂ)) * (V : Matrix _ _ ℂ)ᴴ)
  have hμH : IsSelfAdjoint (Matrix.diagonal fun s => (μ s : ℂ)) := by
    change (Matrix.diagonal fun s => (μ s : ℂ))ᴴ = _
    simp [Matrix.diagonal_conjTranspose]
  rw [cfc_unitary_conjugate V _ hμH, cfc_diagonal_real μ (fun x : ℝ => x ^ r)]
  have hprod :
      (fun s : powersetCard n k => ∏ j, ((evals (powersetCard.ofFinEmbEquiv.symm s j) ^ r : ℝ) : ℂ)) =
        (fun s => ((μ s ^ r : ℝ) : ℂ)) := by
    funext s
    rw [← Complex.ofReal_prod]
    congr 1
    exact Real.finsetProd_rpow Finset.univ _ (fun _ _ => heval _) r
  rw [hprod]


theorem compound_abs (A : Matrix n n ℂ) :
    compound k (CFC.abs A) = CFC.abs (compound k A) := by
  change compound k (CFC.sqrt (Aᴴ * A)) = CFC.sqrt ((compound k A)ᴴ * compound k A)
  have hA : 0 ≤ Aᴴ * A := star_mul_self_nonneg A
  rw [CFC.sqrt_eq_rpow, compound_rpow hA, map_mul,
    compound_conjTranspose, CFC.sqrt_eq_rpow]

private theorem compound_diagonal_finset (v : n → ℂ) :
    compound k (Matrix.diagonal v) =
      Matrix.diagonal (fun s : powersetCard n k => ∏ i ∈ s.val, v i) := by
  rw [compound_diagonal]
  apply congrArg Matrix.diagonal
  funext s
  rw [← Finset.map_orderEmbOfFin_univ s.val s.prop, Finset.prod_map]
  rw [powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

private theorem self_le_orderEmbedding {a b : ℕ} (e : Fin a ↪o Fin b) (i : Fin a) :
    i.val ≤ (e i).val := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < a := by omega
    have hz : (⟨i, hi'⟩ : Fin a) < ⟨i+1, hi⟩ := Nat.lt_succ_self i
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hi') (e.strictMono hz))

private theorem prod_subset_le_prefix {b : ℕ} (v : Fin b → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hm : Antitone v) {a : ℕ} (hab : a ≤ b) (s : Finset (Fin b)) (hs : s.card = a) :
    (∏ i ∈ s, v i) ≤ ∏ i : Fin a, v (Fin.castLE hab i) := by
  rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.prod_map]
  exact Finset.prod_le_prod₀ (fun _ _ => hv _) (fun i _ =>
    hm (show Fin.castLE hab i ≤ s.orderEmbOfFin hs i from self_le_orderEmbedding _ i))

theorem norm_compound_nonneg (A : Matrix n n ℂ) (hA : 0 ≤ A) (hk : k ≤ Fintype.card n) :
    ‖compound k A‖ =
      ∏ i : Fin k, hA.isSelfAdjoint.isHermitian.eigenvalues₀ (Fin.castLE hk i) := by
  classical
  let herm := hA.isSelfAdjoint.isHermitian
  let U := herm.eigenvectorUnitary
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let vals := herm.eigenvalues₀
  have hv (i) : 0 ≤ vals i := by
    simpa [vals, e, Matrix.IsHermitian.eigenvalues] using hA.posSemidef.eigenvalues_nonneg (e i)
  let D := Matrix.diagonal (fun i => (vals (e.symm i) : ℂ))
  have hAU : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := herm.spectral_theorem
  let V : unitary (Matrix (powersetCard n k) (powersetCard n k) ℂ) :=
    ⟨compound k (U : Matrix n n ℂ), compound_mem_unitary U.prop⟩
  have hEq : compound k A = (V : Matrix _ _ ℂ) * compound k D * star (V : Matrix _ _ ℂ) := by
    rw [hAU, map_mul, map_mul, compound_conjTranspose]
    rfl
  have hn : ‖compound k A‖ = ‖compound k D‖ := by
    rw [hEq]
    change ‖((V : Matrix _ _ ℂ) * compound k D) * ((star V : unitary _) : Matrix _ _ ℂ)‖ = _
    simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [hn, show D = Matrix.diagonal
      (fun i => (vals (e.symm i) : ℂ)) by rfl, compound_diagonal_finset, Matrix.l2_opNorm_diagonal]
  let w : powersetCard n k → ℂ := fun s => ∏ i ∈ s.val, (vals (e.symm i) : ℂ)
  let p : ℝ := ∏ i : Fin k, vals (Fin.castLE hk i)
  change ‖w‖ = p
  have hp : 0 ≤ p := Finset.prod_nonneg fun _ _ => hv _
  have hnorm (s : powersetCard n k) :
      ‖w s‖ = ∏ i ∈ s.val.map e.symm.toEmbedding, vals i := by
    rw [Finset.prod_map]
    simp [w, norm_prod, Complex.norm_real, abs_of_nonneg (hv _)]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hp).2
    intro s
    rw [hnorm]
    apply prod_subset_le_prefix vals hv herm.eigenvalues₀_antitone hk
    simp
  · let top : Fin k ↪ n := (Fin.castLEEmb hk).trans e.toEmbedding
    let s : powersetCard n k := ⟨Finset.univ.map top, by simp⟩
    have hs : ‖w s‖ = p := by
      rw [hnorm]
      simp [s, top, p, Finset.map_map, Finset.prod_map]
    exact hs ▸ norm_le_pi_norm w s
