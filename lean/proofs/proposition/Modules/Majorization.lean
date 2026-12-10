import Mathlib

open Finset

/-- The log of one plus the exponential lies above its tangent at every real point. -/
private theorem log_one_add_exp_tangent (x y : ℝ) :
    (Real.exp x / (1 + Real.exp x)) * (y - x) ≤
      Real.log (1 + Real.exp y) - Real.log (1 + Real.exp x) := by
  let a := Real.exp x / (1 + Real.exp x)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by
    dsimp [a]
    exact (div_le_one (by positivity)).2 (by linarith)
  have he := convexOn_exp.2 (show (0 : ℝ) ∈ Set.univ by simp)
    (show y - x ∈ Set.univ by simp) (sub_nonneg.mpr ha') ha (show 1 - a + a = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at he
  have hpos : 0 < 1 + Real.exp x := by positivity
  have hratio :
      1 - a + a * Real.exp (y - x) = (1 + Real.exp y) / (1 + Real.exp x) := by
    dsimp [a]
    have hx := (Real.exp_pos x).ne'
    rw [Real.exp_sub]
    field_simp
    ring
  rw [hratio] at he
  have hl := Real.strictMonoOn_log.monotoneOn
    (show Real.exp (a * (y - x)) ∈ Set.Ioi 0 from Real.exp_pos _)
    (show (1 + Real.exp y) / (1 + Real.exp x) ∈ Set.Ioi 0 by exact div_pos (by positivity) hpos) he
  simpa only [a, Real.log_exp, Real.log_div (by positivity : (1 + Real.exp y) ≠ 0)
    hpos.ne'] using hl

private theorem exp_ratio_monotone :
    Monotone (fun x : ℝ => Real.exp x / (1 + Real.exp x)) := by
  intro x y hxy
  have hx : 0 < 1 + Real.exp x := by positivity
  have hy : 0 < 1 + Real.exp y := by positivity
  have he := Real.exp_le_exp.mpr hxy
  exact (div_le_div_iff₀ hx hy).2 (by nlinarith)

private theorem partial_sum_weighted_nonneg (d w : ℕ → ℝ) {n : ℕ}
    (hd : ∀ m ≤ n, 0 ≤ ∑ i ∈ range m, d i) (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ i ∈ range n, w i * d i := by
  have h (m : ℕ) (hm : m ≤ n) (c : ℝ) (hc : ∀ i < m, c ≤ w i) :
      c * (∑ i ∈ range m, d i) ≤ ∑ i ∈ range m, w i * d i := by
    induction m generalizing c with
    | zero => simp
    | succ m ih =>
      calc
        _ ≤ w m * (∑ i ∈ range (m + 1), d i) :=
          mul_le_mul_of_nonneg_right (hc m (Nat.lt_succ_self m)) (hd _ hm)
        _ ≤ _ := by
          rw [sum_range_succ, sum_range_succ, mul_add]
          exact add_le_add_left
            (ih (by omega) (w m) (fun i hi => hw hi.le)) _
  simpa using h n le_rfl 0 (fun i _ => hw₀ i)

/-- Prefix-sum comparison of sorted data gives a comparison for the log of one plus the
exponential. The second sequence only needs to dominate every prefix of the first. -/
theorem sum_log_one_add_exp_mono (x y : ℕ → ℝ) {n : ℕ}
    (hx : Antitone x)
    (hprefix : ∀ m ≤ n, (∑ i ∈ range m, x i) ≤ ∑ i ∈ range m, y i) :
    (∑ i ∈ range n, Real.log (1 + Real.exp (x i))) ≤
      ∑ i ∈ range n, Real.log (1 + Real.exp (y i)) := by
  let d := fun i : ℕ => y i - x i
  let w := fun i : ℕ => Real.exp (x i) / (1 + Real.exp (x i))
  have hd (m : ℕ) (hm : m ≤ n) : 0 ≤ ∑ i ∈ range m, d i := by
    dsimp [d]
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (hprefix m hm)
  have h1 := partial_sum_weighted_nonneg d w hd (exp_ratio_monotone.comp_antitone hx)
    (by intro i; dsimp [w]; positivity)
  have h2 := Finset.sum_le_sum (s := range n) fun i _ =>
    log_one_add_exp_tangent (x i) (y i)
  rw [sum_sub_distrib] at h2
  linarith [h1.trans h2]


theorem prod_one_add_mono_of_prod_prefix {n : ℕ} (hn : 0 < n) (v w : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hvₘ : Antitone v)
    (hprefix : ∀ (m : ℕ) (hm : m ≤ n),
      (∏ i : Fin m, v (Fin.castLE hm i)) ≤ ∏ i : Fin m, w (Fin.castLE hm i)) :
    (∏ i, (1 + v i)) ≤ ∏ i, (1 + w i) := by
  let idx (i : ℕ) : Fin n := ⟨min i (n - 1), by omega⟩
  let v' (i : ℕ) := v (idx i)
  let w' (i : ℕ) := w (idx i)
  have hidx {m : ℕ} (hm : m ≤ n) (i : Fin m) : idx i = Fin.castLE hm i := by
    apply Fin.ext
    change min (i : ℕ) (n - 1) = i
    omega
  have hmono : Antitone (fun i => Real.log (v' i)) := by
    intro i j hij
    exact Real.log_le_log (hv _) (hvₘ (show idx i ≤ idx j from min_le_min_right _ hij))
  have hpre (m : ℕ) (hm : m ≤ n) :
      (∑ i ∈ range m, Real.log (v' i)) ≤ ∑ i ∈ range m, Real.log (w' i) := by
    rw [← Real.log_prod (fun _ _ => (hv _).ne'), ← Real.log_prod (fun _ _ => (hw _).ne')]
    apply Real.log_le_log (Finset.prod_pos (fun _ _ => hv _))
    rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
    simpa only [v', w', hidx hm] using hprefix m hm
  have h := sum_log_one_add_exp_mono (fun i => Real.log (v' i))
    (fun i => Real.log (w' i)) hmono hpre
  have hvlog (i : ℕ) : Real.exp (Real.log (v' i)) = v' i := Real.exp_log (hv _)
  have hwlog (i : ℕ) : Real.exp (Real.log (w' i)) = w' i := Real.exp_log (hw _)
  simp only [hvlog, hwlog] at h
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
  simp only [v', w', hidx le_rfl, Fin.castLE_refl] at h
  rw [← Real.log_prod (fun i _ => (show 0 < 1 + v i by linarith [hv i]).ne'),
    ← Real.log_prod (fun i _ => (show 0 < 1 + w i by linarith [hw i]).ne')] at h
  exact (Real.log_le_log_iff
    (Finset.prod_pos fun i _ => by linarith [hv i])
    (Finset.prod_pos fun i _ => by linarith [hw i])).1 h
