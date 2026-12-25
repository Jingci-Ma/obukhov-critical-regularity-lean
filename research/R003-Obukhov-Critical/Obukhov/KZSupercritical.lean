import Obukhov.AstraKZ
import Obukhov.Lyapunov

/-!
# Kiselev–Zlatoš 2005, Theorem 1.2: global well-posedness in `H^s`, `s > α`

A. Kiselev, A. Zlatoš, *On discrete models of the Euler equation*, IMRN 2005
(arXiv:math/0507129), Theorem 1.2: for the inviscid Obukhov model (their eq. (1.3)), every
datum in `H^s` with `s` above the critical exponent gives a solution that is regular for all
times.

Conventions (as in `Obukhov/Rescale.lean` and `Obukhov/KZ.lean`):
* KZ05's `u_j` is `-X_j` here (KZ shell `j` = Lean index `j`, shell `j+1` in the
  numbering from 1 used in `Rescale.lean`); KZ05's `λ` is our `ρ = λ^α`.
* KZ05's `H^s` norm `Σ λ^{2sj} u_j²`, critical at `s = 1`, is `Σ ρ^{2σ(k+1)} X_k²` here with
  `σ` = KZ05's `s` (the factor `ρ^{2σ}` does not change the space). In the exponents of
  Cheskidov–Dai–Palasek, `σ = s/α`, so `σ > 1` is `s > α`.
* `KZSolHs ρ σ T X` is KZ05's notion of solution in `H^s`: `X ∈ C([0,T]; H^s)` (through the
  isometry `X_k ↦ ρ^{σ(k+1)} X_k` onto `ℓ²`) and every coordinate satisfies the Obukhov
  equation. For `σ = 1` it is `KZSol`.

Proof. KZ05 Prop. 2.1 gives local well-posedness in `H^s` together with the estimate
`d/dt ‖u‖²_{H^s} ≤ C (sup_j λ^j |u_j|) ‖u‖²_{H^s}`, so the `H^s` norm stays finite as long as
`sup_j λ^j |u_j|` stays integrable. KZ05 §§3–5 then show by a separate argument that this
supremum cannot blow up. Here the `H^s` estimate is proved in the rescaled variables
(`hs_energy_le`, `hs_weighted_bound`) and the supremum is bounded by the critical norm, which
stays bounded on every `[0,T]` by the critical theorem `Obukhov.Astra.KZ_critical`
(this replaces KZ05 §§3–5). Uniqueness in `C([0,T]; H^s)` follows from uniqueness in the
larger space `C([0,T]; H^α)`.

Main results:
* `hs_energy_le`: for a bounded nondecreasing weight `0 ≤ β ≤ 1`,
  `Σ β_k Z_k(t)² ≤ e^{2(1+μ)Bt} Σ β_k Z_k(0)²` while `‖Z‖ ≤ B` (KZ05 Prop. 2.1 estimate).
* `hs_weighted_bound`: the same for any nonnegative nondecreasing weight, with summability.
* `hs_persist`: an `ℓ²` solution on `[0,T]` with `Σ q^{2(k+1)} Z_k(0)² < ∞` (`q ≥ 1`) stays in
  that weighted space, continuously in time.
* `KZ_supercritical`: KZ05 Theorem 1.2 in KZ05's variables and space.
* `obukhov_Hs_global`: the same with `ρ = λ^α` and the `H^s` weight `λ^{2s(k+1)}`, `s > α`.
-/

open Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Obukhov

/-! ### The `H^s` energy estimate (KZ05 Prop. 2.1) for bounded weights -/

/-- **Weighted energy estimate.** Let `Z` solve `Z' = F_μ Z` on `[0,T]` with `‖Z(t)‖ ≤ B`, and
let `β` be nondecreasing with values in `[0,1]`. Then
`Σ β_k Z_k(t)² ≤ (Σ β_k Z_k(0)²) e^{2(1+μ)Bt}`. -/
theorem hs_energy_le {μ T B : ℝ} (hμ0 : 0 ≤ μ) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hB : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ B)
    (β : ℕ → ℝ) (hβ0 : ∀ k, 0 ≤ β k) (hβ1 : ∀ k, β k ≤ 1) (hβm : ∀ k, β k ≤ β (k + 1)) :
    ∀ t ∈ Icc 0 T, ∑' k, β k * Z t k ^ 2
      ≤ (∑' k, β k * Z 0 k ^ 2) * Real.exp (2 * (1 + μ) * B * t) := by
  have hβ : ∀ k, |β k| ≤ 1 := fun k => abs_le.2 ⟨by linarith [hβ0 k], hβ1 k⟩
  set D := wmul β hβ with hD
  have hE : ∀ z : L2, ⟪D z, z⟫_ℝ = ∑' k, β k * z k ^ 2 := by
    intro z
    rw [hD, inner_wmul]
    congr 1; funext k; ring
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  -- the key inequality `2⟪β z, F z⟫ ≤ 2(1+μ)B ⟪β z, z⟫`
  have key : ∀ z : L2, ‖z‖ ≤ B →
      2 * ⟪D z, F μ z⟫_ℝ ≤ 2 * (1 + μ) * B * ⟪D z, z⟫_ℝ := by
    intro z hz
    have hB0 : 0 ≤ B := (norm_nonneg z).trans hz
    rw [hD, inner_wmul_F, ← hD, hE]
    have hs : Summable (fun k => β k * z k ^ 2) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hβ0 k) (sq_nonneg _))
        (fun k => mul_le_of_le_one_left (sq_nonneg _) (hβ1 k)) (summable_sq z)
    have hs1 : Summable (fun k => β (k + 1) * z (k + 1) ^ 2) :=
      (summable_nat_add_iff 1).2 hs
    have hL : Summable (fun k => (μ * β k - β (k + 1)) * (z k * z (k + 1) ^ 2)) := by
      refine Summable.of_norm_bounded ((summable_sq_succ z).mul_left ((1 + μ) * ‖z‖))
        (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (z (k + 1)))]
      have h1 : |μ * β k - β (k + 1)| ≤ 1 + μ := by
        have a1 := mul_nonneg hμ0 (hβ0 k)
        have a2 : μ * β k ≤ μ := mul_le_of_le_one_right hμ0 (hβ1 k)
        have a3 := hβ0 (k + 1)
        have a4 := hβ1 (k + 1)
        rw [abs_le]
        constructor <;> linarith
      have h2 := abs_apply_le z k
      have h3 : |μ * β k - β (k + 1)| * |z k| ≤ (1 + μ) * ‖z‖ :=
        mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      calc |μ * β k - β (k + 1)| * (|z k| * z (k + 1) ^ 2)
          = (|μ * β k - β (k + 1)| * |z k|) * z (k + 1) ^ 2 := by ring
        _ ≤ ((1 + μ) * ‖z‖) * z (k + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have hterm : ∀ k, (μ * β k - β (k + 1)) * (z k * z (k + 1) ^ 2)
        ≤ (1 + μ) * B * (β (k + 1) * z (k + 1) ^ 2) := by
      intro k
      have hc : |μ * β k - β (k + 1)| ≤ (1 + μ) * β (k + 1) := by
        have a1 := mul_nonneg hμ0 (hβ0 k)
        have a2 := mul_nonneg hμ0 (hβ0 (k + 1))
        have a3 : μ * β k ≤ μ * β (k + 1) := mul_le_mul_of_nonneg_left (hβm k) hμ0
        have a4 := hβ0 (k + 1)
        rw [abs_le]
        constructor <;> linarith
      have hzk : |z k| ≤ B := (abs_apply_le z k).trans hz
      have h1 : (μ * β k - β (k + 1)) * z k ≤ (1 + μ) * β (k + 1) * B := by
        calc (μ * β k - β (k + 1)) * z k ≤ |(μ * β k - β (k + 1)) * z k| := le_abs_self _
          _ = |μ * β k - β (k + 1)| * |z k| := abs_mul _ _
          _ ≤ ((1 + μ) * β (k + 1)) * B :=
            mul_le_mul hc hzk (abs_nonneg _) (mul_nonneg (by linarith) (hβ0 (k + 1)))
      calc (μ * β k - β (k + 1)) * (z k * z (k + 1) ^ 2)
          = ((μ * β k - β (k + 1)) * z k) * z (k + 1) ^ 2 := by ring
        _ ≤ ((1 + μ) * β (k + 1) * B) * z (k + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (1 + μ) * B * (β (k + 1) * z (k + 1) ^ 2) := by ring
    have hsum := Summable.tsum_le_tsum hterm hL (hs1.mul_left ((1 + μ) * B))
    rw [tsum_mul_left] at hsum
    have hshift : ∑' k, β (k + 1) * z (k + 1) ^ 2 ≤ ∑' k, β k * z k ^ 2 := by
      rw [hs.tsum_eq_zero_add]
      have := mul_nonneg (hβ0 0) (sq_nonneg (z 0))
      linarith
    have hc0 : 0 ≤ (1 + μ) * B := mul_nonneg (by linarith) hB0
    have h5 := mul_le_mul_of_nonneg_left hshift hc0
    linarith
  have h := le_mul_exp (y := fun t => ⟪D (Z t), Z t⟫_ℝ)
    (y' := fun t => 2 * ⟪D (Z t), F μ (Z t)⟫_ℝ) (T := T) (c := 2 * (1 + μ) * B)
    ((D.continuous.comp_continuousOn hZc).inner hZc)
    (fun t ht => by
      have h1 := hZ t (Ico_subset_Icc_self ht)
      have hDZ : HasDerivWithinAt (fun s => D (Z s)) (D (F μ (Z t))) (Icc 0 T) t := by
        have := D.hasFDerivAt.comp_hasDerivWithinAt t h1
        simpa [Function.comp_def] using this
      have h2 := hDZ.inner ℝ h1
      have e : ⟪D (Z t), F μ (Z t)⟫_ℝ + ⟪D (F μ (Z t)), Z t⟫_ℝ
          = 2 * ⟪D (Z t), F μ (Z t)⟫_ℝ := by
        rw [hD, inner_wmul_symm β _ (F μ (Z t)) (Z t)]; ring
      rw [e] at h2
      exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => key (Z t) (hB t (Ico_subset_Icc_self ht)))
  intro t ht
  have h' := h t ht
  simp only [hE] at h'
  exact h'

/-! ### Unbounded weights -/

/-- **Weighted energy estimate for unbounded weights.** If `w ≥ 0` is nondecreasing and
`Σ w_k Z_k(0)² < ∞`, then along a solution on `[0,T]` with `‖Z(t)‖ ≤ B` the weighted sum stays
finite and `Σ w_k Z_k(t)² ≤ (Σ w_k Z_k(0)²) e^{2(1+μ)Bt}`. -/
theorem hs_weighted_bound {μ T B : ℝ} (hμ0 : 0 ≤ μ) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hB : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ B)
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hwm : ∀ k, w k ≤ w (k + 1))
    (h0 : Summable (fun k => w k * Z 0 k ^ 2)) :
    ∀ t ∈ Icc 0 T, Summable (fun k => w k * Z t k ^ 2) ∧
      ∑' k, w k * Z t k ^ 2 ≤ (∑' k, w k * Z 0 k ^ 2) * Real.exp (2 * (1 + μ) * B * t) := by
  intro t ht
  set E := Real.exp (2 * (1 + μ) * B * t) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hfin : ∀ S : Finset ℕ, ∑ k ∈ S, w k * Z t k ^ 2 ≤ (∑' k, w k * Z 0 k ^ 2) * E := by
    intro S
    set M := 1 + ∑ k ∈ S, w k with hMdef
    have hM0 : 0 < M := by
      have := Finset.sum_nonneg (fun k (_ : k ∈ S) => hw0 k)
      linarith
    have hwM : ∀ k ∈ S, w k ≤ M := by
      intro k hk
      have := Finset.single_le_sum (fun j (_ : j ∈ S) => hw0 j) hk
      linarith
    set β : ℕ → ℝ := fun k => min (w k) M / M with hβdef
    have hβ0 : ∀ k, 0 ≤ β k := fun k => div_nonneg (le_min (hw0 k) hM0.le) hM0.le
    have hβ1 : ∀ k, β k ≤ 1 := fun k => by
      show min (w k) M / M ≤ 1
      rw [div_le_one hM0]; exact min_le_right _ _
    have hβm : ∀ k, β k ≤ β (k + 1) := fun k =>
      div_le_div_of_nonneg_right (min_le_min_right M (hwm k)) hM0.le
    have hsβ : ∀ s ∈ Icc 0 T, Summable (fun k => β k * Z s k ^ 2) := by
      intro s _
      exact Summable.of_nonneg_of_le (fun k => mul_nonneg (hβ0 k) (sq_nonneg _))
        (fun k => mul_le_of_le_one_left (sq_nonneg _) (hβ1 k)) (summable_sq (Z s))
    have h1 : ∑ k ∈ S, w k * Z t k ^ 2 = M * ∑ k ∈ S, β k * Z t k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      show w k * Z t k ^ 2 = M * (min (w k) M / M * Z t k ^ 2)
      rw [min_eq_left (hwM k hk),
        show M * (w k / M * Z t k ^ 2) = w k * Z t k ^ 2 * (M / M) by ring,
        div_self hM0.ne', mul_one]
    have h2 : ∑ k ∈ S, β k * Z t k ^ 2 ≤ ∑' k, β k * Z t k ^ 2 :=
      (hsβ t ht).sum_le_tsum S (fun k _ => mul_nonneg (hβ0 k) (sq_nonneg _))
    have h3 := hs_energy_le hμ0 hZ hB β hβ0 hβ1 hβm t ht
    have h4 : M * ∑' k, β k * Z 0 k ^ 2 ≤ ∑' k, w k * Z 0 k ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k => ?_)
        ((hsβ 0 ⟨le_rfl, ht.1.trans ht.2⟩).mul_left M) h0
      have e : M * (β k * Z 0 k ^ 2) = min (w k) M * Z 0 k ^ 2 := by
        show M * (min (w k) M / M * Z 0 k ^ 2) = _
        rw [show M * (min (w k) M / M * Z 0 k ^ 2) = min (w k) M * Z 0 k ^ 2 * (M / M) by ring,
          div_self hM0.ne', mul_one]
      rw [e]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    rw [h1]
    calc M * ∑ k ∈ S, β k * Z t k ^ 2 ≤ M * ∑' k, β k * Z t k ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hM0.le
      _ ≤ M * ((∑' k, β k * Z 0 k ^ 2) * E) := mul_le_mul_of_nonneg_left h3 hM0.le
      _ = (M * ∑' k, β k * Z 0 k ^ 2) * E := by ring
      _ ≤ (∑' k, w k * Z 0 k ^ 2) * E := mul_le_mul_of_nonneg_right h4 hE0
  have hsum : Summable (fun k => w k * Z t k ^ 2) :=
    summable_of_sum_le (fun k => mul_nonneg (hw0 k) (sq_nonneg _)) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-! ### Persistence of `H^s` regularity, continuously in time -/

/-- **Persistence of weighted regularity.** Let `Z` solve `Z' = F_μ Z` on `[0,T]` in `ℓ²` and let
`q ≥ 1` with `Σ q^{2(k+1)} Z_k(0)² < ∞`. Then `t ↦ (q^{k+1} Z_k(t))_k` is a continuous curve in
`ℓ²` on `[0,T]`. -/
theorem hs_persist {μ T q : ℝ} (hμ0 : 0 ≤ μ) (hq : 1 ≤ q) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (h0 : Summable (fun k => (q ^ (k + 1)) ^ 2 * Z 0 k ^ 2)) :
    ∃ W : ℝ → L2, ContinuousOn W (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ k, W t k = q ^ (k + 1) * Z t k := by
  have hq0 : 0 < q := by linarith
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  set B := max B' 0 with hBdef
  have hB : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ B := fun t ht => (hB' t ht).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  set c := 2 * (1 + μ) * B with hcdef
  have hc0 : 0 ≤ c := by positivity
  set K := Real.exp (c * T) with hKdef
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hEK : ∀ t ∈ Icc 0 T, Real.exp (c * t) ≤ K := fun t ht =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hc0)
  -- the full weight and the tail weights
  set w : ℕ → ℝ := fun k => (q ^ (k + 1)) ^ 2 with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k => sq_nonneg _
  have hwm : ∀ k, w k ≤ w (k + 1) := fun k =>
    pow_le_pow_left₀ (pow_nonneg hq0.le _) (pow_le_pow_right₀ hq (Nat.le_succ _)) 2
  set tw : ℕ → ℕ → ℝ := fun N k => if N ≤ k then w k else 0 with htwdef
  have htw0 : ∀ N k, 0 ≤ tw N k := fun N k => by
    simp only [htwdef]; split_ifs <;> simp [hw0 k]
  have htwm : ∀ N k, tw N k ≤ tw N (k + 1) := by
    intro N k
    simp only [htwdef]
    split_ifs with h1 h2 h2
    · exact hwm k
    · omega
    · exact hw0 _
    · exact le_rfl
  have htw0' : ∀ N, Summable (fun k => tw N k * Z 0 k ^ 2) := fun N =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (htw0 N k) (sq_nonneg _))
      (fun k => by
        simp only [htwdef]
        split_ifs
        · exact le_rfl
        · simpa using mul_nonneg (hw0 k) (sq_nonneg (Z 0 k))) h0
  -- membership of the weighted curve
  have hfull := hs_weighted_bound hμ0 hZ hB w hw0 hwm h0
  have hmem : ∀ t ∈ Icc 0 T, Memℓp (fun k => q ^ (k + 1) * Z t k) 2 := by
    intro t ht
    rw [memℓp_two_iff]
    simpa [hwdef, mul_pow] using (hfull t ht).1
  classical
  set W : ℝ → L2 := fun t =>
    if h : Memℓp (fun k => q ^ (k + 1) * Z t k) 2 then ⟨_, h⟩ else 0 with hWdef
  have hWk : ∀ t ∈ Icc 0 T, ∀ k, W t k = q ^ (k + 1) * Z t k := by
    intro t ht k
    simp only [hWdef, dif_pos (hmem t ht)]
  -- truncations: multiplication by a bounded weight, hence continuous
  set βN : ℕ → ℕ → ℝ := fun N k => if k < N then q ^ (k + 1) / q ^ N else 0 with hβNdef
  have hβN : ∀ N k, |βN N k| ≤ 1 := by
    intro N k
    simp only [hβNdef]
    split_ifs with hk
    · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact pow_le_pow_right₀ hq hk
    · simp
  set V : ℕ → ℝ → L2 := fun N t => q ^ N • wmul (βN N) (hβN N) (Z t) with hVdef
  have hVc : ∀ N, ContinuousOn (V N) (Icc 0 T) := fun N =>
    ((wmul (βN N) (hβN N)).continuous.comp_continuousOn hZc).const_smul _
  have hVk : ∀ N t k, V N t k = if k < N then q ^ (k + 1) * Z t k else 0 := by
    intro N t k
    simp only [hVdef, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, wmul_apply, hβNdef]
    split_ifs
    · rw [show q ^ N * (q ^ (k + 1) / q ^ N * Z t k) = q ^ (k + 1) * Z t k * (q ^ N / q ^ N) by ring,
        div_self (pow_pos hq0 N).ne', mul_one]
    · simp
  -- the distance to the truncation is a tail of the weighted energy
  have hdist : ∀ N, ∀ t ∈ Icc 0 T, dist (W t) (V N t) ^ 2 ≤ (∑' k, tw N k * Z 0 k ^ 2) * K := by
    intro N t ht
    rw [dist_eq_norm, norm_sq_eq_tsum]
    have e : ∀ k, (W t - V N t) k ^ 2 = tw N k * Z t k ^ 2 := by
      intro k
      rw [lp.coeFn_sub, Pi.sub_apply, hWk t ht, hVk]
      simp only [htwdef, hwdef]
      split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | ring
    simp only [e]
    obtain ⟨_, hbd⟩ := hs_weighted_bound hμ0 hZ hB (tw N) (htw0 N) (htwm N) (htw0' N) t ht
    exact hbd.trans (mul_le_mul_of_nonneg_left (hEK t ht)
      (tsum_nonneg fun k => mul_nonneg (htw0 N k) (sq_nonneg _)))
  -- the tails of the datum tend to zero
  have htail : Tendsto (fun N => ∑' k, tw N k * Z 0 k ^ 2) atTop (𝓝 0) := by
    have e : ∀ N, ∑' k, tw N k * Z 0 k ^ 2 = ∑' k, w (k + N) * Z 0 (k + N) ^ 2 := by
      intro N
      have hsplit := (htw0' N).sum_add_tsum_nat_add N
      have hz : ∑ i ∈ Finset.range N, tw N i * Z 0 i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : ¬ N ≤ i := by simp at hi; omega
          simp [htwdef, this]
      rw [hz, zero_add] at hsplit
      rw [← hsplit]
      congr 1; funext k
      simp [htwdef]
    simp only [e]
    exact tendsto_sum_nat_add (fun k => w k * Z 0 k ^ 2)
  have hunif : TendstoUniformlyOn V W atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun N => (∑' k, tw N k * Z 0 k ^ 2) * K) atTop (𝓝 0) := by
      simpa using htail.mul_const K
    have hev := (tendsto_order.1 hlim).2 (ε ^ 2) (by positivity)
    filter_upwards [hev] with N hN t ht
    have h2 := (hdist N t ht).trans_lt hN
    by_contra hcon
    push_neg at hcon
    have h3 : ε ^ 2 ≤ dist (W t) (V N t) ^ 2 := pow_le_pow_left₀ hε.le hcon 2
    linarith
  exact ⟨W, hunif.continuousOn (Eventually.of_forall hVc), hWk⟩

/-! ### KZ05's notion of solution in `H^s` -/

/-- `X` is a solution on `[0,T]` in the sense of Kiselev–Zlatoš in `H^s`, `s = σ` in KZ05's
normalization: `X ∈ C([0,T]; H^σ)` (through the isometry `X_k ↦ ρ^{σ(k+1)} X_k` onto `ℓ²`) and
every coordinate satisfies the Obukhov equation. -/
def KZSolHs (ρ σ T : ℝ) (X : ℝ → ℕ → ℝ) : Prop :=
  (∃ W : ℝ → L2, ContinuousOn W (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ k : ℕ, X t k = W t k / ρ ^ (σ * ((k : ℝ) + 1))) ∧
  ∀ k, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => X s k) (Xrhs ρ (X t) k) (Icc 0 T) t

/-- The `H^σ` weight factors through the critical one: `ρ^{σ(k+1)} = (ρ^{σ-1})^{k+1} ρ^{k+1}`. -/
lemma hs_weight_split {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ) (k : ℕ) :
    ρ ^ (σ * ((k : ℝ) + 1)) = (ρ ^ (σ - 1)) ^ (k + 1) * ρ ^ (k + 1) := by
  have e1 : σ * ((k : ℝ) + 1) = (σ - 1) * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1, Real.rpow_add hρ, Real.rpow_mul hρ.le, Real.rpow_natCast, Real.rpow_natCast]

/-- The `H^σ` space of a datum, `σ ≥ 1`, is contained in the critical space. -/
lemma hs_summable_crit {ρ σ : ℝ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {X0 : ℕ → ℝ}
    (hX0 : Summable (fun k : ℕ => (ρ ^ (σ * ((k : ℝ) + 1))) ^ 2 * X0 k ^ 2)) :
    Summable (fun k => (ρ ^ (k + 1)) ^ 2 * X0 k ^ 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hq : 1 ≤ ρ ^ (σ - 1) := Real.one_le_rpow hρ (by linarith)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hX0
  rw [hs_weight_split hρ0]
  have h1 : 1 ≤ (ρ ^ (σ - 1)) ^ (k + 1) := one_le_pow₀ hq
  have h2 : ρ ^ (k + 1) ≤ (ρ ^ (σ - 1)) ^ (k + 1) * ρ ^ (k + 1) :=
    le_mul_of_one_le_left (pow_pos hρ0 (k + 1)).le h1
  have h3 := pow_le_pow_left₀ (pow_pos hρ0 (k + 1)).le h2 2
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-- A solution in `H^σ`, `σ ≥ 1`, is a solution in the critical space `H^α`. -/
lemma KZSolHs.toKZSol {ρ σ T : ℝ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {X : ℝ → ℕ → ℝ}
    (h : KZSolHs ρ σ T X) : KZSol ρ T X := by
  obtain ⟨⟨W, hWc, hXW⟩, hXd⟩ := h
  have hρ0 : 0 < ρ := by linarith
  have hq : 1 ≤ ρ ^ (σ - 1) := Real.one_le_rpow hρ (by linarith)
  have hq0 : 0 < ρ ^ (σ - 1) := by linarith
  set β : ℕ → ℝ := fun k => 1 / (ρ ^ (σ - 1)) ^ (k + 1) with hβdef
  have hβ : ∀ k, |β k| ≤ 1 := fun k => by
    show |1 / (ρ ^ (σ - 1)) ^ (k + 1)| ≤ 1
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact one_le_pow₀ hq
  refine ⟨⟨fun t => wmul β hβ (W t),
    (wmul β hβ).continuous.comp_continuousOn hWc, fun t ht k => ?_⟩, hXd⟩
  rw [hXW t ht k, wmul_apply, hs_weight_split hρ0]
  simp only [hβdef]
  ring

/-! ### KZ05 Theorem 1.2 -/

/-- **Kiselev–Zlatoš 2005, Theorem 1.2.** Let `ρ > 1` (KZ05's `λ`) and `σ > 1` (KZ05's `s`; the
critical exponent is `1`). For every datum `X0 ∈ H^σ`, i.e. `Σ ρ^{2σ(k+1)} X0_k² < ∞`, there is
`X` with `X 0 = X0` that is a Kiselev–Zlatoš solution in `C([0,T]; H^σ)` on every `[0,T]`, and
any other such global solution with the same datum coincides with it for all `t ≥ 0`. -/
theorem KZ_supercritical {ρ σ : ℝ} (hρ : 1 < ρ) (hσ : 1 < σ) (X0 : ℕ → ℝ)
    (hX0 : Summable (fun k : ℕ => (ρ ^ (σ * ((k : ℝ) + 1))) ^ 2 * X0 k ^ 2)) :
    ∃ X : ℝ → ℕ → ℝ, X 0 = X0 ∧ (∀ T, 0 ≤ T → KZSolHs ρ σ T X) ∧
      ∀ Y : ℝ → ℕ → ℝ, Y 0 = X0 → (∀ T, 0 ≤ T → KZSolHs ρ σ T Y) → ∀ t, 0 ≤ t → Y t = X t := by
  have hρ0 : 0 < ρ := by linarith
  have hρk : ∀ n : ℕ, 0 < ρ ^ n := fun n => pow_pos hρ0 n
  obtain ⟨X, hX0', hXsol, huniq⟩ :=
    Astra.KZ_critical hρ X0 (hs_summable_crit hρ.le hσ.le hX0)
  refine ⟨X, hX0', fun T hT => ?_, fun Y hY0 hYsol t ht =>
    huniq Y hY0 (fun T hT => (hYsol T hT).toKZSol hρ.le hσ.le) t ht⟩
  refine ⟨?_, (hXsol T hT).2⟩
  obtain ⟨Z, hXZ, hZ⟩ := (kz_iff hρ.le hT X).1 (hXsol T hT)
  have hq : 1 ≤ ρ ^ (σ - 1) := Real.one_le_rpow hρ.le (by linarith)
  have hq0 : 0 < ρ ^ (σ - 1) := by linarith
  have hZ0 : ∀ k, Z 0 k = ρ ^ (k + 1) * X0 k := by
    intro k
    have h := hXZ 0 ⟨le_rfl, hT⟩ k
    rw [hX0'] at h
    rw [h]; field_simp [(hρk (k + 1)).ne']
  have h0 : Summable (fun k => ((ρ ^ (σ - 1)) ^ (k + 1)) ^ 2 * Z 0 k ^ 2) := by
    refine hX0.congr fun k => ?_
    rw [hZ0, hs_weight_split hρ0]
    ring
  obtain ⟨W, hWc, hWk⟩ := hs_persist (by positivity) hq hZ h0
  refine ⟨W, hWc, fun t ht k => ?_⟩
  rw [hXZ t ht k, hWk t ht k, hs_weight_split hρ0,
    mul_div_mul_left _ _ (pow_pos hq0 (k + 1)).ne']

/-- The `H^s` weight in the exponents of Cheskidov–Dai–Palasek: with `ρ = λ^α` and `σ = s/α`,
`ρ^{σ(k+1)} = λ^{s(k+1)}`. -/
lemma hs_weight_lam {lam α s : ℝ} (hl : 0 < lam) (hα : 0 < α) (k : ℕ) :
    (lam ^ α) ^ (s / α * ((k : ℝ) + 1)) = lam ^ (s * ((k : ℝ) + 1)) := by
  rw [← Real.rpow_mul hl.le]
  congr 1
  calc α * (s / α * ((k : ℝ) + 1)) = s * ((k : ℝ) + 1) * (α / α) := by ring
    _ = s * ((k : ℝ) + 1) := by rw [div_self hα.ne', mul_one]

/-- **KZ05 Theorem 1.2 for `s > α`.** For the Obukhov model with shells `N_k = λ^k`, `λ > 1`,
and exponent `α > 0` (so `ρ = λ^α`), every datum in `H^s` with `s > α`, i.e.
`Σ λ^{2s(k+1)} X0_k² < ∞`, has a global solution in `C([0,T]; H^s)` for every `T`, unique in
that class. -/
theorem obukhov_Hs_global {lam α s : ℝ} (hl : 1 < lam) (hα : 0 < α) (hs : α < s) (X0 : ℕ → ℝ)
    (hX0 : Summable (fun k : ℕ => (lam ^ (s * ((k : ℝ) + 1))) ^ 2 * X0 k ^ 2)) :
    ∃ X : ℝ → ℕ → ℝ, X 0 = X0 ∧ (∀ T, 0 ≤ T → KZSolHs (lam ^ α) (s / α) T X) ∧
      ∀ Y : ℝ → ℕ → ℝ, Y 0 = X0 → (∀ T, 0 ≤ T → KZSolHs (lam ^ α) (s / α) T Y) →
        ∀ t, 0 ≤ t → Y t = X t := by
  have hl0 : 0 < lam := by linarith
  have hρ : 1 < lam ^ α := Real.one_lt_rpow hl hα
  have hσ : 1 < s / α := by rw [one_lt_div hα]; exact hs
  refine KZ_supercritical hρ hσ X0 (hX0.congr fun k => ?_)
  rw [hs_weight_lam hl0 hα]

end Obukhov
