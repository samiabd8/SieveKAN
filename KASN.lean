import Mathlib


/-!
# KASN: Lean 4 formalisation of the proofs in Abdurahman (2026), 

"Kolmogorov-Arnold Sieve Networks for High-Dimensional Estimation and Inference"

-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

section KASN_Basic

open Filter Asymptotics MeasureTheory Set
open scoped ENNReal Topology

namespace KASN

def logRate (a : ℝ) (b : ℕ) : ℕ → ℝ := fun n => (n : ℝ) ^ a * Real.log n ^ b

def npow (a : ℝ) : ℕ → ℝ := fun n => (n : ℝ) ^ a

lemma tendsto_natCast_real : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

lemma log_pow_isLittleO_rpow (b : ℕ) {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ => Real.log x ^ b) =o[atTop] fun x => x ^ s := by
  have h := isLittleO_log_rpow_rpow_atTop (b : ℝ) hs
  exact h.congr_left fun x => Real.rpow_natCast (Real.log x) b

lemma log_pow_mul_rpow_isLittleO (b : ℕ) {a c : ℝ} (h : a < c) :
    (fun x : ℝ => Real.log x ^ b * x ^ a) =o[atTop] fun x => x ^ c := by
  have h1 := (log_pow_isLittleO_rpow b (sub_pos.mpr h)).mul_isBigO
    (isBigO_refl (fun x : ℝ => x ^ a) atTop)
  refine h1.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_add hx, sub_add_cancel]

theorem logRate_isLittleO_npow (b : ℕ) {a c : ℝ} (h : a < c) :
    logRate a b =o[atTop] npow c := by
  have := (log_pow_mul_rpow_isLittleO b h).comp_tendsto tendsto_natCast_real
  refine this.congr (fun n => ?_) (fun n => rfl)
  simp [logRate, Function.comp, mul_comm]

theorem npow_isLittleO_npow {a c : ℝ} (h : a < c) : npow a =o[atTop] npow c := by
  refine (logRate_isLittleO_npow 0 h).congr (fun n => ?_) (fun n => rfl)
  simp [logRate, npow]

lemma npow_zero_eq_one : npow 0 = fun _ => (1 : ℝ) := by
  funext n; simp [npow]

theorem logRate_tendsto_zero (b : ℕ) {a : ℝ} (h : a < 0) :
    Tendsto (logRate a b) atTop (𝓝 0) := by
  have := logRate_isLittleO_npow b h
  rw [npow_zero_eq_one] at this
  exact (isLittleO_one_iff ℝ).mp this

lemma logRate_nonneg (a : ℝ) (b : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ logRate a b n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn'
  unfold logRate
  positivity

lemma logRate_mul (a a' : ℝ) (b b' : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    logRate a b n * logRate a' b' n = logRate (a + a') (b + b') n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [logRate, Real.rpow_add hpos, pow_add]
  ring

lemma eventually_one_le_log : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_real).eventually_ge_atTop 1

theorem sqrt_isLittleO_sqrt {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (h : f =o[atTop] g) : (fun n => Real.sqrt (f n)) =o[atTop] fun n => Real.sqrt (g n) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [h.bound (mul_pos hc hc)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf n), abs_of_nonneg (hg n)] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (f n) ≤ Real.sqrt (c * c * g n) := Real.sqrt_le_sqrt hn
    _ = c * Real.sqrt (g n) := by
      rw [Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω]

def IsBigOP (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ {ω | M * |r n| < |X n ω|} ≤ ε

def IsLittleOP (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, μ {ω | c * |r n| < |X n ω|} ≤ ε

variable {μ : Measure Ω}

lemma IsLittleOP.isBigOP {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (h : IsLittleOP μ X r) :
    IsBigOP μ X r := fun ε hε => ⟨1, one_pos, h 1 one_pos ε hε⟩

lemma IsLittleOP.of_le_mul {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hY : IsLittleOP μ Y r) (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ K * |Y n ω|) :
    IsLittleOP μ X r := by
  intro c hc ε hε
  have hK1 : 0 < K + 1 := by linarith
  filter_upwards [hY (c / (K + 1)) (div_pos hc hK1) ε hε, h] with n hn hXY
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : |X n ω| ≤ (K + 1) * |Y n ω| := by
    have := hXY ω; nlinarith [abs_nonneg (Y n ω)]
  have h2 : c * |r n| < (K + 1) * |Y n ω| := lt_of_lt_of_le hω h1
  rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
  linarith

lemma IsBigOP.of_le_mul {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hY : IsBigOP μ Y r) (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ K * |Y n ω|) :
    IsBigOP μ X r := by
  intro ε hε
  obtain ⟨M, hM, hN⟩ := hY ε hε
  refine ⟨(K + 1) * M, by positivity, ?_⟩
  filter_upwards [hN, h] with n hn hXY
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : |X n ω| ≤ (K + 1) * |Y n ω| := by
    have := hXY ω; nlinarith [abs_nonneg (Y n ω)]
  have hK1 : 0 < K + 1 := by linarith
  by_contra hcon
  push Not at hcon
  have : (K + 1) * M * |r n| < (K + 1) * (M * |r n|) + 0 := by
    calc (K + 1) * M * |r n| < |X n ω| := hω
      _ ≤ (K + 1) * |Y n ω| := h1
      _ ≤ (K + 1) * (M * |r n|) := mul_le_mul_of_nonneg_left hcon hK1.le
      _ = (K + 1) * (M * |r n|) + 0 := by ring
  nlinarith

lemma IsLittleOP.add {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsLittleOP μ X r)
    (hY : IsLittleOP μ Y r) : IsLittleOP μ (fun n ω => X n ω + Y n ω) r := by
  intro c hc ε hε
  have hc2 : 0 < c / 2 := half_pos hc
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hX _ hc2 _ hε2, hY _ hc2 _ hε2] with n hXn hYn
  calc μ {ω | c * |r n| < |X n ω + Y n ω|}
      ≤ μ ({ω | c / 2 * |r n| < |X n ω|} ∪ {ω | c / 2 * |r n| < |Y n ω|}) := by
        apply measure_mono
        intro ω hω
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon hω
        have := abs_add_le (X n ω) (Y n ω)
        linarith [hcon.1, hcon.2]
    _ ≤ μ {ω | c / 2 * |r n| < |X n ω|} + μ {ω | c / 2 * |r n| < |Y n ω|} :=
        measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hXn hYn
    _ = ε := ENNReal.add_halves ε

lemma IsBigOP.add {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOP μ X r)
    (hY : IsBigOP μ Y r) : IsBigOP μ (fun n ω => X n ω + Y n ω) r := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨M₁, hM₁, h₁⟩ := hX _ hε2
  obtain ⟨M₂, hM₂, h₂⟩ := hY _ hε2
  refine ⟨M₁ + M₂, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with n hXn hYn
  calc μ {ω | (M₁ + M₂) * |r n| < |X n ω + Y n ω|}
      ≤ μ ({ω | M₁ * |r n| < |X n ω|} ∪ {ω | M₂ * |r n| < |Y n ω|}) := by
        apply measure_mono
        intro ω hω
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon hω
        have := abs_add_le (X n ω) (Y n ω)
        linarith [hcon.1, hcon.2]
    _ ≤ μ {ω | M₁ * |r n| < |X n ω|} + μ {ω | M₂ * |r n| < |Y n ω|} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hXn hYn
    _ = ε := ENNReal.add_halves ε

lemma IsLittleOP.mul {X Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsLittleOP μ X r)
    (hY : IsLittleOP μ Y s) :
    IsLittleOP μ (fun n ω => X n ω * Y n ω) (fun n => r n * s n) := by
  intro c hc ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hX c hc _ hε2, hY 1 one_pos _ hε2] with n hXn hYn
  calc μ {ω | c * |r n * s n| < |X n ω * Y n ω|}
      ≤ μ ({ω | c * |r n| < |X n ω|} ∪ {ω | 1 * |s n| < |Y n ω|}) := by
        apply measure_mono
        intro ω hω
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, one_mul] at hcon hω
        rw [abs_mul, abs_mul] at hω
        have h1 : |X n ω| * |Y n ω| ≤ (c * |r n|) * |s n| :=
          mul_le_mul hcon.1 hcon.2 (abs_nonneg _) (by positivity)
        linarith
    _ ≤ μ {ω | c * |r n| < |X n ω|} + μ {ω | 1 * |s n| < |Y n ω|} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hXn hYn
    _ = ε := ENNReal.add_halves ε

lemma IsBigOP.isLittleOP_of_isLittleO {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsBigOP μ X r)
    (hrs : r =o[atTop] s) : IsLittleOP μ X s := by
  intro c hc ε hε
  obtain ⟨M, hM, hN⟩ := hX ε hε
  filter_upwards [hN, hrs.bound (div_pos hc hM)] with n hn hbn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbn
  have : M * |r n| ≤ c * |s n| := by
    calc M * |r n| ≤ M * (c / M * |s n|) := mul_le_mul_of_nonneg_left hbn hM.le
      _ = c * |s n| := by field_simp
  linarith

lemma IsBigOP.trans_isBigO {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsBigOP μ X r)
    (hrs : r =O[atTop] s) : IsBigOP μ X s := by
  intro ε hε
  obtain ⟨M, hM, hN⟩ := hX ε hε
  obtain ⟨C, hC, hCb⟩ := hrs.exists_pos
  refine ⟨M * C, mul_pos hM hC, ?_⟩
  filter_upwards [hN, hCb.bound] with n hn hbn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbn
  have : M * |r n| ≤ M * C * |s n| := by
    calc M * |r n| ≤ M * (C * |s n|) := mul_le_mul_of_nonneg_left hbn hM.le
      _ = M * C * |s n| := by ring
  linarith

lemma IsLittleOP.trans_isBigO {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsLittleOP μ X r)
    (hrs : r =O[atTop] s) : IsLittleOP μ X s := by
  intro c hc ε hε
  obtain ⟨C, hC, hCb⟩ := hrs.exists_pos
  filter_upwards [hX (c / C) (div_pos hc hC) ε hε, hCb.bound] with n hn hbn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbn
  have : c / C * |r n| ≤ c * |s n| := by
    calc c / C * |r n| ≤ c / C * (C * |s n|) :=
          mul_le_mul_of_nonneg_left hbn (div_pos hc hC).le
      _ = c * |s n| := by field_simp
  linarith

lemma isLittleOP_of_isLittleO {a r : ℕ → ℝ} (h : a =o[atTop] r) :
    IsLittleOP μ (fun n _ => a n) r := by
  intro c hc ε hε
  filter_upwards [h.bound hc] with n hn
  have : {ω : Ω | c * |r n| < |a n|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    simpa [Real.norm_eq_abs] using hn
  rw [this, measure_empty]
  exact zero_le

lemma isBigOP_of_isBigO {a r : ℕ → ℝ} (h : a =O[atTop] r) :
    IsBigOP μ (fun n _ => a n) r := by
  intro ε hε
  obtain ⟨C, hC, hCb⟩ := h.exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCb.bound] with n hn
  have : {ω : Ω | C * |r n| < |a n|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    simpa [Real.norm_eq_abs] using hn
  rw [this, measure_empty]
  exact zero_le

end Stochastic

def chain {X : Type*} (g : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | k + 1 => g k ∘ chain g k

lemma chain_mem {X : Type*} {S : Set X} {g : ℕ → X → X} (hmaps : ∀ k, ∀ x ∈ S, g k x ∈ S) :
    ∀ K, ∀ x ∈ S, chain g K x ∈ S
  | 0, _, hx => hx
  | K + 1, x, hx => hmaps K _ (chain_mem hmaps K x hx)

theorem chain_perturbation {X : Type*} [PseudoMetricSpace X] (S : Set X) (g g' : ℕ → X → X)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (δ : ℕ → ℝ)
    (hmaps : ∀ k, ∀ x ∈ S, g k x ∈ S) (hmaps' : ∀ k, ∀ x ∈ S, g' k x ∈ S)
    (hlip : ∀ k, ∀ x ∈ S, ∀ y ∈ S, dist (g k x) (g k y) ≤ Λ * dist x y)
    (hclose : ∀ k, ∀ x ∈ S, dist (g' k x) (g k x) ≤ δ k) :
    ∀ K, ∀ x ∈ S,
      dist (chain g' K x) (chain g K x) ≤ ∑ k ∈ Finset.range K, Λ ^ (K - 1 - k) * δ k := by
  intro K
  induction K with
  | zero => intro x _; simp [chain]
  | succ K ih =>
    intro x hx
    have ha' : chain g' K x ∈ S := chain_mem hmaps' K x hx
    have ha : chain g K x ∈ S := chain_mem hmaps K x hx
    have step : dist (chain g' (K + 1) x) (chain g (K + 1) x)
        ≤ δ K + Λ * dist (chain g' K x) (chain g K x) := by
      show dist (g' K (chain g' K x)) (g K (chain g K x)) ≤ _
      calc dist (g' K (chain g' K x)) (g K (chain g K x))
          ≤ dist (g' K (chain g' K x)) (g K (chain g' K x))
            + dist (g K (chain g' K x)) (g K (chain g K x)) := dist_triangle _ _ _
        _ ≤ δ K + Λ * dist (chain g' K x) (chain g K x) :=
            add_le_add (hclose K _ ha') (hlip K _ ha' _ ha)
    have hsum : ∑ k ∈ Finset.range (K + 1), Λ ^ (K + 1 - 1 - k) * δ k
        = δ K + Λ * ∑ k ∈ Finset.range K, Λ ^ (K - 1 - k) * δ k := by
      rw [Finset.sum_range_succ, Finset.mul_sum, add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have : K + 1 - 1 - k = (K - 1 - k) + 1 := by omega
        rw [this, pow_succ]
        ring
    rw [hsum]
    calc dist (chain g' (K + 1) x) (chain g (K + 1) x)
        ≤ δ K + Λ * dist (chain g' K x) (chain g K x) := step
      _ ≤ δ K + Λ * ∑ k ∈ Finset.range K, Λ ^ (K - 1 - k) * δ k := by
          gcongr
          exact ih x hx

theorem chain_perturbation_le_one {X : Type*} [PseudoMetricSpace X] (S : Set X)
    (g g' : ℕ → X → X) (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmaps : ∀ k, ∀ x ∈ S, g k x ∈ S) (hmaps' : ∀ k, ∀ x ∈ S, g' k x ∈ S)
    (hlip : ∀ k, ∀ x ∈ S, ∀ y ∈ S, dist (g k x) (g k y) ≤ Λ * dist x y)
    (hclose : ∀ k, ∀ x ∈ S, dist (g' k x) (g k x) ≤ δ) :
    ∀ K, ∀ x ∈ S, dist (chain g' K x) (chain g K x) ≤ K * δ := by
  intro K x hx
  refine le_trans (chain_perturbation S g g' Λ hΛ0 (fun _ => δ) hmaps hmaps' hlip hclose K x hx) ?_
  calc ∑ k ∈ Finset.range K, Λ ^ (K - 1 - k) * δ ≤ ∑ _k ∈ Finset.range K, (1 : ℝ) * δ := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (pow_le_one₀ hΛ0 hΛ1) hδ
    _ = K * δ := by simp

theorem chain_perturbation_ge_one {X : Type*} [PseudoMetricSpace X] (S : Set X)
    (g g' : ℕ → X → X) (Λ : ℝ) (hΛ : 1 ≤ Λ) (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (hmaps : ∀ k, ∀ x ∈ S, g k x ∈ S) (hmaps' : ∀ k, ∀ x ∈ S, g' k x ∈ S)
    (hlip : ∀ k, ∀ x ∈ S, ∀ y ∈ S, dist (g k x) (g k y) ≤ Λ * dist x y)
    (hclose : ∀ k, ∀ x ∈ S, dist (g' k x) (g k x) ≤ δ k) :
    ∀ K, ∀ x ∈ S,
      dist (chain g' K x) (chain g K x) ≤ Λ ^ K * ∑ k ∈ Finset.range K, δ k := by
  intro K x hx
  refine le_trans (chain_perturbation S g g' Λ (by linarith) δ hmaps hmaps' hlip hclose K x hx) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (by omega)) (hδ k)

end KASN

end KASN_Basic

section KASN_Lemma1_EDF

open Filter Asymptotics MeasureTheory
open scoped ENNReal Topology

namespace KASN.Lemma1

open KASN

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma exponent_identity (c A : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.exp (-(c * n * (A * logRate (-(1 / 2)) 1 n) ^ 2 / Real.log n))
      = (n : ℝ) ^ (1 - c * A ^ 2) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h1 : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
    exact Real.rpow_neg_one _
  have hexp : c * n * (A * logRate (-(1 / 2)) 1 n) ^ 2 / Real.log n
      = c * A ^ 2 * Real.log n := by
    simp only [logRate, pow_one]
    rw [mul_pow, mul_pow, h1]
    field_simp
  rw [hexp, Real.rpow_def_of_pos hpos,
    show Real.log n * (1 - c * A ^ 2) = Real.log n + -(c * A ^ 2 * Real.log n) by ring,
    Real.exp_add, Real.exp_log hpos]

lemma union_bound (D : ℕ → ι → Ω → ℝ) (J : Finset ι) (n : ℕ) (t : ℝ) (b : ℝ) (_hb : 0 ≤ b)
    (h : ∀ j ∈ J, μ {ω | t < D n j ω} ≤ ENNReal.ofReal b) :
    μ {ω | ∃ j ∈ J, t < D n j ω} ≤ ENNReal.ofReal (J.card * b) := by
  have hset : {ω | ∃ j ∈ J, t < D n j ω} = ⋃ j ∈ J, {ω | t < D n j ω} := by
    ext ω; simp
  rw [hset]
  calc μ (⋃ j ∈ J, {ω | t < D n j ω}) ≤ ∑ j ∈ J, μ {ω | t < D n j ω} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal b := Finset.sum_le_sum h
    _ = ENNReal.ofReal (J.card * b) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

lemma eventually_ofReal_le {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ENNReal.ofReal (b n) ≤ ε := by
  by_cases htop : ε = ⊤
  · exact Eventually.of_forall fun n => htop ▸ le_top
  have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  filter_upwards [(tendsto_order.1 hb).2 _ hpos] with n hn
  exact ENNReal.ofReal_le_of_le_toReal hn.le

theorem beta_mixing (D : ℕ → ι → Ω → ℝ) (J : ℕ → Finset ι) (K C c c' : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hJ : ∀ᶠ n in atTop, ((J n).card : ℝ) ≤ K * Real.log n)
    (htail : ∀ n ≥ 2, ∀ j, ∀ t, c' * npow (-(1 / 2)) n ≤ t →
      μ {ω | t < D n j ω} ≤ ENNReal.ofReal (C * (n * Real.exp (-(c * n * t ^ 2 / Real.log n))))) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ j ∈ J n, A * logRate (-(1 / 2)) 1 n < D n j ω} ≤ ε := by
  intro ε hε
  set A : ℝ := max c' (max (3 / c) 1) with hA
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA3 : 3 / c ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAc' : c' ≤ A := le_max_left _ _
  have hcA : 3 ≤ c * A ^ 2 := by
    have h1 : 3 ≤ c * A := by
      have := mul_le_mul_of_nonneg_left hA3 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    nlinarith
  refine ⟨A, by linarith, ?_⟩

  have hlim : Tendsto (fun n : ℕ => K * C * logRate (-2) 1 n) atTop (𝓝 0) := by
    simpa using (logRate_tendsto_zero 1 (by norm_num : (-2 : ℝ) < 0)).const_mul (K * C)
  have hlogev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_real).eventually_ge_atTop 1
  filter_upwards [hJ, eventually_ge_atTop 3, eventually_ofReal_le hlim ε hε, hlogev]
    with n hJn hn hfin hlog1
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnp : 0 ≤ npow (-(1 / 2)) n := (Real.rpow_pos_of_pos hpos _).le
  set t := A * logRate (-(1 / 2)) 1 n with ht
  have ht' : c' * npow (-(1 / 2)) n ≤ t := by
    simp only [ht, logRate, npow, pow_one]
    calc c' * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ A * (n : ℝ) ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hAc' hnp
      _ ≤ A * ((n : ℝ) ^ (-(1 / 2) : ℝ) * Real.log n) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hpos _).le hlog1
  have hbound : ∀ j ∈ J n, μ {ω | t < D n j ω}
      ≤ ENNReal.ofReal (C * (n : ℝ) ^ (1 - c * A ^ 2)) := by
    intro j _
    have := htail n (by omega) j t ht'
    rwa [exponent_identity c A (by omega)] at this
  have hb0 : 0 ≤ C * (n : ℝ) ^ (1 - c * A ^ 2) := by
    have := Real.rpow_pos_of_pos hpos (1 - c * A ^ 2); positivity
  refine le_trans (union_bound D (J n) n t _ hb0 hbound) (le_trans ?_ hfin)
  apply ENNReal.ofReal_le_ofReal
  have hpow : (n : ℝ) ^ (1 - c * A ^ 2) ≤ (n : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
  have hJ0 : (0 : ℝ) ≤ (J n).card := Nat.cast_nonneg _
  calc ((J n).card : ℝ) * (C * (n : ℝ) ^ (1 - c * A ^ 2))
      ≤ (K * Real.log n) * (C * (n : ℝ) ^ (-2 : ℝ)) := by
        apply mul_le_mul hJn (mul_le_mul_of_nonneg_left hpow hC) hb0
        nlinarith
    _ = K * C * logRate (-2) 1 n := by simp only [logRate, pow_one]; ring

theorem uniform_mixing (D : ℕ → ι → Ω → ℝ) (J : ℕ → Finset ι) (K Cp p : ℝ)
    (hCp : 0 ≤ Cp) (hp : 1 < p)
    (hJ : ∀ᶠ n in atTop, ((J n).card : ℝ) ≤ K * Real.log n)
    (htail : ∀ n ≥ 1, ∀ j, ∀ t, 0 < t →
      μ {ω | t < D n j ω} ≤ ENNReal.ofReal (Cp * (npow (1 / 2) n * t) ^ (-p))) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ j ∈ J n, A * logRate (-(1 / 2)) 1 n < D n j ω} ≤ ε := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩

  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_real
  have hlim : Tendsto (fun n : ℕ => K * Cp * Real.log n ^ (-(p - 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < p - 1)).comp hlog).const_mul
      (K * Cp)
  filter_upwards [hJ, eventually_ge_atTop 3, eventually_ofReal_le hlim ε hε] with n hJn hn hfin
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set t := 1 * logRate (-(1 / 2)) 1 n with ht
  have htpos : 0 < t := by
    simp only [ht, one_mul, logRate, pow_one]
    exact mul_pos (Real.rpow_pos_of_pos hpos _) hlogpos
  have hsqrt : npow (1 / 2) n * t = Real.log n := by
    simp only [ht, npow, one_mul, logRate, pow_one]
    rw [← mul_assoc, ← Real.rpow_add hpos]
    norm_num
  have hbound : ∀ j ∈ J n, μ {ω | t < D n j ω}
      ≤ ENNReal.ofReal (Cp * Real.log n ^ (-p)) := by
    intro j _
    have := htail n (by omega) j t htpos
    rwa [hsqrt] at this
  have hb0 : 0 ≤ Cp * Real.log n ^ (-p) := by
    have := Real.rpow_pos_of_pos hlogpos (-p); positivity
  refine le_trans (union_bound D (J n) n t _ hb0 hbound) (le_trans ?_ hfin)
  apply ENNReal.ofReal_le_ofReal
  have hJ0 : (0 : ℝ) ≤ (J n).card := Nat.cast_nonneg _
  have hcombine : Real.log n * Real.log n ^ (-p) = Real.log n ^ (-(p - 1)) := by
    rw [show -(p - 1) = (1 : ℝ) + -p by ring, Real.rpow_add hlogpos, Real.rpow_one]
  calc ((J n).card : ℝ) * (Cp * Real.log n ^ (-p))
      ≤ (K * Real.log n) * (Cp * Real.log n ^ (-p)) := mul_le_mul_of_nonneg_right hJn hb0
    _ = K * Cp * (Real.log n * Real.log n ^ (-p)) := by ring
    _ = K * Cp * Real.log n ^ (-(p - 1)) := by rw [hcombine]

end KASN.Lemma1

end KASN_Lemma1_EDF

section KASN_Lemma2_TailDerivatives

namespace KASN.Lemma2

theorem unwind (a : ℕ → ℝ) (c : ℝ) (L : ℕ) (h : ∀ l < L, a l ≤ a (l + 1) + c) :
    ∀ l ≤ L, a l ≤ a L + ((L - l : ℕ) : ℝ) * c := by
  have key : ∀ d l, l + d = L → a l ≤ a L + (d : ℝ) * c := by
    intro d
    induction d with
    | zero =>
      intro l hl
      simp only [add_zero] at hl
      subst hl
      simp
    | succ d ih =>
      intro l hl
      have h1 := h l (by omega)
      have h2 := ih (l + 1) (by omega)
      push_cast
      linarith
  intro l hl
  exact key (L - l) l (by omega)

def Crec (D : ℝ) (Bell : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => Crec D Bell r + D + Bell (r + 1) * D ^ (r + 1) * Crec D Bell r

lemma Crec_ge_one (D : ℝ) (Bell : ℕ → ℝ) (hD : 0 ≤ D) (hB : ∀ r, 0 ≤ Bell r) :
    ∀ r, 1 ≤ Crec D Bell r
  | 0 => by simp [Crec]
  | r + 1 => by
    have ih := Crec_ge_one D Bell hD hB r
    have : 0 ≤ Bell (r + 1) * D ^ (r + 1) * Crec D Bell r := by
      have := hB (r + 1); positivity
    simp only [Crec]
    linarith

lemma Crec_mono (D : ℝ) (Bell : ℕ → ℝ) (hD : 0 ≤ D) (hB : ∀ r, 0 ≤ Bell r) (r : ℕ) :
    Crec D Bell r ≤ Crec D Bell (r + 1) := by
  have h1 := Crec_ge_one D Bell hD hB r
  have : 0 ≤ Bell (r + 1) * D ^ (r + 1) * Crec D Bell r := by
    have := hB (r + 1); positivity
  simp only [Crec]
  linarith

theorem lemma2 (h : ℕ → ℕ → ℝ) (D : ℝ) (Bell : ℕ → ℝ) (L : ℕ) (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hB : ∀ r, 0 ≤ Bell r)

    (h1 : ∀ l ≤ L, h 1 l ≤ 1)

    (hterm : ∀ r, 2 ≤ r → h r L ≤ D)

    (hrec : ∀ r, 2 ≤ r → ∀ l < L, ∀ M : ℝ, (∀ s, 1 ≤ s → s < r → h s (l + 1) ≤ M) →
      h r l ≤ h r (l + 1) + Bell r * D ^ r * M) :
    ∀ r, ∀ s, 1 ≤ s → s ≤ r → ∀ l ≤ L, h s l ≤ Crec D Bell r * (L : ℝ) ^ (s - 1) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  intro r
  induction r with
  | zero => intro s hs hsr; omega
  | succ r ih =>
    intro s hs hsr l hl
    rcases Nat.lt_or_ge s (r + 1) with hlt | hge
    ·
      have := ih s hs (by omega) l hl
      have hmono := Crec_mono D Bell hD hB r
      have hp : 0 ≤ (L : ℝ) ^ (s - 1) := by positivity
      exact this.trans (mul_le_mul_of_nonneg_right hmono hp)
    · have hs' : s = r + 1 := by omega
      subst hs'
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      ·
        subst hr0
        have := Crec_ge_one D Bell hD hB 1
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact (h1 l hl).trans this
      ·
        set M : ℝ := Crec D Bell r * (L : ℝ) ^ (r - 1) with hM
        have hMdom : ∀ l' < L, ∀ s', 1 ≤ s' → s' < r + 1 → h s' (l' + 1) ≤ M := by
          intro l' hl' s' hs1 hs2
          have := ih s' hs1 (by omega) (l' + 1) (by omega)
          refine this.trans ?_
          apply mul_le_mul_of_nonneg_left _ (by linarith [Crec_ge_one D Bell hD hB r])
          exact pow_le_pow_right₀ hL1 (by omega)
        have hstep : ∀ l' < L, h (r + 1) l' ≤ h (r + 1) (l' + 1) + Bell (r + 1) * D ^ (r + 1) * M :=
          fun l' hl' => hrec (r + 1) (by omega) l' hl' M (hMdom l' hl')
        have hun := unwind (fun l' => h (r + 1) l') _ L hstep l hl
        have hc0 : 0 ≤ Bell (r + 1) * D ^ (r + 1) * M := by
          have := hB (r + 1)
          have := Crec_ge_one D Bell hD hB r
          positivity
        have hLl : ((L - l : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L l
        have hpowr : (L : ℝ) ^ (r - 1) * L = (L : ℝ) ^ r := by
          rw [← pow_succ]; congr 1; omega
        have hDL : D ≤ D * (L : ℝ) ^ r := le_mul_of_one_le_right hD (one_le_pow₀ hL1)
        simp only [Nat.add_sub_cancel]
        calc h (r + 1) l ≤ h (r + 1) L + ((L - l : ℕ) : ℝ) * (Bell (r + 1) * D ^ (r + 1) * M) :=
              hun
          _ ≤ D + (L : ℝ) * (Bell (r + 1) * D ^ (r + 1) * M) :=
              add_le_add (hterm (r + 1) (by omega)) (mul_le_mul_of_nonneg_right hLl hc0)
          _ = D + Bell (r + 1) * D ^ (r + 1) * Crec D Bell r * (L : ℝ) ^ r := by
              rw [hM, ← hpowr]; ring
          _ ≤ (D + Bell (r + 1) * D ^ (r + 1) * Crec D Bell r) * (L : ℝ) ^ r := by
              nlinarith
          _ ≤ Crec D Bell (r + 1) * (L : ℝ) ^ r := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have := Crec_ge_one D Bell hD hB r
              simp only [Crec]
              linarith

end KASN.Lemma2

end KASN_Lemma2_TailDerivatives

section KASN_Lemma3_CompositionDerivatives

namespace KASN.Lemma3

theorem prod_sub_prod_le : ∀ (s : ℕ) (x y : Fin s → ℝ) (M Δ : ℝ), 0 ≤ M → 0 ≤ Δ →
    (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) → (∀ i, |x i - y i| ≤ Δ) →
    |∏ i, x i - ∏ i, y i| ≤ s * M ^ (s - 1) * Δ
  | 0, x, y, M, Δ, _, _, _, _, _ => by simp
  | s + 1, x, y, M, Δ, hM, hΔ, hx, hy, hd => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have ih := prod_sub_prod_le s (fun i => x i.succ) (fun i => y i.succ) M Δ hM hΔ
      (fun i => hx _) (fun i => hy _) (fun i => hd _)
    have hX : |∏ i : Fin s, x i.succ| ≤ M ^ s := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin s, |x i.succ| ≤ ∏ _i : Fin s, M :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hx _)
        _ = M ^ s := by simp
    have key : x 0 * ∏ i : Fin s, x i.succ - y 0 * ∏ i : Fin s, y i.succ
        = (x 0 - y 0) * ∏ i : Fin s, x i.succ
          + y 0 * (∏ i : Fin s, x i.succ - ∏ i : Fin s, y i.succ) := by ring
    rw [key]
    have hsM : (s : ℝ) * M ^ (s - 1) * M = s * M ^ s := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · subst h0; simp
      · rw [mul_assoc, ← pow_succ]; congr 2; omega
    have hd0 := hd 0
    have hy0 := hy 0
    calc |(x 0 - y 0) * ∏ i : Fin s, x i.succ
          + y 0 * (∏ i : Fin s, x i.succ - ∏ i : Fin s, y i.succ)|
        ≤ |x 0 - y 0| * |∏ i : Fin s, x i.succ|
          + |y 0| * |∏ i : Fin s, x i.succ - ∏ i : Fin s, y i.succ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ Δ * M ^ s + M * (s * M ^ (s - 1) * Δ) := by
          apply add_le_add
          · exact mul_le_mul hd0 hX (abs_nonneg _) hΔ
          · exact mul_le_mul hy0 ih (abs_nonneg _) hM
      _ = ((s + 1 : ℕ) : ℝ) * M ^ (s + 1 - 1) * Δ := by
          simp only [Nat.add_sub_cancel]
          push_cast
          have : M * (s * M ^ (s - 1) * Δ) = s * M ^ s * Δ := by rw [← hsM]; ring
          rw [this]
          ring

theorem term_diff_le (F1 F2 : ℝ) {s : ℕ} (x y : Fin s → ℝ) (m : ℕ) (hs : s ≤ m + 1)
    (MF ΛF Mg Δ : ℝ) (hMF : 0 ≤ MF) (hΛF : 0 ≤ ΛF) (hMg : 0 ≤ Mg) (hΔ : 0 ≤ Δ)
    (hF : |F1 - F2| ≤ (MF + ΛF) * Δ) (hF2 : |F2| ≤ MF)
    (hx : ∀ i, |x i| ≤ Mg) (hy : ∀ i, |y i| ≤ Mg) (hd : ∀ i, |x i - y i| ≤ Δ) :
    |F1 * ∏ i, x i - F2 * ∏ i, y i| ≤ (m + 2) * (MF + ΛF) * (1 + Mg) ^ (m + 1) * Δ := by
  have h1Mg : (1 : ℝ) ≤ 1 + Mg := by linarith
  have hpow : ∀ k ≤ m + 1, Mg ^ k ≤ (1 + Mg) ^ (m + 1) := fun k hk =>
    (pow_le_pow_left₀ hMg (by linarith) k).trans (pow_le_pow_right₀ h1Mg hk)
  have hP : |∏ i, x i| ≤ (1 + Mg) ^ (m + 1) := by
    rw [Finset.abs_prod]
    calc ∏ i, |x i| ≤ ∏ _i : Fin s, Mg := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hx i)
      _ = Mg ^ s := by simp
      _ ≤ (1 + Mg) ^ (m + 1) := hpow s hs
  have hdiff : |∏ i, x i - ∏ i, y i| ≤ (m + 1) * (1 + Mg) ^ (m + 1) * Δ := by
    refine (prod_sub_prod_le s x y Mg Δ hMg hΔ hx hy hd).trans ?_
    have hs' : (s : ℝ) ≤ m + 1 := by exact_mod_cast hs
    have hp := hpow (s - 1) (by omega)
    have : (s : ℝ) * Mg ^ (s - 1) ≤ (m + 1) * (1 + Mg) ^ (m + 1) :=
      mul_le_mul hs' hp (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right this hΔ
  have key : F1 * ∏ i, x i - F2 * ∏ i, y i
      = (F1 - F2) * ∏ i, x i + F2 * (∏ i, x i - ∏ i, y i) := by ring
  rw [key]
  have hQ : 0 ≤ (1 + Mg) ^ (m + 1) := by positivity
  calc |(F1 - F2) * ∏ i, x i + F2 * (∏ i, x i - ∏ i, y i)|
      ≤ |F1 - F2| * |∏ i, x i| + |F2| * |∏ i, x i - ∏ i, y i| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ (MF + ΛF) * Δ * (1 + Mg) ^ (m + 1) + MF * ((m + 1) * (1 + Mg) ^ (m + 1) * Δ) := by
        apply add_le_add
        · exact mul_le_mul hF hP (abs_nonneg _) (by positivity)
        · exact mul_le_mul hF2 hdiff (abs_nonneg _) hMF
    _ ≤ (m + 2) * (MF + ΛF) * (1 + Mg) ^ (m + 1) * Δ := by
        have : MF * ((m + 1) * (1 + Mg) ^ (m + 1) * Δ)
            ≤ (MF + ΛF) * ((m + 1) * (1 + Mg) ^ (m + 1) * Δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith

theorem lemma3 {T : Type*} (terms : Finset T) (s : T → ℕ) (F1 F2 : T → ℝ)
    (x y : (t : T) → Fin (s t) → ℝ) (m : ℕ) (Cprime MF ΛF Mg Δ : ℝ)
    (hMF : 0 ≤ MF) (hΛF : 0 ≤ ΛF) (hMg : 0 ≤ Mg) (hΔ : 0 ≤ Δ)
    (hcard : (terms.card : ℝ) ≤ Cprime) (hs : ∀ t ∈ terms, s t ≤ m + 1)
    (hF : ∀ t ∈ terms, |F1 t - F2 t| ≤ (MF + ΛF) * Δ) (hF2 : ∀ t ∈ terms, |F2 t| ≤ MF)
    (hx : ∀ t ∈ terms, ∀ i, |x t i| ≤ Mg) (hy : ∀ t ∈ terms, ∀ i, |y t i| ≤ Mg)
    (hd : ∀ t ∈ terms, ∀ i, |x t i - y t i| ≤ Δ) :
    |∑ t ∈ terms, F1 t * ∏ i, x t i - ∑ t ∈ terms, F2 t * ∏ i, y t i|
      ≤ Cprime * ((m + 2) * (MF + ΛF) * (1 + Mg) ^ (m + 1) * Δ) := by
  rw [← Finset.sum_sub_distrib]
  have hB : 0 ≤ (m + 2) * (MF + ΛF) * (1 + Mg) ^ (m + 1) * Δ := by positivity
  calc |∑ t ∈ terms, (F1 t * ∏ i, x t i - F2 t * ∏ i, y t i)|
      ≤ ∑ t ∈ terms, |F1 t * ∏ i, x t i - F2 t * ∏ i, y t i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ terms, (m + 2) * (MF + ΛF) * (1 + Mg) ^ (m + 1) * Δ := by
        apply Finset.sum_le_sum
        intro t ht
        exact term_diff_le (F1 t) (F2 t) (x t) (y t) m (hs t ht) MF ΛF Mg Δ hMF hΛF hMg hΔ
          (hF t ht) (hF2 t ht) (hx t ht) (hy t ht) (hd t ht)
    _ = terms.card * ((m + 2) * (MF + ΛF) * (1 + Mg) ^ (m + 1) * Δ) := by simp
    _ ≤ Cprime * ((m + 2) * (MF + ΛF) * (1 + Mg) ^ (m + 1) * Δ) :=
        mul_le_mul_of_nonneg_right hcard hB

end KASN.Lemma3

end KASN_Lemma3_CompositionDerivatives

section KASN_Theorem1_Approximation

open Filter Asymptotics MeasureTheory
open scoped ENNReal Topology

namespace KASN.Theorem1

open KASN

theorem inner_aggregate_error {ι : Type*} (J : Finset ι) (φ φt : ι → ℝ → ℝ) (x : ι → ℝ)
    (e : ℝ) (h : ∀ j ∈ J, |φ j (x j) - φt j (x j)| ≤ e) :
    |∑ j ∈ J, φ j (x j) - ∑ j ∈ J, φt j (x j)| ≤ J.card * e := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ j ∈ J, (φ j (x j) - φt j (x j))| ≤ ∑ j ∈ J, |φ j (x j) - φt j (x j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, e := Finset.sum_le_sum h
    _ = J.card * e := by simp

theorem chain_error (I : Set ℝ) (ψ ψt : ℕ → ℝ → ℝ) (K : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hmaps : ∀ k, ∀ y ∈ I, ψ k y ∈ I) (hmaps' : ∀ k, ∀ y ∈ I, ψt k y ∈ I)
    (hlip : ∀ k, ∀ y ∈ I, ∀ z ∈ I, |ψ k y - ψ k z| ≤ |y - z|)
    (hclose : ∀ k, ∀ y ∈ I, |ψt k y - ψ k y| ≤ e) :
    ∀ y ∈ I, |chain ψ K y - chain ψt K y| ≤ K * e := by
  intro y hy
  have h := chain_perturbation_le_one I ψ ψt 1 zero_le_one le_rfl e he hmaps hmaps'
    (fun k a ha b hb => by rw [Real.dist_eq, Real.dist_eq, one_mul]; exact hlip k a ha b hb)
    (fun k a ha => by rw [Real.dist_eq]; exact hclose k a ha) K y hy
  rw [Real.dist_eq, abs_sub_comm] at h
  exact h

theorem sup_bound {β ι : Type*} (B : Finset β) (J : β → Finset ι)
    (φ φt : β → ι → ℝ → ℝ) (ψ ψt : β → ℕ → ℝ → ℝ) (K : ℕ) (I : Set ℝ) (x : ι → ℝ)
    (e L Jmax : ℝ) (he : 0 ≤ e) (hL : 0 ≤ L)

    (hφ : ∀ i ∈ B, ∀ j ∈ J i, |φ i j (x j) - φt i j (x j)| ≤ e)
    (hψ : ∀ i ∈ B, ∀ k, ∀ y ∈ I, |ψt i k y - ψ i k y| ≤ e)

    (hΦlip : ∀ i ∈ B, ∀ y ∈ I, ∀ z ∈ I, |chain (ψ i) K y - chain (ψ i) K z| ≤ L * |y - z|)
    (hψlip : ∀ i ∈ B, ∀ k, ∀ y ∈ I, ∀ z ∈ I, |ψ i k y - ψ i k z| ≤ |y - z|)

    (hmaps : ∀ i ∈ B, ∀ k, ∀ y ∈ I, ψ i k y ∈ I)
    (hmaps' : ∀ i ∈ B, ∀ k, ∀ y ∈ I, ψt i k y ∈ I)
    (hu : ∀ i ∈ B, ∑ j ∈ J i, φ i j (x j) ∈ I)
    (hv : ∀ i ∈ B, ∑ j ∈ J i, φt i j (x j) ∈ I)
    (hJ : ∀ i ∈ B, ((J i).card : ℝ) ≤ Jmax) :
    |∑ i ∈ B, chain (ψ i) K (∑ j ∈ J i, φ i j (x j))
        - ∑ i ∈ B, chain (ψt i) K (∑ j ∈ J i, φt i j (x j))|
      ≤ B.card * (L * Jmax + K) * e := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ i ∈ B, |chain (ψ i) K (∑ j ∈ J i, φ i j (x j))
      - chain (ψt i) K (∑ j ∈ J i, φt i j (x j))| ≤ (L * Jmax + K) * e := by
    intro i hi
    set u := ∑ j ∈ J i, φ i j (x j)
    set v := ∑ j ∈ J i, φt i j (x j)
    have h1 : |chain (ψ i) K u - chain (ψ i) K v| ≤ L * (Jmax * e) := by
      calc |chain (ψ i) K u - chain (ψ i) K v| ≤ L * |u - v| := hΦlip i hi u (hu i hi) v (hv i hi)
        _ ≤ L * ((J i).card * e) :=
            mul_le_mul_of_nonneg_left (inner_aggregate_error _ _ _ _ _ (hφ i hi)) hL
        _ ≤ L * (Jmax * e) := by
            gcongr
            exact hJ i hi
    have h2 : |chain (ψ i) K v - chain (ψt i) K v| ≤ K * e :=
      chain_error I (ψ i) (ψt i) K e he (hmaps i hi) (hmaps' i hi) (hψlip i hi) (hψ i hi) v
        (hv i hi)
    calc |chain (ψ i) K u - chain (ψt i) K v|
        ≤ |chain (ψ i) K u - chain (ψ i) K v| + |chain (ψ i) K v - chain (ψt i) K v| :=
          abs_sub_le _ _ _
      _ ≤ L * (Jmax * e) + K * e := add_le_add h1 h2
      _ = (L * Jmax + K) * e := by ring
  calc ∑ i ∈ B, |chain (ψ i) K (∑ j ∈ J i, φ i j (x j))
        - chain (ψt i) K (∑ j ∈ J i, φt i j (x j))|
      ≤ ∑ _i ∈ B, (L * Jmax + K) * e := Finset.sum_le_sum hterm
    _ = B.card * (L * Jmax + K) * e := by simp [mul_assoc]

lemma grid_rpow (γ m : ℝ) (n : ℕ) :
    ((n : ℝ) ^ γ) ^ (-(m + 1)) = (n : ℝ) ^ (-(m + 1) * γ) := by
  rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_comm]

theorem rate {m γ K : ℝ} (hm : 0 ≤ m) (hγ : 1 / (4 * (m + 1)) < γ) (bound C : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, 0 ≤ bound n ∧ bound n ≤ C n * ((n : ℝ) ^ γ) ^ (-(m + 1)))
    (hC : ∀ᶠ n in atTop, C n ≤ K * Real.log n ^ 2) :
    bound =o[atTop] npow (-(1 / 4)) := by
  have hm1 : 0 < m + 1 := by linarith
  have hexp : -(m + 1) * γ < -(1 / 4) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (m + 1))).mp hγ
    nlinarith
  have hlo : (fun n => |K| * logRate (-(m + 1) * γ) 2 n) =o[atTop] npow (-(1 / 4)) :=
    (logRate_isLittleO_npow 2 hexp).const_mul_left |K|
  refine IsBigO.trans_isLittleO ?_ hlo
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hb, hC, eventually_ge_atTop 1] with n hbn hCn hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [grid_rpow] at hbn
  have hp : 0 ≤ (n : ℝ) ^ (-(m + 1) * γ) := (Real.rpow_pos_of_pos hpos _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hbn.1,
    abs_of_nonneg (by unfold logRate; positivity)]
  calc bound n ≤ C n * (n : ℝ) ^ (-(m + 1) * γ) := hbn.2
    _ ≤ (K * Real.log n ^ 2) * (n : ℝ) ^ (-(m + 1) * γ) := mul_le_mul_of_nonneg_right hCn hp
    _ ≤ (|K| * Real.log n ^ 2) * (n : ℝ) ^ (-(m + 1) * γ) := by
        gcongr; exact le_abs_self K
    _ = |K| * logRate (-(m + 1) * γ) 2 n := by simp only [logRate]; ring

theorem coef_l2_le {N : ℕ} (c : Fin N → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ g, |c g| ≤ M) :
    Real.sqrt (∑ g, c g ^ 2) ≤ Real.sqrt N * M := by
  have hsum : ∑ g, c g ^ 2 ≤ N * M ^ 2 := by
    calc ∑ g, c g ^ 2 ≤ ∑ _g : Fin N, M ^ 2 := by
          apply Finset.sum_le_sum
          intro g _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc g) 2
      _ = N * M ^ 2 := by simp
  calc Real.sqrt (∑ g, c g ^ 2) ≤ Real.sqrt (N * M ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt N * M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hM]

theorem radius_eventually_le {γ ζ K C κ : ℝ} (hζ : γ / 2 < ζ) (hκ : 0 < κ)
    (edges total Δ : ℕ → ℝ)
    (htot : ∀ᶠ n in atTop, total n ≤ edges n * (C * Real.sqrt ((n : ℝ) ^ γ)))
    (hedges : ∀ᶠ n in atTop, 0 ≤ edges n ∧ edges n ≤ K * Real.log n ^ 2)
    (hC : 0 ≤ C) (hΔ : ∀ᶠ n in atTop, κ * npow ζ n ≤ Δ n) :
    ∀ᶠ n in atTop, total n ≤ Δ n := by
  have hlo := (logRate_isLittleO_npow 2 hζ).const_mul_left (|K| * C)
  have hb := hlo.bound hκ
  filter_upwards [htot, hedges, hΔ, hb, eventually_ge_atTop 1] with n ht he hD hbn hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hsq : Real.sqrt ((n : ℝ) ^ γ) = (n : ℝ) ^ (γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]; ring_nf
  have hp : 0 ≤ (n : ℝ) ^ (γ / 2) := (Real.rpow_pos_of_pos hpos _).le
  have hnp : 0 ≤ npow ζ n := (Real.rpow_pos_of_pos hpos _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnp,
    abs_of_nonneg (by unfold logRate; positivity)] at hbn
  calc total n ≤ edges n * (C * Real.sqrt ((n : ℝ) ^ γ)) := ht
    _ ≤ (|K| * Real.log n ^ 2) * (C * (n : ℝ) ^ (γ / 2)) := by
        rw [hsq]
        apply mul_le_mul _ le_rfl (by positivity) (by positivity)
        exact he.2.trans (by gcongr; exact le_abs_self K)
    _ = |K| * C * logRate (γ / 2) 2 n := by simp only [logRate]; ring
    _ ≤ κ * npow ζ n := hbn
    _ ≤ Δ n := hD

theorem normalisation_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (E D : ℕ → Ω → ℝ) (A : ℝ) (An : ℕ → ℝ)
    (hAn : ∀ᶠ n in atTop, 0 ≤ An n ∧ An n ≤ A * Real.log n)
    (hlip : ∀ᶠ n in atTop, ∀ ω, |E n ω| ≤ An n * |D n ω|)
    (hD : IsBigOP μ D (logRate (-(1 / 2)) 1)) :
    IsBigOP μ E (logRate (-(1 / 2)) 2) ∧ IsLittleOP μ E (npow (-(1 / 4))) := by
  have hbig : IsBigOP μ E (logRate (-(1 / 2)) 2) := by
    intro ε hε
    obtain ⟨M, hM, hN⟩ := hD ε hε
    refine ⟨M * (|A| + 1), by positivity, ?_⟩
    filter_upwards [hN, hlip, hAn, eventually_ge_atTop 1] with n hn hl hA hn1
    refine le_trans (measure_mono ?_) hn
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hr : |logRate (-(1 / 2)) 2 n| = Real.log n * |logRate (-(1 / 2)) 1 n| := by
      rw [abs_of_nonneg (logRate_nonneg _ _ hn1), abs_of_nonneg (logRate_nonneg _ _ hn1)]
      simp only [logRate]; ring
    rw [hr] at hω
    by_contra hcon
    push Not at hcon
    have h1 : |E n ω| ≤ An n * (M * |logRate (-(1 / 2)) 1 n|) :=
      (hl ω).trans (mul_le_mul_of_nonneg_left hcon hA.1)
    have h2 : An n * (M * |logRate (-(1 / 2)) 1 n|)
        ≤ M * (|A| + 1) * (Real.log n * |logRate (-(1 / 2)) 1 n|) := by
      have hA' : An n ≤ (|A| + 1) * Real.log n := by
        calc An n ≤ A * Real.log n := hA.2
          _ ≤ |A| * Real.log n := by gcongr; exact le_abs_self A
          _ ≤ (|A| + 1) * Real.log n := by nlinarith
      calc An n * (M * |logRate (-(1 / 2)) 1 n|)
          ≤ ((|A| + 1) * Real.log n) * (M * |logRate (-(1 / 2)) 1 n|) :=
            mul_le_mul_of_nonneg_right hA' (by positivity)
        _ = M * (|A| + 1) * (Real.log n * |logRate (-(1 / 2)) 1 n|) := by ring
    linarith
  exact ⟨hbig, hbig.isLittleOP_of_isLittleO (logRate_isLittleO_npow 2 (by norm_num))⟩

end KASN.Theorem1

end KASN_Theorem1_Approximation

section KASN_Corollary1_SobolevApprox

open Filter Asymptotics

namespace KASN.Corollary1

open KASN

theorem grid_power_le {G : ℝ} (hG : 1 ≤ G) {m l : ℕ} (hl : l ≤ m + 1) :
    G ^ (-((m : ℝ) + 2 - l)) ≤ G ^ (-1 : ℝ) := by
  apply Real.rpow_le_rpow_of_exponent_le hG
  have : (l : ℝ) ≤ m + 1 := by exact_mod_cast hl
  linarith

theorem multiindex_count (a m : ℕ) : (a + (m + 1)).choose (m + 1) ≤ (a + (m + 1)) ^ (m + 1) :=
  Nat.choose_le_pow _ _

theorem multiindex_count_log (a m : ℕ) (A : ℝ) {n : ℕ} (hlog : 1 ≤ Real.log n)
    (ha : (a : ℝ) ≤ A * Real.log n) :
    (((a + (m + 1)).choose (m + 1) : ℕ) : ℝ) ≤ ((A + m + 1) * Real.log n) ^ (m + 1) := by
  have h1 : (((a + (m + 1)).choose (m + 1) : ℕ) : ℝ) ≤ ((a + (m + 1) : ℕ) : ℝ) ^ (m + 1) := by
    exact_mod_cast multiindex_count a m
  refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  push_cast
  nlinarith

theorem sobolev_aggregate {N : ℕ} (e : Fin N → ℝ) (E : ℝ) (hE : 0 ≤ E) (he : ∀ i, |e i| ≤ E) :
    Real.sqrt (∑ i, e i ^ 2) ≤ Real.sqrt N * E :=
  Theorem1.coef_l2_le e E hE he

theorem rate {γ K₁ K₂ : ℝ} {a b : ℕ} (hγ : 1 / 4 < γ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (N E : ℕ → ℝ)
    (hN : ∀ᶠ n in atTop, 0 ≤ N n ∧ N n ≤ K₁ * Real.log n ^ (2 * a))
    (hE : ∀ᶠ n in atTop, 0 ≤ E n ∧ E n ≤ K₂ * logRate (-γ) b n) :
    (fun n => Real.sqrt (N n) * E n) =o[atTop] npow (-(1 / 4)) := by
  have hlo : (fun n => Real.sqrt K₁ * K₂ * logRate (-γ) (a + b) n) =o[atTop] npow (-(1 / 4)) :=
    (logRate_isLittleO_npow (a + b) (by linarith)).const_mul_left _
  refine IsBigO.trans_isLittleO ?_ hlo
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hN, hE, eventually_ge_atTop 1] with n hNn hEn hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqN : Real.sqrt (N n) ≤ Real.sqrt K₁ * Real.log n ^ a := by
    calc Real.sqrt (N n) ≤ Real.sqrt (K₁ * Real.log n ^ (2 * a)) := Real.sqrt_le_sqrt hNn.2
      _ = Real.sqrt K₁ * Real.log n ^ a := by
          rw [Real.sqrt_mul hK₁, pow_mul', Real.sqrt_sq_eq_abs, abs_of_nonneg (pow_nonneg hlog a)]
  have hL : 0 ≤ logRate (-γ) b n := logRate_nonneg _ _ hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hEn.1),
    abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK₂) (logRate_nonneg _ _ hn))]
  calc Real.sqrt (N n) * E n ≤ (Real.sqrt K₁ * Real.log n ^ a) * (K₂ * logRate (-γ) b n) :=
        mul_le_mul hsqN hEn.2 hEn.1 (by positivity)
    _ = Real.sqrt K₁ * K₂ * logRate (-γ) (a + b) n := by
        simp only [logRate, pow_add]; ring

end KASN.Corollary1

end KASN_Corollary1_SobolevApprox

section KASN_Lemma4_CoefficientLipschitz

open Filter

namespace KASN.Lemma4

open KASN

theorem partition_of_unity_bound {G : ℕ} (B d : Fin G → ℝ) (hB : ∀ g, 0 ≤ B g)
    (hsum : ∑ g, B g = 1) (M : ℝ) (hd : ∀ g, |d g| ≤ M) : |∑ g, d g * B g| ≤ M := by
  calc |∑ g, d g * B g| ≤ ∑ g, |d g * B g| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ g, |d g| * B g := by
        apply Finset.sum_congr rfl
        intro g _
        rw [abs_mul, abs_of_nonneg (hB g)]
    _ ≤ ∑ g, M * B g :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hd g) (hB g)
    _ = M := by rw [← Finset.mul_sum, hsum, mul_one]

theorem abs_le_l2 {G : ℕ} (d : Fin G → ℝ) (g : Fin G) : |d g| ≤ Real.sqrt (∑ i, d i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ g))

theorem edge_bound {G : ℕ} (B c c' : Fin G → ℝ) (hB : ∀ g, 0 ≤ B g) (hsum : ∑ g, B g = 1) :
    |∑ g, (c g - c' g) * B g| ≤ Real.sqrt (∑ g, (c g - c' g) ^ 2) :=
  partition_of_unity_bound B (fun g => c g - c' g) hB hsum _
    (fun g => abs_le_l2 (fun g => c g - c' g) g)

theorem propagation {X : Type*} [PseudoMetricSpace X] (S : Set X) (layer layer' : ℕ → X → X)
    (Λlay : ℝ) (hΛ : 1 ≤ Λlay) (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (hmaps : ∀ k, ∀ x ∈ S, layer k x ∈ S) (hmaps' : ∀ k, ∀ x ∈ S, layer' k x ∈ S)
    (hlip : ∀ k, ∀ x ∈ S, ∀ y ∈ S, dist (layer k x) (layer k y) ≤ Λlay * dist x y)
    (hclose : ∀ k, ∀ x ∈ S, dist (layer' k x) (layer k x) ≤ δ k) (L : ℕ) :
    ∀ x ∈ S, dist (chain layer' L x) (chain layer L x) ≤ Λlay ^ L * ∑ k ∈ Finset.range L, δ k :=
  chain_perturbation_ge_one S layer layer' Λlay hΛ δ hδ hmaps hmaps' hlip hclose L

theorem log_bound {a A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (Ln Λ : ℕ → ℝ)
    (hΛ : ∀ᶠ n in atTop, 1 ≤ Λ n ∧ Λ n ≤ A * (n : ℝ) ^ a * Real.log n)
    (hL : ∀ᶠ n in atTop, 0 ≤ Ln n ∧ Ln n ≤ K * Real.log n) :
    ∀ᶠ n in atTop, Ln n * Real.log (Λ n) ≤ K * (|Real.log A| + a + 1) * Real.log n ^ 2 := by
  have hlogev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_real).eventually_ge_atTop 1
  filter_upwards [hΛ, hL, eventually_ge_atTop 3, hlogev] with n hΛn hLn hn hlog1
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log n := by linarith
  have hlogΛ : 0 ≤ Real.log (Λ n) := Real.log_nonneg hΛn.1
  have hna : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hpos a

  have hupper : Real.log (Λ n) ≤ (|Real.log A| + a + 1) * Real.log n := by
    have h1 : Real.log (Λ n) ≤ Real.log (A * (n : ℝ) ^ a * Real.log n) :=
      Real.log_le_log (by linarith [hΛn.1]) hΛn.2
    have h2 : Real.log (A * (n : ℝ) ^ a * Real.log n)
        = Real.log A + a * Real.log n + Real.log (Real.log n) := by
      rw [Real.log_mul (by positivity) hlogpos.ne', Real.log_mul hA.ne' hna.ne',
        Real.log_rpow hpos]
    have h3 : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos hlogpos; linarith
    have h4 : Real.log A ≤ |Real.log A| * Real.log n := by
      have := le_abs_self (Real.log A)
      nlinarith [abs_nonneg (Real.log A)]
    rw [h2] at h1
    nlinarith
  calc Ln n * Real.log (Λ n) ≤ (K * Real.log n) * Real.log (Λ n) :=
        mul_le_mul_of_nonneg_right hLn.2 hlogΛ
    _ ≤ (K * Real.log n) * ((|Real.log A| + a + 1) * Real.log n) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = K * (|Real.log A| + a + 1) * Real.log n ^ 2 := by ring

end KASN.Lemma4

end KASN_Lemma4_CoefficientLipschitz

section KASN_Theorem2_Entropy

open Filter

namespace KASN.Theorem2

theorem support_count (r s : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) :
    (∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ)) ≤ (Real.exp 1 * r / s) ^ s := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le hs hsr)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set p : ℝ := s / r with hp
  have hp0 : 0 < p := div_pos hs0 hr
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hsr) hr.le
  have hbin : (1 + p) ^ r = ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * p ^ k := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_comm]
  have hsub : ∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ) * p ^ s
      ≤ ∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ) * p ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 (show k ≤ s by omega)) (by positivity)
  have hsub2 : ∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ) * p ^ k
      ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * p ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
      (fun _ _ _ => by positivity)
  have hexp : (1 + p) ^ r ≤ Real.exp s := by
    calc (1 + p) ^ r ≤ (Real.exp p) ^ r :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p]) r
      _ = Real.exp (r * p) := (Real.exp_natCast_mul r p).symm
      _ = Real.exp s := by
          congr 1
          rw [hp]
          field_simp
  have hmain : (∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ)) * p ^ s ≤ Real.exp s := by
    rw [Finset.sum_mul]
    linarith
  have hpS : 0 < p ^ s := pow_pos hp0 s
  calc (∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ)) ≤ Real.exp s / p ^ s :=
        (le_div_iff₀ hpS).mpr hmain
    _ = (Real.exp 1 * r / s) ^ s := by
        rw [show (s : ℝ) = s * 1 by ring, Real.exp_natCast_mul, ← div_pow]
        congr 1
        rw [hp]
        field_simp

theorem support_log_bound (r s : ℕ) (hs : 1 ≤ s) (hratio : Real.exp 1 * s ≤ r) :
    Real.log (∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ)) ≤ 2 * s * Real.log (r / s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsr' : (s : ℝ) ≤ r := by
    have : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    nlinarith
  have hsr : s ≤ r := by exact_mod_cast hsr'
  have hr : (0 : ℝ) < r := lt_of_lt_of_le hs0 hsr'
  have hsum_pos : 0 < ∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ) := by
    apply Finset.sum_pos' (fun _ _ => by positivity)
    exact ⟨0, by simp, by simp⟩
  have hrs : Real.exp 1 ≤ r / s := (le_div_iff₀ hs0).mpr (by linarith)
  have hlog1 : 1 ≤ Real.log (r / s) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hrs
  have hcount := support_count r s hs hsr
  calc Real.log (∑ k ∈ Finset.range (s + 1), (r.choose k : ℝ))
      ≤ Real.log ((Real.exp 1 * r / s) ^ s) := Real.log_le_log hsum_pos hcount
    _ = s * (1 + Real.log (r / s)) := by
        rw [Real.log_pow, mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity),
          Real.log_exp]
    _ ≤ 2 * s * Real.log (r / s) := by nlinarith

theorem product_net {E : Type*} [PseudoMetricSpace E] [DecidableEq E] {s : ℕ} (B : Set E)
    (T : Finset E) (ε' : ℝ) (hnet : ∀ b ∈ B, ∃ t ∈ T, dist b t ≤ ε') (c : Fin s → E)
    (hc : ∀ j, c j ∈ B) :
    ∃ t ∈ Fintype.piFinset (fun _ : Fin s => T), ∑ j, dist (c j) (t j) ≤ s * ε' := by
  choose f hfT hfd using fun j => hnet (c j) (hc j)
  refine ⟨f, Fintype.mem_piFinset.mpr hfT, ?_⟩
  calc ∑ j, dist (c j) (f j) ≤ ∑ _j : Fin s, ε' := Finset.sum_le_sum fun j _ => hfd j
    _ = s * ε' := by simp

theorem product_net_card {E : Type*} [DecidableEq E] {s : ℕ} (T : Finset E) :
    (Fintype.piFinset (fun _ : Fin s => T)).card = T.card ^ s := by
  rw [Fintype.card_piFinset]
  simp

theorem image_net {C Y : Type*} [PseudoMetricSpace Y] (B : Set C) (T : Finset C) (φ : C → Y)
    (ρ : C → C → ℝ) (Λ ε' : ℝ) (hΛ : 0 ≤ Λ) (hnet : ∀ b ∈ B, ∃ t ∈ T, ρ b t ≤ ε')
    (hlip : ∀ a b, dist (φ a) (φ b) ≤ Λ * ρ a b) :
    ∀ b ∈ B, ∃ t ∈ T, dist (φ b) (φ t) ≤ Λ * ε' := by
  intro b hb
  obtain ⟨t, ht, hd⟩ := hnet b hb
  exact ⟨t, ht, (hlip b t).trans (mul_le_mul_of_nonneg_left hd hΛ)⟩

theorem union_net_card {ι C Y : Type*} [DecidableEq Y] (supports : Finset ι) (T : ι → Finset C)
    (φ : ι → C → Y) :
    (supports.biUnion fun i => (T i).image (φ i)).card ≤ ∑ i ∈ supports, (T i).card := by
  refine (Finset.card_biUnion_le).trans ?_
  exact Finset.sum_le_sum fun i _ => Finset.card_image_le

theorem entropy_bound (N Nsupp Nnet s G r Δ ε Λ logn K : ℝ)
    (hNs : 0 < Nsupp) (hNn : 0 < Nnet) (hN : 0 < N) (hNle : N ≤ Nsupp * Nnet)
    (hs : 0 < s) (hG : 0 ≤ G) (hΔ : 0 < Δ) (hε : 0 < ε) (hεΔ : ε ≤ Δ) (hΛ : 0 < Λ) (hK : 0 ≤ K)
    (hsupp : Real.log Nsupp ≤ 2 * s * Real.log (r / s))
    (hnet : Real.log Nnet ≤ s * G * Real.log (3 * Δ * s * Λ / ε))
    (h3s : Real.log (3 * s) ≤ logn ^ 2) (hΛlog : Real.log Λ ≤ K * logn ^ 2) :
    Real.log N ≤ 2 * s * Real.log (r / s) + (1 + K) * s * G * (Real.log (Δ / ε) + logn ^ 2) := by
  have hsplit : Real.log (3 * Δ * s * Λ / ε) = Real.log (Δ / ε) + Real.log (3 * s) + Real.log Λ := by
    rw [show 3 * Δ * s * Λ / ε = (Δ / ε) * (3 * s) * Λ by field_simp]
    rw [Real.log_mul (by positivity) hΛ.ne', Real.log_mul (by positivity) (by positivity)]
  have hlogΔε : 0 ≤ Real.log (Δ / ε) := Real.log_nonneg ((one_le_div hε).mpr hεΔ)
  have hlogn2 : 0 ≤ logn ^ 2 := sq_nonneg _
  have h1 : Real.log N ≤ Real.log Nsupp + Real.log Nnet := by
    rw [← Real.log_mul hNs.ne' hNn.ne']
    exact Real.log_le_log hN hNle
  have h2 : s * G * Real.log (3 * Δ * s * Λ / ε)
      ≤ (1 + K) * s * G * (Real.log (Δ / ε) + logn ^ 2) := by
    rw [hsplit]
    have hsG : 0 ≤ s * G := by positivity
    have : Real.log (Δ / ε) + Real.log (3 * s) + Real.log Λ
        ≤ (1 + K) * (Real.log (Δ / ε) + logn ^ 2) := by nlinarith
    calc s * G * (Real.log (Δ / ε) + Real.log (3 * s) + Real.log Λ)
        ≤ s * G * ((1 + K) * (Real.log (Δ / ε) + logn ^ 2)) :=
          mul_le_mul_of_nonneg_left this hsG
      _ = (1 + K) * s * G * (Real.log (Δ / ε) + logn ^ 2) := by ring
  linarith

end KASN.Theorem2

end KASN_Theorem2_Entropy

section KASN_Corollary2_Bracketing

open MeasureTheory
open scoped ENNReal

namespace KASN.Corollary2

theorem bracket_of_close {X : Type*} (g f : X → ℝ) (ε : ℝ) (h : ∀ x, |g x - f x| ≤ ε / 2) :
    ∀ x, f x - ε / 2 ≤ g x ∧ g x ≤ f x + ε / 2 := by
  intro x
  have := abs_le.mp (h x)
  constructor <;> linarith [this.1, this.2]

theorem bracket_size {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (ε : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((f x + ε / 2) - (f x - ε / 2)) ^ 2 ∂μ = ENNReal.ofReal ε ^ 2 := by
  have h : ∀ x, (f x + ε / 2) - (f x - ε / 2) = ε := fun x => by ring
  simp only [h, lintegral_const, measure_univ, mul_one]

theorem corollary2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Set (X → ℝ)) (T : Finset (X → ℝ)) (ε : ℝ)
    (hnet : ∀ g ∈ K, ∃ f ∈ T, ∀ x, |g x - f x| ≤ ε / 2) :
    ∀ g ∈ K, ∃ f ∈ T, (∀ x, f x - ε / 2 ≤ g x ∧ g x ≤ f x + ε / 2) ∧
      ∫⁻ x, ENNReal.ofReal ((f x + ε / 2) - (f x - ε / 2)) ^ 2 ∂μ = ENNReal.ofReal ε ^ 2 := by
  intro g hg
  obtain ⟨f, hf, hclose⟩ := hnet g hg
  exact ⟨f, hf, bracket_of_close g f ε hclose, bracket_size μ f ε⟩

theorem log_half (Δ ε : ℝ) : Real.log (Δ / (ε / 2)) = Real.log (2 * Δ / ε) := by
  congr 1
  ring

end KASN.Corollary2

end KASN_Corollary2_Bracketing

section KASN_Lemma5_Penalized

open Filter Asymptotics Set
open scoped Topology

namespace KASN.Lemma5

def admissible (R : ℝ → ℝ) (Δ : ℝ) : Set ℝ := {l | 0 < l ∧ R l ≤ Δ}

theorem feasible (R : ℝ → ℝ) (Δ : ℝ) (hanti : Antitone R)
    (hne : (admissible R Δ).Nonempty)
    (hcont : ContinuousWithinAt R (Ioi (sInf (admissible R Δ))) (sInf (admissible R Δ))) :
    R (sInf (admissible R Δ)) ≤ Δ := by
  set ln := sInf (admissible R Δ) with hln
  have hbdd : BddBelow (admissible R Δ) := ⟨0, fun l hl => hl.1.le⟩

  have hright : ∀ l ∈ Ioi ln, R l ≤ Δ := by
    intro l hl
    obtain ⟨s, hs, hsl⟩ := exists_lt_of_csInf_lt hne hl
    exact (hanti hsl.le).trans hs.2
  have hlim : Tendsto R (𝓝[>] ln) (𝓝 (R ln)) := hcont
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hright)

theorem slack_zero (R : ℝ → ℝ) (Δ : ℝ) (hanti : Antitone R)
    (hne : (admissible R Δ).Nonempty) (hpos : 0 < sInf (admissible R Δ))
    (hcont : ContinuousAt R (sInf (admissible R Δ))) :
    R (sInf (admissible R Δ)) = Δ := by
  set ln := sInf (admissible R Δ) with hln
  have hbdd : BddBelow (admissible R Δ) := ⟨0, fun l hl => hl.1.le⟩
  have hle : R ln ≤ Δ :=
    feasible R Δ hanti hne (hcont.continuousWithinAt)

  have hleft : ∀ᶠ l in 𝓝[<] ln, Δ ≤ R l := by
    have : ∀ᶠ l in 𝓝[<] ln, 0 < l :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hpos)
    filter_upwards [this, self_mem_nhdsWithin] with l hl0 hl
    by_contra hcon
    push Not at hcon
    have hmem : l ∈ admissible R Δ := ⟨hl0, hcon.le⟩
    have := csInf_le hbdd hmem
    exact absurd hl (not_lt.mpr this)
  have hlim : Tendsto R (𝓝[<] ln) (𝓝 (R ln)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hge : Δ ≤ R ln := ge_of_tendsto hlim hleft
  exact le_antisymm hle hge

variable {Θ : Type*}

theorem optimality (L pen : Θ → ℝ) (Θn : Set Θ) (lam Δ : ℝ) (hlam : 0 ≤ lam) (θhat : Θ)
    (hmax : ∀ θ ∈ Θn, L θ - lam * pen θ ≤ L θhat - lam * pen θhat) :
    ∀ θ ∈ Θn, pen θ ≤ Δ → L θ ≤ L θhat + lam * (Δ - pen θhat) := by
  intro θ hθ hpen
  have h := hmax θ hθ
  nlinarith [mul_le_mul_of_nonneg_left hpen hlam]

theorem optimality_projection (L pen : Θ → ℝ) (Θn : Set Θ) (lam : ℝ) (hlam : 0 ≤ lam)
    (θhat θ₀ : Θ) (hpen : 0 ≤ pen θhat) (hθ₀ : θ₀ ∈ Θn)
    (hmax : ∀ θ ∈ Θn, L θ - lam * pen θ ≤ L θhat - lam * pen θhat) :
    L θ₀ - lam * pen θ₀ ≤ L θhat := by
  have h := hmax θ₀ hθ₀
  nlinarith [mul_nonneg hlam hpen]

theorem optimality_projection_pos (L pen : Θ → ℝ) (Θn : Set Θ) (lam : ℝ) (hlam : 0 ≤ lam)
    (θhat θ₀ : Θ) (hθ₀ : θ₀ ∈ Θn)
    (hmax : ∀ θ ∈ Θn, L θ - lam * pen θ ≤ L θhat - lam * pen θhat) :
    L θ₀ - lam * max (pen θ₀ - pen θhat) 0 ≤ L θhat := by
  have h := hmax θ₀ hθ₀
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (pen θ₀ - pen θhat) 0) hlam]

open KASN

theorem tolerance_le (lam normc C sbar G : ℝ) (hlam : 0 ≤ lam)
    (hnorm : normc ≤ C * sbar * Real.sqrt G) :
    lam * normc ≤ lam * (C * sbar * Real.sqrt G) :=
  mul_le_mul_of_nonneg_left hnorm hlam

lemma tolerance_eq (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    npow (-(1 / 2)) n * (Real.log n ^ 2 * ((n : ℝ) ^ γ) ^ ((1 : ℝ) / 2))
      = logRate (γ / 2 - 1 / 2) 2 n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_mul hpos.le]
  simp only [npow, logRate]
  rw [show γ / 2 - 1 / 2 = -(1 / 2) + γ * (1 / 2) by ring, Real.rpow_add hpos]
  ring

theorem tolerance_not_bigO_deltaSq {γ : ℝ} (hγ1 : γ < 1) :
    ¬ logRate (γ / 2 - 1 / 2) 2 =O[atTop] logRate (γ - 1) 4 := by
  intro hO

  have hlo : logRate (γ - 1) 4 =o[atTop] logRate (γ / 2 - 1 / 2) 2 := by
    have h1 : (fun n : ℕ => logRate (γ - 1) 2 n * Real.log n ^ 2)
        =o[atTop] fun n => npow (γ / 2 - 1 / 2) n * Real.log n ^ 2 :=
      (logRate_isLittleO_npow 2 (by linarith)).mul_isBigO (isBigO_refl _ _)
    refine h1.congr (fun n => ?_) (fun n => ?_)
    · simp only [logRate]; ring
    · simp only [logRate, npow]
  have hfreq : ∃ᶠ n in atTop, logRate (γ - 1) 4 n ≠ 0 := by
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    unfold logRate
    positivity
  exact hlo.not_isBigO hfreq hO

theorem tolerance_not_bigO_quarter {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) :
    ¬ logRate (γ / 2 - 1 / 2) 2 =O[atTop] npow (-(1 / 2) - 2 * η) := by
  intro hO
  have hlo : npow (-(1 / 2) - 2 * η) =o[atTop] logRate (γ / 2 - 1 / 2) 2 := by
    have h1 : npow (-(1 / 2) - 2 * η) =o[atTop] npow (γ / 2 - 1 / 2) :=
      npow_isLittleO_npow (by linarith)
    refine h1.trans_isBigO ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 3, eventually_one_le_log] with n hn hlog
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [npow, logRate, Real.norm_eq_abs]
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), one_mul,
      abs_of_nonneg (by positivity)]
    have : (1 : ℝ) ≤ Real.log n ^ 2 := one_le_pow₀ hlog
    nlinarith [Real.rpow_pos_of_pos hpos (γ / 2 - 1 / 2)]
  have hfreq : ∃ᶠ n in atTop, npow (-(1 / 2) - 2 * η) n ≠ 0 := by
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Real.rpow_pos_of_pos hpos _).ne'
  exact hlo.not_isBigO hfreq hO

theorem remark_rate_not_littleO {a : ℕ} :
    ¬ logRate (-(1 / 4)) a =o[atTop] npow (-(1 / 4)) := by
  intro h
  have hb := h.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨n, hn⟩ := ((hb.and (eventually_ge_atTop 3)).and eventually_one_le_log).exists
  obtain ⟨⟨hbound, hn3⟩, hlog⟩ := hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (n : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hpos _
  have hla : 1 ≤ Real.log n ^ a := one_le_pow₀ hlog
  simp only [logRate, npow, Real.norm_eq_abs] at hbound
  rw [abs_of_nonneg (by positivity), abs_of_pos hp] at hbound
  nlinarith

theorem tolerance_bigO_of_small_penalty (γ κ K : ℝ) (hκ : 0 ≤ κ)
    (lam sbar : ℕ → ℝ)
    (hlam : ∀ᶠ n in atTop, 0 ≤ lam n ∧ lam n ≤ κ * logRate (γ / 2 - 1) 2 n)
    (hs : ∀ᶠ n in atTop, 0 ≤ sbar n ∧ sbar n ≤ K * Real.log n ^ 2) :
    (fun n : ℕ => lam n * (sbar n * Real.sqrt ((n : ℝ) ^ γ))) =O[atTop] logRate (γ - 1) 4 := by
  refine IsBigO.of_bound (κ * K) ?_
  filter_upwards [hlam, hs, eventually_ge_atTop 1] with n hl hsb hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt ((n : ℝ) ^ γ) = (n : ℝ) ^ (γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]; ring_nf
  rw [hsq, Real.norm_eq_abs, Real.norm_eq_abs]
  have hnγ : 0 ≤ (n : ℝ) ^ (γ / 2) := (Real.rpow_pos_of_pos hpos _).le
  rw [abs_of_nonneg (mul_nonneg hl.1 (mul_nonneg hsb.1 hnγ))]
  rw [abs_of_nonneg (logRate_nonneg _ _ hn)]
  have key : κ * logRate (γ / 2 - 1) 2 n * (K * Real.log n ^ 2 * (n : ℝ) ^ (γ / 2))
      = κ * K * logRate (γ - 1) 4 n := by
    simp only [logRate]
    rw [show γ - 1 = (γ / 2 - 1) + γ / 2 by ring, Real.rpow_add hpos]
    ring
  calc lam n * (sbar n * (n : ℝ) ^ (γ / 2))
      ≤ κ * logRate (γ / 2 - 1) 2 n * (K * Real.log n ^ 2 * (n : ℝ) ^ (γ / 2)) := by
        apply mul_le_mul hl.2 _ (mul_nonneg hsb.1 hnγ)
          (mul_nonneg hκ (logRate_nonneg _ _ hn))
        exact mul_le_mul_of_nonneg_right hsb.2 hnγ
    _ = κ * K * logRate (γ - 1) 4 n := key

end KASN.Lemma5

end KASN_Lemma5_Penalized

section KASN_Theorem3_Rate

open Filter Asymptotics MeasureTheory
open scoped ENNReal

namespace KASN.Theorem3

open KASN

theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hs : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq hs

lemma npow_sq (e : ℝ) (n : ℕ) : npow e n ^ 2 = npow (2 * e) n := by
  simp only [npow]
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  ring_nf

theorem termI {γ η : ℝ} (hγ : 0 < γ) (hη : η < (1 - 2 * γ) / 4) (C : ℝ) :
    (fun n => C * logRate ((γ - 1) / 2 - 1) 2 n) =o[atTop] fun n => npow (-(1 / 4) - η) n ^ 2 := by
  have h := (logRate_isLittleO_npow 2 (show (γ - 1) / 2 - 1 < 2 * (-(1 / 4) - η) by linarith))
  exact (h.const_mul_left C).congr_right fun n => (npow_sq _ n).symm

theorem termII {γ η : ℝ} (hη : η < (1 - 2 * γ) / 4) (C : ℝ) :
    (fun n => C * logRate ((γ - 1) / 2) 2 n * npow (-(1 / 4) - η) n)
      =o[atTop] fun n => npow (-(1 / 4) - η) n ^ 2 := by
  have h := (logRate_isLittleO_npow 2
    (show (γ - 1) / 2 + (-(1 / 4) - η) < 2 * (-(1 / 4) - η) by linarith))
  refine ((h.const_mul_left C).congr' ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [logRate, npow]
    rw [Real.rpow_add hpos]
    ring
  · exact Eventually.of_forall fun n => (npow_sq _ n).symm

theorem entropy_condition {γ η : ℝ} (hγ : 0 < γ) (hη2 : η < (1 - 2 * γ) / 4)
    (CI CII C3 : ℝ) (hC3 : 0 < C3) (integral : ℕ → ℝ)
    (hint : ∀ᶠ n in atTop, integral n
      ≤ CI * logRate ((γ - 1) / 2 - 1) 2 n + CII * logRate ((γ - 1) / 2) 2 n * npow (-(1 / 4) - η) n) :
    ∀ᶠ n in atTop, integral n ≤ C3 * npow (-(1 / 4) - η) n ^ 2 := by
  have hsum := (termI hγ hη2 CI).add (termII hη2 CII)
  filter_upwards [hint, hsum.bound hC3] with n hn hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (npow (-(1 / 4) - η) n))] at hb
  exact hn.trans ((le_abs_self _).trans hb)

theorem fixed_point_rate {γ η : ℝ} (hγ : γ < 1 / 2) (hη : η < (1 - 2 * γ) / 4) :
    logRate ((γ - 1) / 2) 2 =o[atTop] npow (-(1 / 4)) ∧
      logRate ((γ - 1) / 2) 2 =O[atTop] npow (-(1 / 4) - η) :=
  ⟨logRate_isLittleO_npow 2 (by linarith), (logRate_isLittleO_npow 2 (by linarith)).isBigO⟩

theorem theorem3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {γ η : ℝ} (hγ : 0 < γ)
    (hη0 : 0 < η) (hη2 : η < (1 - 2 * γ) / 4)
    (err : ℕ → Ω → ℝ) (integral : ℕ → ℝ) (CI CII C3 : ℝ) (hC3 : 0 < C3)

    (hint : ∀ᶠ n in atTop, integral n
      ≤ CI * logRate ((γ - 1) / 2 - 1) 2 n + CII * logRate ((γ - 1) / 2) 2 n * npow (-(1 / 4) - η) n)

    (hCS : (∀ᶠ n in atTop, integral n ≤ C3 * npow (-(1 / 4) - η) n ^ 2) →
      IsBigOP μ err (npow (-(1 / 4) - η))) :
    IsBigOP μ err (npow (-(1 / 4) - η)) ∧ IsLittleOP μ err (npow (-(1 / 4))) := by
  have hbig := hCS (entropy_condition hγ hη2 CI CII C3 hC3 integral hint)
  exact ⟨hbig, hbig.isLittleOP_of_isLittleO (npow_isLittleO_npow (by linarith))⟩

end KASN.Theorem3

end KASN_Theorem3_Rate

section KASN_Corollary3_TotalRate

open Filter Asymptotics MeasureTheory

namespace KASN.Corollary3

open KASN

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem corollary3 (E S : ℕ → Ω → ℝ) (a r : ℕ → ℝ) (htri : ∀ n ω, |E n ω| ≤ |S n ω| + |a n|)
    (hS : IsLittleOP μ S r) (ha : a =o[atTop] r) : IsLittleOP μ E r := by
  have hS' : IsLittleOP μ (fun n ω => |S n ω|) r :=
    hS.of_le_mul zero_le_one (Eventually.of_forall fun n ω => by simp)
  have ha' : IsLittleOP μ (fun n _ => |a n|) r := isLittleOP_of_isLittleO ha.abs_left
  have hsum := hS'.add ha'
  refine hsum.of_le_mul zero_le_one (Eventually.of_forall fun n ω => ?_)
  rw [one_mul, abs_of_nonneg (add_nonneg (abs_nonneg (S n ω)) (abs_nonneg (a n)))]
  exact htri n ω

theorem total_rate (E S : ℕ → Ω → ℝ) (a : ℕ → ℝ) (htri : ∀ n ω, |E n ω| ≤ |S n ω| + |a n|)
    (hS : IsLittleOP μ S (npow (-(1 / 4)))) (ha : a =o[atTop] npow (-(1 / 4))) :
    IsLittleOP μ E (npow (-(1 / 4))) :=
  corollary3 E S a _ htri hS ha

end KASN.Corollary3

end KASN_Corollary3_TotalRate

section KASN_Theorem4_Normality

open Filter Asymptotics MeasureTheory
open scoped ENNReal Topology

namespace KASN.Theorem4

open KASN

theorem representer_rate {m γ ηv : ℝ} (hηv : ηv < (m + 1) * γ - 1 / 4) :
    logRate (-(m + 1) * γ) 2 =O[atTop] npow (-(1 / 4) - ηv) :=
  (logRate_isLittleO_npow 2 (by nlinarith)).isBigO

theorem B2_bound {a b ε : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ ε) (hb : b ≤ ε) :
    (1 / 2) * (a + b) ^ 2 ≤ 2 * ε ^ 2 := by nlinarith

theorem B3_rate {η ηv : ℝ} (hη : η ≤ ηv) {n : ℕ} (hn : 1 ≤ n) :
    npow (-(1 / 4) - η) n * npow (-(1 / 4) - ηv) n ≤ npow (-(1 / 4) - η) n ^ 2 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hpos _).le
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem B4_rate {η ηv : ℝ} (hη : η ≤ ηv) (hη4 : η ≤ 1 / 4) {n : ℕ} (hn : 1 ≤ n) :
    npow (-(1 / 2)) n * npow (-(1 / 4) - ηv) n ≤ npow (-(1 / 4) - η) n ^ 2 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [npow]
  rw [← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)

theorem mixing_series_summable (β : ℕ → ℝ) (β₀ c κ : ℝ) (hβ₀ : 0 ≤ β₀) (hc : 0 < c) (hκ : 2 < κ)
    (hβ0 : ∀ j, 0 ≤ β j) (hβ : ∀ j, β j ≤ β₀ * Real.exp (-c * j)) :
    Summable fun j => β j ^ (1 - 2 / κ) := by
  have ha : 0 < 1 - 2 / κ := by
    have : 2 / κ < 1 := (div_lt_one (by linarith)).mpr hκ
    linarith
  set a := 1 - 2 / κ
  set q := Real.exp (-c * a) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    nlinarith
  have hgeom : Summable fun j : ℕ => β₀ ^ a * q ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (hβ0 j) _) (fun j => ?_) hgeom
  calc β j ^ a ≤ (β₀ * Real.exp (-c * j)) ^ a := Real.rpow_le_rpow (hβ0 j) (hβ j) ha.le
    _ = β₀ ^ a * q ^ j := by
        rw [Real.mul_rpow hβ₀ (Real.exp_pos _).le, ← Real.exp_mul, hq, ← Real.exp_natCast_mul]
        congr 2
        ring

theorem theorem4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η ηv : ℝ}
    (hη : η ≤ ηv) (hη4 : η ≤ 1 / 4)
    (B1 B5 Normality : Prop) (hB1 : B1) (hB5 : B5)
    (B4term : ℕ → Ω → ℝ)

    (hdav : IsBigOP μ B4term (fun n => npow (-(1 / 2)) n * npow (-(1 / 4) - ηv) n))

    (hCS : B1 → (∀ᶠ n in atTop, npow (-(1 / 4) - η) n * npow (-(1 / 4) - ηv) n
        ≤ npow (-(1 / 4) - η) n ^ 2) →
      IsBigOP μ B4term (fun n => npow (-(1 / 4) - η) n ^ 2) → B5 → Normality) :
    Normality := by
  have hB3 : ∀ᶠ n in atTop, npow (-(1 / 4) - η) n * npow (-(1 / 4) - ηv) n
      ≤ npow (-(1 / 4) - η) n ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact B3_rate hη hn
  have hB4 : IsBigOP μ B4term (fun n => npow (-(1 / 4) - η) n ^ 2) := by
    refine hdav.trans_isBigO (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by simp only [npow]; positivity), abs_of_nonneg (sq_nonneg _)]
    exact B4_rate hη hη4 hn
  exact hCS hB1 hB3 hB4 hB5

end KASN.Theorem4

end KASN_Theorem4_Normality

section KASN_Lemma6_Interpolation

namespace KASN.Lemma6

theorem lemma6 (m : ℝ) (hm : 0 < m) (x y S S' D K cp Cp : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hS : 0 ≤ S) (hD : 0 ≤ D) (hK : 0 ≤ K) (hcp : 0 < cp)
    (hCp : 0 ≤ Cp)
    (hGN : S' ≤ K * S ^ (m / (m + 1)) * (D ^ 2 + S) ^ (1 / (m + 1)))
    (htrans1 : S ≤ x ^ 2 / cp) (htrans2 : y ^ 2 ≤ Cp * S') :
    y ≤ Real.sqrt (Cp * K / min cp 1) * x ^ (m / (m + 1)) * (D + x) ^ (1 / (m + 1)) := by
  set a := m / (m + 1) with ha
  set b := 1 / (m + 1) with hb
  have hm1 : 0 < m + 1 := by linarith
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : a + b = 1 := by rw [ha, hb]; field_simp
  set c := min cp 1 with hc
  have hc0 : 0 < c := lt_min hcp one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hccp : c ≤ cp := min_le_left _ _

  have hS1 : S ≤ x ^ 2 / c := htrans1.trans (div_le_div_of_nonneg_left (sq_nonneg x) hc0 hccp)
  have hS2 : D ^ 2 + S ≤ (D + x) ^ 2 / c := by
    have h1 : D ^ 2 ≤ D ^ 2 / c := le_div_self (sq_nonneg D) hc0 hc1
    have h2 : D ^ 2 / c + x ^ 2 / c ≤ (D + x) ^ 2 / c := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hc0.le
    linarith

  have hP1 : S ^ a ≤ (x ^ 2 / c) ^ a := Real.rpow_le_rpow hS hS1 ha0
  have hP2 : (D ^ 2 + S) ^ b ≤ ((D + x) ^ 2 / c) ^ b :=
    Real.rpow_le_rpow (by positivity) hS2 hb0

  have hcoll : (x ^ 2 / c) ^ a * ((D + x) ^ 2 / c) ^ b
      = (x ^ a * (D + x) ^ b) ^ 2 / c := by
    rw [Real.div_rpow (sq_nonneg x) hc0.le, Real.div_rpow (sq_nonneg _) hc0.le]
    have hxa : (x ^ 2) ^ a = (x ^ a) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx]
      ring_nf
    have hDb : ((D + x) ^ 2) ^ b = ((D + x) ^ b) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      ring_nf
    have hcab : c ^ a * c ^ b = c := by rw [← Real.rpow_add hc0, hab, Real.rpow_one]
    rw [hxa, hDb, div_mul_div_comm, hcab, mul_pow]

  have hy2 : y ^ 2 ≤ Cp * K / c * (x ^ a * (D + x) ^ b) ^ 2 := by
    calc y ^ 2 ≤ Cp * S' := htrans2
      _ ≤ Cp * (K * S ^ a * (D ^ 2 + S) ^ b) := mul_le_mul_of_nonneg_left hGN hCp
      _ ≤ Cp * (K * (x ^ 2 / c) ^ a * ((D + x) ^ 2 / c) ^ b) := by
          gcongr
      _ = Cp * K / c * (x ^ a * (D + x) ^ b) ^ 2 := by
          rw [mul_assoc K, hcoll]
          ring

  have hR : 0 ≤ x ^ a * (D + x) ^ b := by positivity
  calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy).symm
    _ ≤ Real.sqrt (Cp * K / c * (x ^ a * (D + x) ^ b) ^ 2) := Real.sqrt_le_sqrt hy2
    _ = Real.sqrt (Cp * K / c) * (x ^ a * (D + x) ^ b) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR]
    _ = Real.sqrt (Cp * K / c) * x ^ a * (D + x) ^ b := by ring

end KASN.Lemma6

end KASN_Lemma6_Interpolation

section KASN_Proposition1_DML

open Filter Asymptotics MeasureTheory

namespace KASN.Proposition1

open KASN

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma npow_quarter_sq {n : ℕ} (hn : 1 ≤ n) :
    npow (-(1 / 4)) n * npow (-(1 / 4)) n = npow (-(1 / 2)) n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [npow]
  rw [← Real.rpow_add hpos]
  norm_num

theorem product_rate (Eg Em : ℕ → Ω → ℝ) (hg : IsLittleOP μ Eg (npow (-(1 / 4))))
    (hm : IsLittleOP μ Em (npow (-(1 / 4)))) :
    IsLittleOP μ (fun n ω => Eg n ω * Em n ω) (npow (-(1 / 2))) := by
  refine (hg.mul hm).trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [npow_quarter_sq hn, one_mul]

theorem proposition1 (Eg Em : ℕ → Ω → ℝ) (Normality : Prop)
    (hg : IsLittleOP μ Eg (npow (-(1 / 4)))) (hm : IsLittleOP μ Em (npow (-(1 / 4))))

    (hDML : IsLittleOP μ (fun n ω => Eg n ω * Em n ω) (npow (-(1 / 2))) → Normality) :
    Normality :=
  hDML (product_rate Eg Em hg hm)

end KASN.Proposition1

end KASN_Proposition1_DML

section KASN_Proposition2_AvgDerivative

open Filter Asymptotics MeasureTheory

namespace KASN.Proposition2

open KASN

theorem exponent_iff {m γ : ℝ} (hm : 0 < m) :
    (γ - 1) / 2 * (m / (m + 1)) + γ / 2 < 0 ↔ γ < m / (2 * m + 1) := by
  have hm1 : 0 < m + 1 := by linarith
  have h2m : 0 < 2 * m + 1 := by linarith
  have key : (γ - 1) / 2 * (m / (m + 1)) + γ / 2 = (γ * (2 * m + 1) - m) / (2 * (m + 1)) := by
    field_simp
    ring
  rw [key, div_neg_iff, lt_div_iff₀ h2m]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith
    · linarith
  · intro h
    right
    constructor <;> linarith

theorem E4_nonempty {m : ℝ} (hm : 1 ≤ m) : 1 / (4 * (m + 1)) < m / (2 * m + 1) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem termIII {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m γ : ℝ} (hm : 0 < m)
    (hγ : γ < m / (2 * m + 1)) (c : ℕ) (T : ℕ → Ω → ℝ)
    (hT : IsBigOP μ T (logRate ((γ - 1) / 2 * (m / (m + 1)) + γ / 2) c)) :
    IsLittleOP μ T (npow 0) :=
  hT.isLittleOP_of_isLittleO (logRate_isLittleO_npow c ((exponent_iff hm).mpr hγ))

end KASN.Proposition2

end KASN_Proposition2_AvgDerivative

section KASN_Proposition3_NLODML

open Filter Asymptotics
open scoped Topology

namespace KASN.Proposition3

theorem pointwise_interp {t M q : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (hq : 2 ≤ q) :
    t ^ q ≤ M ^ (q - 2) * t ^ (2 : ℝ) := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), mul_zero]
  · have hsplit : t ^ q = t ^ (q - 2) * t ^ (2 : ℝ) := by
      rw [← Real.rpow_add hpos]; ring_nf
    rw [hsplit]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht _)
    exact Real.rpow_le_rpow ht htM (by linarith)

theorem interp_tendsto {q B : ℝ} (hq : 2 < q) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (2 * B) ^ (1 - 2 / q) * δ n ^ (2 / q)) atTop (𝓝 0) := by
  have hexp : 0 < 2 / q := by positivity
  have hcont : Tendsto (fun x : ℝ => x ^ (2 / q)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 / q))) :=
    (Real.continuousAt_rpow_const 0 (2 / q) (Or.inr hexp.le)).tendsto
  rw [Real.zero_rpow hexp.ne'] at hcont
  simpa using (hcont.comp hδ).const_mul ((2 * B) ^ (1 - 2 / q))

theorem interp_tendsto_growing {q K : ℝ} (hq : 2 < q) (hK : 0 ≤ K) (a : ℕ) (B δ : ℕ → ℝ)
    (hB : ∀ᶠ n in atTop, 0 ≤ B n ∧ B n ≤ K * Real.log n ^ a)
    (hδ : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ KASN.npow (-(1 / 4)) n) :
    Tendsto (fun n => (2 * B n) ^ (1 - 2 / q) * δ n ^ (2 / q)) atTop (𝓝 0) := by
  set p := 1 - 2 / q with hp
  have hp0 : 0 ≤ p := by
    have : 2 / q < 1 := (div_lt_one (by linarith)).mpr hq
    linarith
  have he : 0 < 2 / q := by positivity
  set c := (1 / 4) * (2 / q) with hc
  have hc0 : 0 < c := by positivity
  have hlim : Tendsto (fun x : ℝ => Real.log x ^ ((a : ℝ) * p) * x ^ (-c)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((a : ℝ) * p) hc0).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, div_eq_mul_inv]
  have hlimN : Tendsto (fun n : ℕ => (2 * K) ^ p * (Real.log n ^ ((a : ℝ) * p) * (n : ℝ) ^ (-c)))
      atTop (𝓝 0) := by
    have := (hlim.comp tendsto_natCast_atTop_atTop).const_mul ((2 * K) ^ p)
    rw [mul_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimN ?_ ?_
  · filter_upwards [hB, hδ] with n hBn hδn
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hBn.1]) _) (Real.rpow_nonneg hδn.1 _)
  · filter_upwards [hB, hδ, eventually_ge_atTop 1] with n hBn hδn hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h2K : 0 ≤ 2 * K := by linarith
    have h1 : (2 * B n) ^ p ≤ (2 * K) ^ p * Real.log n ^ ((a : ℝ) * p) := by
      calc (2 * B n) ^ p ≤ (2 * K * Real.log n ^ a) ^ p :=
            Real.rpow_le_rpow (by linarith [hBn.1]) (by linarith [hBn.2]) hp0
        _ = (2 * K) ^ p * Real.log n ^ ((a : ℝ) * p) := by
            rw [Real.mul_rpow h2K (pow_nonneg hlog a), ← Real.rpow_natCast (Real.log n) a,
              ← Real.rpow_mul hlog]
    have h2 : δ n ^ (2 / q) ≤ (n : ℝ) ^ (-c) := by
      calc δ n ^ (2 / q) ≤ (KASN.npow (-(1 / 4)) n) ^ (2 / q) :=
            Real.rpow_le_rpow hδn.1 hδn.2 he.le
        _ = (n : ℝ) ^ (-c) := by
            simp only [KASN.npow]
            rw [← Real.rpow_mul hpos.le, hc]
            congr 1
            ring
    calc (2 * B n) ^ p * δ n ^ (2 / q)
        ≤ ((2 * K) ^ p * Real.log n ^ ((a : ℝ) * p)) * (n : ℝ) ^ (-c) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hδn.1 _)
            (mul_nonneg (Real.rpow_nonneg h2K _) (Real.rpow_nonneg hlog _))
      _ = (2 * K) ^ p * (Real.log n ^ ((a : ℝ) * p) * (n : ℝ) ^ (-c)) := by ring

def blockOf (n K t : ℕ) : ℕ := min (t / (n / K)) (K - 1)

def qc (n K k : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun t => k + 2 ≤ blockOf n K t ∨ blockOf n K t + 2 ≤ k

theorem qc_card_ge (n K k : ℕ) (hK : 4 ≤ K) (hn : K ≤ n) :
    (K - 3) * (n / K) ≤ (qc n K k).card := by
  set Tb := n / K with hTb
  have hTb1 : 1 ≤ Tb := (Nat.one_le_div_iff (by omega)).mpr hn
  have hKTb : K * Tb ≤ n := by rw [hTb]; exact Nat.mul_div_le n K

  set Jset := (Finset.range K).filter fun j => k + 2 ≤ j ∨ j + 2 ≤ k with hJ
  have hJcard : K - 3 ≤ Jset.card := by
    have hsplit : Jset.card
        + ((Finset.range K).filter fun j => ¬(k + 2 ≤ j ∨ j + 2 ≤ k)).card = K := by
      rw [hJ]
      exact (Finset.card_filter_add_card_filter_not (s := Finset.range K) _).trans
        (Finset.card_range K)
    have hnear : ((Finset.range K).filter fun j => ¬(k + 2 ≤ j ∨ j + 2 ≤ k)).card ≤ 3 := by
      have hsub : ((Finset.range K).filter fun j => ¬(k + 2 ≤ j ∨ j + 2 ≤ k))
          ⊆ Finset.Icc (k - 1) (k + 1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, not_or, not_le] at hj
        simp only [Finset.mem_Icc]
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      omega
    omega

  have hmaps : ∀ p ∈ Jset ×ˢ Finset.range Tb, p.1 * Tb + p.2 ∈ qc n K k := by
    rintro ⟨j, i⟩ hp
    simp only [Finset.mem_product, hJ, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hjK, hfar⟩, hi⟩ := hp
    have hdiv : (j * Tb + i) / Tb = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
    have hblock : blockOf n K (j * Tb + i) = j := by
      simp only [blockOf, ← hTb, hdiv]
      omega
    simp only [qc, Finset.mem_filter, Finset.mem_range, hblock]
    refine ⟨?_, hfar⟩
    have : j * Tb + i < (j + 1) * Tb := by nlinarith
    have : (j + 1) * Tb ≤ K * Tb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * Tb + p.2) (Jset ×ˢ Finset.range Tb : Finset _) := by
    rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
    simp only at heq
    have h1 : (j * Tb + i) / Tb = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp.2, zero_add]
    have h2 : (j' * Tb + i') / Tb = j' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp'.2, zero_add]
    have hj : j = j' := by rw [← h1, ← h2, heq]
    subst hj
    simp only [Prod.mk.injEq, true_and]
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  calc (K - 3) * Tb ≤ Jset.card * Tb := Nat.mul_le_mul_right _ hJcard
    _ ≤ (qc n K k).card := hcard

theorem qc_example : (qc 9 4 2).card = 2 := by decide

theorem paper_bound_fails : ¬ (9 * (4 - 3) / 4 : ℝ) ≤ (qc 9 4 2).card := by
  rw [qc_example]
  norm_num

end KASN.Proposition3

end KASN_Proposition3_NLODML

section KASN_AppendixA4_EarlyStopping

open Filter Asymptotics MeasureTheory

namespace KASN.AppendixA4

open KASN

lemma sqrt_npow_half {n : ℕ} : Real.sqrt (npow (-(1 / 2)) n) = npow (-(1 / 4)) n := by
  simp only [npow]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem sqrt_tolerance (tol : ℕ → ℝ) (h0 : ∀ n, 0 ≤ tol n) (h : tol =o[atTop] npow (-(1 / 2))) :
    (fun n => Real.sqrt (tol n)) =o[atTop] npow (-(1 / 4)) := by
  have hs := sqrt_isLittleO_sqrt h0 (fun n => (Real.rpow_nonneg (Nat.cast_nonneg n) _)) h
  exact hs.congr_right fun n => sqrt_npow_half

theorem early_stopping {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Etilde : ℕ → Ω → ℝ) (tol δ a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ tol n) (hδ0 : ∀ n, 0 ≤ δ n)
    (htol : tol =o[atTop] npow (-(1 / 2))) (hδ : δ =o[atTop] npow (-(1 / 4)))
    (ha : a =o[atTop] npow (-(1 / 4)))
    (hCS : IsBigOP μ Etilde fun n => max (δ n) (Real.sqrt (tol n)) + |a n|) :
    IsLittleOP μ Etilde (npow (-(1 / 4))) := by
  have hsum : (fun n => δ n + Real.sqrt (tol n) + |a n|) =o[atTop] npow (-(1 / 4)) :=
    (hδ.add (sqrt_tolerance tol h0 htol)).add ha.abs_left
  have hrate : (fun n => max (δ n) (Real.sqrt (tol n)) + |a n|) =o[atTop] npow (-(1 / 4)) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) hsum
    have hs := Real.sqrt_nonneg (tol n)
    have hmax : max (δ n) (Real.sqrt (tol n)) ≤ δ n + Real.sqrt (tol n) :=
      max_le (by linarith) (by linarith [hδ0 n])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (add_nonneg (le_max_of_le_left (hδ0 n)) (abs_nonneg (a n))),
      abs_of_nonneg (add_nonneg (add_nonneg (hδ0 n) hs) (abs_nonneg (a n)))]
    linarith
  exact hCS.isLittleOP_of_isLittleO hrate

end KASN.AppendixA4

end KASN_AppendixA4_EarlyStopping

section KASN_Theorem5_SpecificationTest

open Filter Asymptotics MeasureTheory Matrix
open scoped ENNReal

namespace KASN.Theorem5

open KASN

theorem window_iff {m γ : ℝ} (hm : 0 ≤ m) :
    max (2 * γ) (2 - 4 * (m + 1) * γ) < 1 ↔ 1 / (4 * (m + 1)) < γ ∧ γ < 1 / 2 := by
  have hm1 : 0 < 4 * (m + 1) := by linarith
  rw [max_lt_iff, div_lt_iff₀ hm1]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem window_min {m γ : ℝ} (hm : 0 ≤ m) :
    2 / (2 * m + 3) ≤ max (2 * γ) (2 - 4 * (m + 1) * γ) := by
  have h : 0 < 2 * m + 3 := by linarith
  rw [div_le_iff₀ h]
  rcases le_total γ (1 / (2 * m + 3)) with hγ | hγ
  · rw [le_div_iff₀ h] at hγ
    have hprod := mul_le_mul_of_nonneg_left hγ (by linarith : (0 : ℝ) ≤ 4 * (m + 1))
    have : 2 ≤ (2 - 4 * (m + 1) * γ) * (2 * m + 3) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le)
  · rw [div_le_iff₀ h] at hγ
    have : 2 ≤ 2 * γ * (2 * m + 3) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.le)

theorem window_widest {m : ℝ} (hm : 0 ≤ m) :
    max (2 * (1 / (2 * m + 3))) (2 - 4 * (m + 1) * (1 / (2 * m + 3))) = 2 / (2 * m + 3) := by
  have h : (2 * m + 3) ≠ 0 := by linarith
  have h1 : 2 * (1 / (2 * m + 3)) = 2 / (2 * m + 3) := by ring
  have h2 : 2 - 4 * (m + 1) * (1 / (2 * m + 3)) = 2 / (2 * m + 3) := by
    field_simp
    ring
  rw [h1, h2, max_self]

theorem window_nonempty {e : ℝ} (h : e < 1) :
    ∃ c : ℝ, (fun n => npow e n * Real.log n ^ 8) =o[atTop] npow c ∧
      (fun n => npow c n * Real.log (npow c n)) =o[atTop] npow 1 := by
  refine ⟨(e + 1) / 2, logRate_isLittleO_npow 8 (by linarith), ?_⟩
  have h2 := (logRate_isLittleO_npow 1 (show (e + 1) / 2 < 1 by linarith)).const_mul_left
    ((e + 1) / 2)
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [logRate, npow]
  rw [Real.log_rpow hpos]
  ring

theorem window_empty {e : ℝ} (h : 1 ≤ e) (q : ℕ → ℝ) (hq : q =o[atTop] npow 1) :
    ¬ (fun n => npow e n * Real.log n ^ 8) =o[atTop] q := by
  intro hR3
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlow : npow 1 =O[atTop] fun n => npow e n * Real.log n ^ 8 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1, hlog] with n hn hl
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : npow 1 n ≤ npow e n := Real.rpow_le_rpow_of_exponent_le h1 h
    have hl8 : 1 ≤ Real.log n ^ 8 := one_le_pow₀ hl
    have he0 : 0 ≤ npow e n := by simp only [npow]; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by simp only [npow]; positivity),
      abs_of_nonneg (mul_nonneg he0 (by positivity))]
    calc npow 1 n ≤ npow e n := hpow
      _ = npow e n * 1 := (mul_one _).symm
      _ ≤ npow e n * Real.log n ^ 8 := mul_le_mul_of_nonneg_left hl8 he0
  have hcontra := (hlow.trans_isLittleO hR3).trans hq
  refine isLittleO_irrefl ?_ hcontra
  refine (eventually_ge_atTop 1).frequently.mono fun n hn => ?_
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (Real.rpow_pos_of_pos hpos _).ne'

theorem quarter_rate_insufficient (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n)
    (hq : q =o[atTop] fun n => (n : ℝ)) :
    ¬ npow (1 / 2) =o[atTop] fun n => Real.sqrt (q n) := by
  intro h
  have hs := sqrt_isLittleO_sqrt hq0 (fun n => Nat.cast_nonneg n) hq
  have hs' : (fun n => Real.sqrt (q n)) =o[atTop] npow (1 / 2) :=
    hs.congr_right fun n => by simp only [npow]; rw [Real.sqrt_eq_rpow]
  refine isLittleO_irrefl ?_ (h.trans hs')
  refine (eventually_ge_atTop 1).frequently.mono fun n hn => ?_
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (Real.rpow_pos_of_pos hpos _).ne'

lemma npow_mul_log_sq (a : ℝ) (n : ℕ) :
    (npow a n * Real.log n ^ 4) ^ 2 = npow (2 * a) n * Real.log n ^ 8 := by
  simp only [npow]
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  ring_nf

theorem first_stage_rate {m γ : ℝ} (q τ : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hR3 : (fun n => npow (max (2 * γ) (2 - 4 * (m + 1) * γ)) n * Real.log n ^ 8) =o[atTop] q)
    (hR4 : (fun n : ℕ => (n : ℝ) * τ n) =o[atTop] fun n : ℕ => Real.sqrt (q n)) :
    (fun n : ℕ => (npow γ n + npow (1 - 2 * (m + 1) * γ) n) * Real.log n ^ 4 + n * τ n)
      =o[atTop] fun n => Real.sqrt (q n) := by
  have key : ∀ a : ℝ, 2 * a ≤ max (2 * γ) (2 - 4 * (m + 1) * γ) →
      (fun n => npow a n * Real.log n ^ 4) =o[atTop] fun n => Real.sqrt (q n) := by
    intro a ha
    have hsq : (fun n => npow (2 * a) n * Real.log n ^ 8) =o[atTop] q := by
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hR3
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (by simp only [npow]; positivity),
        abs_of_nonneg (by simp only [npow]; positivity)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 ha) (by positivity)
    have hs := sqrt_isLittleO_sqrt (fun n => by simp only [npow]; positivity) hq hsq
    refine hs.congr_left fun n => ?_
    rw [← npow_mul_log_sq]
    exact Real.sqrt_sq (by simp only [npow]; positivity)
  have h1 := key γ (le_max_left _ _)
  have h2 := key (1 - 2 * (m + 1) * γ) (by
    have := le_max_right (2 * γ) (2 - 4 * (m + 1) * γ); linarith)
  exact ((h1.add h2).congr_left fun n => by simp only [add_mul]).add hR4

section Projection

variable {T q : ℕ}

def proj (B : Matrix (Fin T) (Fin q) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  B * (Bᵀ * B)⁻¹ * Bᵀ

theorem proj_symm (B : Matrix (Fin T) (Fin q) ℝ) : (proj B)ᵀ = proj B := by
  simp only [proj, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

theorem proj_idem (B : Matrix (Fin T) (Fin q) ℝ) (h : IsUnit (Bᵀ * B).det) :
    proj B * proj B = proj B := by
  simp only [proj]
  calc B * (Bᵀ * B)⁻¹ * Bᵀ * (B * (Bᵀ * B)⁻¹ * Bᵀ)
      = B * ((Bᵀ * B)⁻¹ * (Bᵀ * B)) * (Bᵀ * B)⁻¹ * Bᵀ := by simp only [Matrix.mul_assoc]
    _ = B * (Bᵀ * B)⁻¹ * Bᵀ := by rw [nonsing_inv_mul _ h, Matrix.mul_one]

theorem proj_trace (B : Matrix (Fin T) (Fin q) ℝ) (h : IsUnit (Bᵀ * B).det) :
    trace (proj B) = q := by
  simp only [proj]
  rw [trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ h, trace_one, Fintype.card_fin]

end Projection

section QuadraticForms

variable {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)

def offQuad (x y : ι → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ y) - ∑ t, x t * P t t * y t

theorem offQuad_eq_sum [DecidableEq ι] (x y : ι → ℝ) :
    offQuad P x y = ∑ s, ∑ t, if s = t then 0 else x s * P s t * y t := by
  have h : ∀ s, (∑ t, if s = t then 0 else x s * P s t * y t)
      = x s * (P *ᵥ y) s - x s * P s s * y s := by
    intro s
    have h1 : ∀ t, (if s = t then (0 : ℝ) else x s * P s t * y t)
        = x s * P s t * y t - if s = t then x s * P s t * y t else 0 := by
      intro t
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_sub_distrib, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ s)]
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_sub_distrib, offQuad]
  simp only [dotProduct]

variable {P}

theorem diag_eq_sum_sq (hs : Pᵀ = P) (hi : P * P = P) (t : ι) : P t t = ∑ s, P t s ^ 2 := by
  conv_lhs => rw [← hi]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : P s t = P t s := by
    have := congrFun (congrFun hs t) s
    rwa [transpose_apply] at this
  rw [h, sq]

theorem diag_nonneg (hs : Pᵀ = P) (hi : P * P = P) (t : ι) : 0 ≤ P t t := by
  rw [diag_eq_sum_sq hs hi t]
  exact Finset.sum_nonneg fun s _ => sq_nonneg _

theorem diag_le_one (hs : Pᵀ = P) (hi : P * P = P) (t : ι) : P t t ≤ 1 := by
  have h1 : P t t ^ 2 ≤ P t t := by
    calc P t t ^ 2 ≤ ∑ s, P t s ^ 2 :=
          Finset.single_le_sum (f := fun s => P t s ^ 2) (fun s _ => sq_nonneg _)
            (Finset.mem_univ t)
      _ = P t t := (diag_eq_sum_sq hs hi t).symm
  nlinarith [diag_nonneg hs hi t]

theorem quad_eq_norm (hs : Pᵀ = P) (hi : P * P = P) (x : ι → ℝ) :
    x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  calc x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ ((Pᵀ * P) *ᵥ x) := by rw [hs, hi]
    _ = x ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ x)) := by rw [mulVec_mulVec]
    _ = (x ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ x) := dotProduct_mulVec _ _ _
    _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [vecMul_transpose]

theorem quad_nonneg (hs : Pᵀ = P) (hi : P * P = P) (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  rw [quad_eq_norm hs hi x]
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem quad_le_self [DecidableEq ι] (hs : Pᵀ = P) (hi : P * P = P) (x : ι → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := by
  have hQs : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hs]
  have hQi : (1 - P) * (1 - P) = 1 - P := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hi]
    abel
  have h := quad_nonneg hQs hQi x
  rw [sub_mulVec, one_mulVec, dotProduct_sub] at h
  linarith

theorem offQuad_abs_le [DecidableEq ι] (hs : Pᵀ = P) (hi : P * P = P) (x : ι → ℝ) :
    |offQuad P x x| ≤ x ⬝ᵥ x := by
  have hd0 : 0 ≤ ∑ t, x t * P t t * x t := Finset.sum_nonneg fun t _ => by
    have := diag_nonneg hs hi t
    nlinarith [mul_self_nonneg (x t)]
  have hd1 : ∑ t, x t * P t t * x t ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun t _ => by
      have := diag_le_one hs hi t
      nlinarith [mul_self_nonneg (x t)]
  have hq0 := quad_nonneg hs hi x
  have hq1 := quad_le_self hs hi x
  rw [abs_le]
  simp only [offQuad]
  constructor <;> linarith

theorem offQuad_ge_proj (hs : Pᵀ = P) (hi : P * P = P) (x : ι → ℝ) (pmax : ℝ)
    (hp : ∀ t, P t t ≤ pmax) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) - pmax * (x ⬝ᵥ x) ≤ offQuad P x x := by
  have hd : ∑ t, x t * P t t * x t ≤ pmax * (x ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by nlinarith [hp t, mul_self_nonneg (x t)]
  have := quad_eq_norm hs hi x
  simp only [offQuad]
  linarith

variable (P)

theorem offQuad_eq_linear (u x : ι → ℝ) :
    offQuad P u x = ∑ s, u s * ((P *ᵥ x) s - P s s * x s) := by
  simp only [offQuad, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_assoc]

variable {P}

theorem cond_var_bound (hs : Pᵀ = P) (hi : P * P = P) (x σ2 : ι → ℝ) (σbar2 : ℝ)
    (hσ0 : ∀ s, 0 ≤ σ2 s) (hσ : ∀ s, σ2 s ≤ σbar2) :
    ∑ s, σ2 s * ((P *ᵥ x) s - P s s * x s) ^ 2
      ≤ 2 * σbar2 * (x ⬝ᵥ (P *ᵥ x) + ∑ s, P s s ^ 2 * x s ^ 2) := by
  rw [quad_eq_norm hs hi x]
  simp only [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hσb : 0 ≤ σbar2 := (hσ0 s).trans (hσ s)
  have h1 : ((P *ᵥ x) s - P s s * x s) ^ 2
      ≤ 2 * ((P *ᵥ x) s * (P *ᵥ x) s + P s s ^ 2 * x s ^ 2) := by
    nlinarith [sq_nonneg ((P *ᵥ x) s + P s s * x s)]
  calc σ2 s * ((P *ᵥ x) s - P s s * x s) ^ 2
      ≤ σbar2 * ((P *ᵥ x) s - P s s * x s) ^ 2 :=
        mul_le_mul_of_nonneg_right (hσ s) (sq_nonneg _)
    _ ≤ σbar2 * (2 * ((P *ᵥ x) s * (P *ᵥ x) s + P s s ^ 2 * x s ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hσb
    _ = 2 * σbar2 * ((P *ᵥ x) s * (P *ᵥ x) s + P s s ^ 2 * x s ^ 2) := by ring

theorem sum_sq_eq_trace (hs : Pᵀ = P) (hi : P * P = P) : ∑ s, ∑ t, P s t ^ 2 = trace P := by
  simp only [trace, diag_apply]
  exact Finset.sum_congr rfl fun s _ => (diag_eq_sum_sq hs hi s).symm

theorem frobenius_ge [DecidableEq ι] (hs : Pᵀ = P) (hi : P * P = P) (pmax : ℝ)
    (hp : ∀ t, P t t ≤ pmax) :
    trace P * (1 - pmax) ≤ ∑ s, ∑ t, if s = t then 0 else P s t ^ 2 := by
  have h : ∀ s, (∑ t, if s = t then 0 else P s t ^ 2) = ∑ t, P s t ^ 2 - P s s ^ 2 := by
    intro s
    have h1 : ∀ t, (if s = t then (0 : ℝ) else P s t ^ 2)
        = P s t ^ 2 - if s = t then P s t ^ 2 else 0 := by
      intro t
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_sub_distrib, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ s)]
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_sub_distrib, sum_sq_eq_trace hs hi]
  have hd : ∑ s, P s s ^ 2 ≤ pmax * trace P := by
    simp only [trace, diag_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by nlinarith [hp s, diag_nonneg hs hi s]
  linarith

end QuadraticForms

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ratio_littleOP (R V : ℕ → Ω → ℝ) (r : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hR : IsLittleOP μ R r)
    (hV : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, μ {ω | V n ω < c * r n} ≤ ε) :
    IsLittleOP μ (fun n ω => R n ω / V n ω) (npow 0) := by
  intro c' hc' ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hR (c' * c) (mul_pos hc' hc) _ hε2, hV _ hε2, hr] with n hRn hVn hrn
  have hnp : npow 0 n = 1 := by simp [npow]
  calc μ {ω | c' * |npow 0 n| < |R n ω / V n ω|}
      ≤ μ ({ω | c' * c * |r n| < |R n ω|} ∪ {ω | V n ω < c * r n}) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2⟩ := hcon
        rw [hnp, abs_one, mul_one] at hω
        have hVpos : 0 < V n ω := lt_of_lt_of_le (mul_pos hc hrn) h2
        rw [abs_div, abs_of_pos hVpos, lt_div_iff₀ hVpos] at hω
        rw [abs_of_pos hrn] at h1
        nlinarith [mul_le_mul_of_nonneg_left h2 hc'.le]
    _ ≤ μ {ω | c' * c * |r n| < |R n ω|} + μ {ω | V n ω < c * r n} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hRn hVn
    _ = ε := ENNReal.add_halves ε

theorem lemma7 (Nud Ndd ΔΔ : ℕ → Ω → ℝ) (q F : ℕ → ℝ) (hF0 : ∀ n, 0 ≤ F n)
    (hdet : ∀ n ω, |Ndd n ω| ≤ ΔΔ n ω) (hΔ : IsBigOP μ ΔΔ F)
    (hF : F =o[atTop] fun n => Real.sqrt (q n))
    (hcheb : IsBigOP μ Nud fun n => Real.sqrt (F n)) :
    IsLittleOP μ Ndd (fun n => Real.sqrt (q n)) ∧
      IsLittleOP μ Nud (fun n => Real.sqrt (Real.sqrt (q n))) := by
  constructor
  · have h1 : IsBigOP μ Ndd F := hΔ.of_le_mul zero_le_one (Eventually.of_forall fun n ω => by
      rw [one_mul]
      exact (hdet n ω).trans (le_abs_self _))
    exact h1.isLittleOP_of_isLittleO hF
  · exact hcheb.isLittleOP_of_isLittleO
      (sqrt_isLittleO_sqrt hF0 (fun n => Real.sqrt_nonneg _) hF)

theorem theorem5_null (Nud Ndd ΔΔ V : ℕ → Ω → ℝ) (q F : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hq1 : ∀ᶠ n in atTop, 1 ≤ q n) (hF0 : ∀ n, 0 ≤ F n)
    (hdet : ∀ n ω, |Ndd n ω| ≤ ΔΔ n ω) (hΔ : IsBigOP μ ΔΔ F)
    (hF : F =o[atTop] fun n => Real.sqrt (q n))
    (hcheb : IsBigOP μ Nud fun n => Real.sqrt (F n))
    (hV : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, μ {ω | V n ω < c * Real.sqrt (q n)} ≤ ε)
    (Normality : Prop)
    (hSlutsky : IsLittleOP μ (fun n ω => (2 * Nud n ω + Ndd n ω) / V n ω) (npow 0) → Normality) :
    Normality := by
  obtain ⟨hdd, hud⟩ := lemma7 Nud Ndd ΔΔ q F hF0 hdet hΔ hF hcheb
  have hquarter : (fun n => Real.sqrt (Real.sqrt (q n))) =O[atTop] fun n => Real.sqrt (q n) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hq1] with n hn
    have hs1 : 1 ≤ Real.sqrt (q n) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (Real.sqrt (q n)) ≤ Real.sqrt (Real.sqrt (q n) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (q n) := Real.sqrt_sq (Real.sqrt_nonneg _)
  have hud' : IsLittleOP μ Nud (fun n => Real.sqrt (q n)) := hud.trans_isBigO hquarter
  have h2 : IsLittleOP μ (fun n ω => 2 * Nud n ω) (fun n => Real.sqrt (q n)) :=
    hud'.of_le_mul (by norm_num : (0 : ℝ) ≤ 2)
      (Eventually.of_forall fun n ω => by rw [abs_mul]; norm_num)
  have hR := h2.add hdd
  have hr : ∀ᶠ n in atTop, 0 < Real.sqrt (q n) := by
    filter_upwards [hq1] with n hn
    exact Real.sqrt_pos.mpr (by linarith)
  exact hSlutsky (ratio_littleOP _ V _ c hc hr hR hV)

end Stochastic

end KASN.Theorem5

end KASN_Theorem5_SpecificationTest

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (n, _) in env.constants.map₂.toList do
    if (`KASN).isPrefixOf n && !n.isInternal then
      count := count + 1
      for a in ← collectAxioms n do
        if a ∉ [``propext, ``Classical.choice, ``Quot.sound] then
          bad := bad.push (n, a)
  logInfo m!"checked {count} KASN declarations; extra axioms: {bad}"

#print axioms KASN.Theorem5.theorem5_null
