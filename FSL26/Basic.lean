/-
FSL26 · 统计学习前沿 期末项目
基础定义层：分数、秩、序统计量、覆盖事件

论文：S. Braun, L. Aolaritei, M. I. Jordan, F. Bach,
      "Minimum Volume Conformal Sets for Multivariate Regression", JASA (2026).
      DOI: 10.1080/01621459.2026.2692078
目标：Lemma 4.1（MVCS 的有限样本覆盖保证）

本文件只放定义与不依赖概率的辅助引理。
-/
import Mathlib

open MeasureTheory

namespace FSL26

/-! ### 1. 分数与秩 -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `rankOf S ω i`：在第 `ω` 个样本的分数向量 `S · ω` 中，
严格小于 `S i ω` 的分数的个数。

若分数无并列，则它就是第 `i` 个分数在全体分数中从小到大的名次（从 0 起）。
论文中的秩 `R = #{j : S_j < S_{n+1}}` 即 `rankOf S ω (Fin.last n)`。 -/
noncomputable def rankOf {m : ℕ} (S : Fin m → Ω → ℝ) (ω : Ω) (i : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin m => S j ω < S i ω)).card

/-- 「分数几乎必然无并列」：论文 Lemma 4.1 的标准假设
（连续分布下自动成立；论文正文写作 "with probability one, no ties"）。 -/
def NoTies {m : ℕ} (μ : Measure Ω) (S : Fin m → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ i j : Fin m, i ≠ j → S i ω ≠ S j ω

/-- 覆盖事件：测试分数的秩严格小于 `k`。

即 `#{i : S_i < S_test} < k`，等价于 `S_test ≤ q̂`，其中 `q̂` 是校准分数的
第 `k` 个序统计量（见 `le_orderStat_iff`）。 -/
def coverEvent {n : ℕ} (S : Fin (n + 1) → Ω → ℝ) (k : ℕ) : Set Ω :=
  {ω | rankOf S ω (Fin.last n) < k}

/-! ### 2. 序统计量（对应论文的 q̂） -/

/-- 第 `k` 小的序统计量（`k` 从 1 起）。

用 `sInf {t | #{i : v_i ≤ t} ≥ k}` 定义，避免引入排序算法；
对无并列的 `v`，它就是第 `k` 小的那个值。 -/
noncomputable def orderStat {m : ℕ} (v : Fin m → ℝ) (k : ℕ) : ℝ := by
  classical
  exact sInf {t : ℝ | k ≤ (Finset.univ.filter (fun i : Fin m => v i ≤ t)).card}

/-- 校准集上的阈值：`n` 个校准分数取第 `k` 序统计量。
（对应论文的 `q̂_α`：`k = ⌈(1-α)(n+1)⌉` 时 `q̂_α` 就是它。） -/
noncomputable def qhat {n : ℕ} (S : Fin (n + 1) → Ω → ℝ) (ω : Ω) (k : ℕ) : ℝ :=
  orderStat (fun i : Fin n => S (Fin.castSucc i) ω) k

/-! ### 3. 不依赖概率的辅助引理 -/

/-- 覆盖事件关于 `k` 单调。 -/
lemma coverEvent_mono {n : ℕ} (S : Fin (n + 1) → Ω → ℝ) {k k' : ℕ} (h : k ≤ k') :
    coverEvent S k ⊆ coverEvent S k' := by
  intro ω hω
  exact lt_of_lt_of_le hω h

/-- 无并列时，秩恰是 `0` 到 `m-1` 之间的整数。 -/
lemma rankOf_lt_of_noTies {m : ℕ} (S : Fin m → Ω → ℝ) (ω : Ω)
    (hnt : ∀ i j : Fin m, i ≠ j → S i ω ≠ S j ω) (i : Fin m) :
    rankOf S ω i < m := by
  sorry

end FSL26