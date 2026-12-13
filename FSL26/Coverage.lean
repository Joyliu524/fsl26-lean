/-
FSL26 · 统计学习前沿 期末项目
主定理层：MVCS 的有限样本覆盖保证（论文 Lemma 4.1）

论文：S. Braun, L. Aolaritei, M. I. Jordan, F. Bach,
      "Minimum Volume Conformal Sets for Multivariate Regression", JASA (2026).
      DOI: 10.1080/01621459.2026.2692078

论文 Lemma 4.1（原文结论）：
  在分数以概率 1 无并列的前提下，
      1 - α ≤ P{Y_{n+1} ∈ C(X_{n+1}) | D₁} < 1 - α + 1/(n₂+1).
本文件把它拆成
  (i)  秩均匀性 `rank_uniform`（核心，组合 + 测度对称性）；
  (ii) 秩事件与阈值事件的等价 `le_orderStat_iff`；
  (iii) 计数求和 `coverage_rank` 与算术收尾 `coverage_interval`。
-/
import Mathlib
import FSL26.Basic

open MeasureTheory

namespace FSL26

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 1. 可测性 -/

/-- 覆盖事件可测。 -/
lemma measurableSet_coverEvent {n : ℕ} (S : Fin (n + 1) → Ω → ℝ)
    (hS : ∀ i, Measurable (S i)) (k : ℕ) :
    MeasurableSet (coverEvent S k) := by
  sorry

/-! ### 2. 序统计量与秩的等价 -/

/-- 桥接引理：无并列时，「测试分数不超过第 `k` 序统计量」
等价于「严格小于它的分数少于 `k` 个」，即秩 `< k`。

这正是论文中 `{Y_{n+1} ∈ C(X_{n+1})} = {S_{n+1} ≤ q̂_α}` 的形式化版本。 -/
lemma le_orderStat_iff {m : ℕ} (v : Fin m → ℝ)
    (hv : ∀ i j : Fin m, i ≠ j → v i ≠ v j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m) (i : Fin m) :
    v i ≤ orderStat v k ↔
      (Finset.univ.filter (fun j : Fin m => v j < v i)).card < k := by
  sorry

/-! ### 3. 秩均匀性（核心引理） -/

/-- **秩均匀性引理**。设 `n+1` 个分数联合分布可交换（此处取更强的独立同分布），
且几乎必然无并列，则测试分数的秩在 `{0, …, n}` 上均匀分布。

证明思路（见报告第 3 节）：
按 `(n+1)!` 个次序腔（chamber）`A_π` 分解样本空间，
用 `MeasureTheory.measurePreserving_piCongrLeft` 证明各腔等测度，
再对 `Equiv.Perm (Fin (n+1))` 求基数即得每个秩的概率为 `1/(n+1)`。 -/
theorem rank_uniform {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hnt : NoTies μ S) (j : ℕ) (hj : j < n + 1) :
    (μ {ω | rankOf S ω (Fin.last n) = j}).toReal = 1 / (n + 1) := by
  sorry

/-! ### 4. 覆盖概率 -/

/-- 秩事件的概率：`P{rank < k} = k/(n+1)`。
由 `rank_uniform` 对 `k` 个互斥事件求和得到。 -/
theorem coverage_rank {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hnt : NoTies μ S) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) :
    (μ (coverEvent S k)).toReal = (k : ℝ) / (n + 1) := by
  sorry

/-- **主定理（论文 Lemma 4.1，序统计量形式）**。

设校准分数 `S 0, …, S (n-1)` 与测试分数 `S (Fin.last n)` 联合独立同分布、
几乎必然无并列，`q̂` 为校准分数第 `k` 个序统计量，则
    P{S_test ≤ q̂} = k / (n+1).
取 `k = ⌈(1-α)(n+1)⌉` 即得论文的 `[1-α, 1-α + 1/(n+1))` 区间。 -/
theorem coverage_orderStat {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hnt : NoTies μ S) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    (μ {ω | S (Fin.last n) ω ≤ qhat S ω k}).toReal = (k : ℝ) / (n + 1) := by
  sorry

/-- **主定理（论文 Lemma 4.1，区间形式）**。

`k = ⌈(1-α)(n+1)⌉` 时，覆盖概率落在 `[1-α, 1-α + 1/(n+1))`。 -/
theorem coverage_interval {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hnt : NoTies μ S) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk : k = Nat.ceil ((1 - α) * ((n : ℝ) + 1)))
    (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    (1 - α ≤ (μ {ω | S (Fin.last n) ω ≤ qhat S ω k}).toReal) ∧
      ((μ {ω | S (Fin.last n) ω ≤ qhat S ω k}).toReal < 1 - α + 1 / ((n : ℝ) + 1)) := by
  sorry

end FSL26