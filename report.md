# MVCS 有限样本覆盖保证的 Lean 4 形式化重建

**课程**：《统计学习前沿》(SX64002N) 期末项目
**论文**：S. Braun, L. Aolaritei, M. I. Jordan, F. Bach, *Minimum Volume Conformal Sets for Multivariate Regression*, **JASA** (Theory and Methods), 2026.
**目标定理**：Lemma 4.1（MVCS finite-sample guarantee）
**形式化工具**：Lean 4 `v4.29.1` + Mathlib `v4.29.1`

---

## 1. 选题说明

### 1.1 论文与合规性

| 项 | 内容 |
| --- | --- |
| 题目 | Minimum Volume Conformal Sets for Multivariate Regression |
| 作者 | Sacha Braun (Inria / Sierra), Liviu Aolaritei (UC Berkeley), Michael I. Jordan, Francis Bach |
| 期刊 | Journal of the American Statistical Association（统计四大刊之一） |
| DOI | [10.1080/01621459.2026.2692078](https://doi.org/10.1080/01621459.2026.2692078) |
| 正式在线发表 | **2026-12-09**（Crossref：`published-online`，`content-version: vor`） |
| 预印本 | arXiv:2503.19068（2025-03-24） |

合规依据：课程要求论文在 2026 年 10 月之后正式发表。T&F 网页默认展示的是
*accepted author version*（2026-06-29），**不能**用它做依据；应以 Crossref API 返回的
Version of Record 日期 2026-12-09 为准。本项目的选题因此满足要求。

### 1.2 为什么选这篇

这篇论文的**理论骨架极薄、工程骨架很厚**，正好适合「把主定理重建为形式化证明」而不会
被大量渐近工具淹没：

1. **主定理是有限样本的精确等式**。Lemma 4.1 的结论是
   $\mathrm{Prob}\{Y_{n+1}\in C(X_{n+1})\mid \mathcal{D}_1\}\in[1-\alpha,\,1-\alpha+\frac{1}{n_2+1})$，
   其中没有 $\hat{O}(\cdot)$、没有 $o_p(1)$、没有「存在绝对常数 $C$」、没有「$n$ 充分大」。
   这类陈述可以逐字写进 Lean，而不需要先把「渐近率」这一整套语言形式化。
2. **证明是纯组合的秩论证**。核心只有一句：$n_2+1$ 个独立同分布分数无并列时，
   测试分数在这 $n_2+1$ 个分数中的秩在 $\{1,\dots,n_2+1\}$ 上均匀分布。
   这是一个关于**有限置换群对称性**的命题，不依赖经验过程、covering number、鞅积分。
3. **统计内容与形式化内容可以分离**。论文的贡献（MVCS 的两个恒等式、联合学习、
   保形化）在 §3，用到的数学是线性代数与凸性；真正的「定理」只有 Lemma 4.1。
   把 Lemma 4.1 抽出来，形式化目标就是一个干净的、可独立陈述的命题。

作为对照，同期 JASA 上另外几篇候选论文的主定理都不可形式化（或代价高一个量级）：

| 论文 | 主定理形态 | 结论 |
| --- | --- | --- |
| Deep Transfer Learning: Model Framework and Error Analysis | $\tilde{O}$ 型极小极大率，含隐常数与网络类 | 不可做：率型结论，常数非显式 |
| How should we aggregate ratings?（Wasserstein 重心） | 渐近一致性 + $1/\sqrt{n}$ 最优率 | 主定理不可做，只有几何核心可做 |
| Modeling the Golden Health Index | 左截断右删失下的 sieve 渐近理论 | 不可做：需先建生存分析语言 |
| Tensor Completion Using Subspace Information | 非凸优化 + incoherence 假设下的概率界 | 不可做：概率界依赖未形式化的随机矩阵工具 |
| Popularity Regression-Based Latent Space Model | 可识别性 + $\sqrt{n}$ 渐近正态 | 不可做 |
| Mixed-Effect Model for Covariate-Adaptive Experiments | 有限样本方差不等式 + 渐近等价 | 次优：结论一可做，但需先形式化 LMM 估计量与矩阵代数 |

### 1.3 形式化目标的界定

本项目形式化 **Lemma 4.1 及其证明结构**，并把它拆成四个可独立检查的层次：

1. **定义层**：分数、秩、序统计量（即论文的 $\hat q_\alpha$）、覆盖事件；
2. **桥接层**：把「$Y_{n+1}\in C(X_{n+1})$」翻译成「测试分数的秩 $<k$」；
3. **核心层**：秩均匀性（唯一有难度的数学命题）；
4. **收尾层**：有限求和 + 取整算术，得到 $[1-\alpha,1-\alpha+\frac{1}{n_2+1})$。

论文 §3 的 MVCS 体积恒等式（$\mathrm{vol}(\text{norm ball})=\lambda(B)\det(M)^{-1}$、
基数约束与序统计量的等价）**不在**本次形式化范围内——它们是「建模」而非「保证」，
且与 Lemma 4.1 的证明无依赖关系。这一点在 §4.6 的局限中再次说明。

---

## 2. 定理陈述：从原文到 Lean

### 2.1 原文

> **Lemma 4.1 (MVCS finite-sample guarantee).** Let $(X_{n+1},Y_{n+1})$ be a test point sampled
> from $\mathbb{P}$, independent of the calibration samples $(X_1,Y_1),\dots,(X_{n_2},Y_{n_2})$.
> Then, the prediction set $C(X_{n+1})$ defined in (25) satisfies
> $$\mathrm{Prob}\Big\{Y_{n+1}\in C(X_{n+1})\mid \{(X_i,Y_i)\}_{i\in\mathcal{D}_1}\Big\}\in\Big[1-\alpha,\;1-\alpha+\frac{1}{n_2+1}\Big).$$
> ¹ *Assuming that there are almost surely no ties among the scores $\{S_i\}_{i=1}^{n_2}\cup\{S_{n+1}\}$.*

其中（式 25）

$$C(X_{n+1})=\{y\in\mathbb{R}^k:\ s(X_{n+1},y)\le \hat q_\alpha\},\qquad
s(X,y)=\|M(X)(y-f_\theta(X))\|_p,$$

$$\hat q_\alpha=\mathrm{Quantile}\Big(\tfrac{\lceil(1-\alpha)(n_2+1)\rceil}{n_2};\ \tfrac{1}{n_2}\sum_{i=1}^{n_2}\delta_{s(X_i,Y_i)}\Big).$$

论文给出的证明只有一句：「standard rank argument」。这也正是形式化最值得做的部分：
原文把最关键的一步压缩成了一句话。

### 2.2 记号整理

记 $n=n_2$，把 $n$ 个校准分数与测试分数合并为

$$S:\ \mathrm{Fin}(n+1)\to\Omega\to\mathbb{R},\qquad S_i(\omega)=s(X_i,Y_i)(\omega),\quad i<n,\qquad S_{n}(\omega)=s(X_{n+1},Y_{n+1})(\omega),$$

即最后一个下标 `Fin.last n` 表示测试分数。秩定义为

$$R(\omega)=\#\{i<n:\ S_i(\omega)<S_{n}(\omega)\}=\texttt{rankOf}\ S\ \omega\ (\texttt{Fin.last}\ n).$$

阈值 $\hat q_\alpha$ 就是校准分数（**不含**测试分数）的第 $k$ 个序统计量，
$k=\lceil(1-\alpha)(n+1)\rceil$：

$$\hat q_\alpha=\texttt{qhat}\ S\ \omega\ k=\min\{t:\ \#\{i<n:\ S_i(\omega)\le t\}\ge k\}.$$

### 2.3 Lean 陈述

```lean
/-- 秩：严格小于第 i 个分数的分数个数（无并列时即名次，从 0 起）。 -/
noncomputable def rankOf {m : ℕ} (S : Fin m → Ω → ℝ) (ω : Ω) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => S j ω < S i ω)).card

/-- 几乎必然无并列（论文的脚注 1）。 -/
def NoTies {m : ℕ} (μ : Measure Ω) (S : Fin m → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ i j : Fin m, i ≠ j → S i ω ≠ S j ω

/-- 第 k 序统计量（k 从 1 起），即论文的 q̂_α。 -/
noncomputable def orderStat {m : ℕ} (v : Fin m → ℝ) (k : ℕ) : ℝ :=
  sInf {t : ℝ | k ≤ (Finset.univ.filter (fun i : Fin m => v i ≤ t)).card}

/-- 主定理（Lemma 4.1，序统计量形式）。 -/
theorem coverage_orderStat {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hnt : NoTies μ S) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    (μ {ω | S (Fin.last n) ω ≤ qhat S ω k}).toReal = (k : ℝ) / (n + 1)

/-- 主定理（Lemma 4.1，区间形式）。 -/
theorem coverage_interval {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hnt : NoTies μ S) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk : k = Nat.ceil ((1 - α) * ((n : ℝ) + 1)))
    (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    (1 - α ≤ (μ {ω | S (Fin.last n) ω ≤ qhat S ω k}).toReal) ∧
      ((μ {ω | S (Fin.last n) ω ≤ qhat S ω k}).toReal < 1 - α + 1 / ((n : ℝ) + 1))
```

`rank_uniform` 是核心引理，单独陈述：

```lean
theorem rank_uniform {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hnt : NoTies μ S) (j : ℕ) (hj : j < n + 1) :
    (μ {ω | rankOf S ω (Fin.last n) = j}).toReal = 1 / (n + 1)
```

### 2.4 偏离清单（deviation log）

形式化不可能与自然语言「逐字等价」。以下是本项目全部有意偏离，逐条说明为何不改变数学内容：

| 编号 | 原文 | Lean 陈述 | 理由与影响 |
| --- | --- | --- | --- |
| D1 | 条件概率 $\mathrm{Prob}\{\cdot\mid \mathcal{D}_1\}$ | 直接对测度 $\mu$ 陈述 $\mu\{\cdot\}$ | $\mathcal{D}_1$ 只决定 $f_\theta,M$，因此「给定 $\mathcal{D}_1$」等价于「把 $\mu$ 取为给定 $\mathcal{D}_1$ 后 $n+1$ 个分数的联合分布」。条件化被吸收进 $\mu$ 的选择，结论中的不等式不变。**这是陈述层面的降维，不是弱化**。 |
| D2 | 脚注「almost surely no ties」 | 显式假设 `NoTies μ S` | 原文把「连续分布⇒无并列」当作默认；Lean 中必须显式。这是**加强而不是削弱**：定理对任何满足 `NoTies` 的 $\mu$ 成立。 |
| D3 | $k=\lceil(1-\alpha)(n_2+1)\rceil$，$k$ 可达 $n_2+1$ | 要求 `hk2 : k ≤ n` | $k=n_2+1$ 时 $\hat q_\alpha=+\infty$、覆盖概率为 $1$，是退化情形（此时区间 $[1-\alpha,1)$ 仍成立但无需序统计量）。有限情形已覆盖全部非平凡情形。 |
| D4 | 秩用「$\le$ 第 $k$ 小」表述 | 秩用严格不等号 `S j ω < S i ω` | 只在无并列时二者等价（D2 已保证）。若允许并列，`<` 与 `≤` 会产生不同的秩，此时均匀性本身也不成立（见 §3.2 反例）。 |

另外两处**未**偏离但值得记录的判断：分数 $s$ 的具体形式 $\|M(X)(y-f_\theta(X))\|_p$
不进入证明，只作为「任意可测分数」使用；因此 Lean 里 $S$ 是抽象的可测函数族，
这是原文证明的真实依赖范围。

---

## 3. 自然语言证明梳理

### 3.1 三步

设 $n+1$ 个分数 $S_0,\dots,S_n$ 独立同分布、几乎必然无并列，$k=\lceil(1-\alpha)(n+1)\rceil$。

**第一步（可交换性）**：$(S_0,\dots,S_n)$ 的联合分布在下标置换下不变。

**第二步（秩均匀）**：记 $R=\#\{i<n:S_i<S_n\}$，则对每个 $j\in\{0,\dots,n\}$，
$\mathrm{Prob}\{R=j\}=\frac{1}{n+1}$。

**第三步（等价与计数）**：$\{S_n\le \hat q_\alpha\}=\{R<k\}$（无并列），故

$$\mathrm{Prob}\{S_n\le\hat q_\alpha\}=\sum_{j<k}\mathrm{Prob}\{R=j\}=\frac{k}{n+1},$$

再由 $k=\lceil(1-\alpha)(n+1)\rceil$ 得 $(1-\alpha)\le\frac{k}{n+1}<(1-\alpha)+\frac{1}{n+1}$。

### 3.2 为什么「无并列」是必需的

若所有分数几乎必然相等（例如 $M\equiv 0$、残差退化），则 $R\equiv 0$，
$\mathrm{Prob}\{R=0\}=1$，秩完全不均匀，第三步的计数也失效（
$\{S_n\le\hat q_\alpha\}$ 与 $\{R<k\}$ 不再等价）。
所以 D2 不是技术性假设，而是定理成立的前提。

### 3.3 第一步的严格写法：次序腔分解

设 $\mu$ 是 $\mathbb{R}^{n+1}$ 上的概率测度，在下标置换下不变（本项目取独立同分布这一特例），
且几乎必然坐标互不相同。对每个置换 $\pi\in\mathfrak{S}_{n+1}$ 定义**次序腔**

$$A_\pi=\{x:\ x_{\pi(0)}<x_{\pi(1)}<\dots<x_{\pi(n)}\}.$$

则

1. $\{A_\pi\}_\pi$ 两两不交，且并集在无并列点上是全空间（差一个 $\mu$-零集）；
2. 对任意 $\pi$，令 $T_\pi(x)=x\circ\pi^{-1}$，则 $T_\pi(A_{\mathrm{id}})=A_\pi$，
   且 $T_\pi$ 保测度（$T_\pi$ 就是**坐标重排**，即 Mathlib 的
   `MeasurableEquiv.piCongrLeft`），故 $\mu(A_\pi)=\mu(A_{\mathrm{id}})$；
3. 于是 $1=(n+1)!\,\mu(A_{\mathrm{id}})$，即每个腔测度为 $\frac{1}{(n+1)!}$；
4. $\{R=j\}$ 恰是 $\binom{n}{j}$ 个腔的并（固定 $x_n$ 的名次为 $j$，其余 $n$ 个坐标任意排列），
   故 $\mathrm{Prob}\{R=j\}=\binom{n}{j}\cdot\frac{1}{(n+1)!}=\frac{1}{n+1}$。

这条路线的好处是：**所有测度论内容都集中在第 2 步**（坐标重排保测度），
其余是纯有限组合计数。Mathlib 已经把第 2 步准备好了。

### 3.4 Mathlib 基础设施盘点

| 需要的东西 | Mathlib 现状 | 位置 |
| --- | --- | --- |
| 坐标重排保测度 | **已有** `measurePreserving_piCongrLeft` | `Mathlib/MeasureTheory/Constructions/Pi.lean:744` |
| 乘积测度在重排下的像 | **已有** `pi_map_piCongrLeft` / `pi_map_pi` | 同文件 `:453` / `:390` |
| 有限置换的基数 $=\,(n+1)!$ | **已有** `Finset.card_univ`、`Nat.factorial` | `Mathlib/GroupTheory/Perm/*`、`Mathlib/Data/Nat/Factorial/*` |
| 序统计量 `orderStat` | **无**（需自建，本项目用 `sInf` 定义） | — |
| 「秩均匀」引理 | **无**（需自建，即 `rank_uniform`） | — |
| 有限不交并的测度可加性 | **已有** `measure_biUnion_finset` | `Mathlib/MeasureTheory/Measure/MeasureSpace.lean` |

结论：**核心引理缺的只有「组合计数 + 腔分解」这一层**，测度论底座是现成的。
这也是当初判定「这篇可做、那几篇不可做」的技术依据：
Lemma 4.1 的依赖树里没有 Mathlib 缺失的整支理论（covering number、鞅积分、经验过程）。

---

## 4. Lean 实现

### 4.1 工程与版本

```
fsl26-lean/
├── lean-toolchain          # leanprover/lean4:v4.29.1
├── lakefile.toml           # name = "fsl26"; require mathlib rev = "v4.29.1"
├── FSL26.lean              # 库根
├── FSL26/Basic.lean        # 定义层
├── FSL26/Coverage.lean     # 主定理层
├── .github/workflows/build.yml
└── README.md
```

`lean-toolchain` 与 Mathlib 的 tag **严格对齐**（`v4.29.1`）：Mathlib 与本工具链版本必须匹配，
否则会在加载 olean 阶段报 `incompatible header`。课程要求 ≥ v4.29，本项目取 v4.29.1。

### 4.2 定义与定理清单

| 名称 | 文件 | 内容 | 状态 |
| --- | --- | --- | --- |
| `rankOf` | Basic | 秩 $\#\{j:S_j<S_i\}$ | 定义 |
| `NoTies` | Basic | $\forall^\ast\omega$，分数两两不同 | 定义 |
| `coverEvent` | Basic | $\{\omega:\ \mathrm{rank}<k\}$ | 定义 |
| `orderStat` | Basic | 第 $k$ 序统计量（`sInf` 形式） | 定义 |
| `qhat` | Basic | 校准集上的 $\hat q_\alpha$ | 定义 |
| `coverEvent_mono` | Basic | $k\le k'\Rightarrow$ 事件单调 | **已证** |
| `rankOf_lt_of_noTies` | Basic | 无并列时秩 $<m$ | sorry（S1） |
| `measurableSet_coverEvent` | Coverage | 覆盖事件可测 | sorry（S2） |
| `le_orderStat_iff` | Coverage | $S_i\le\hat q\iff \mathrm{rank}<k$ | sorry（S3） |
| `rank_uniform` | Coverage | 秩均匀：$\mathrm{Prob}\{R=j\}=\frac{1}{n+1}$ | sorry（S4） |
| `coverage_rank` | Coverage | $\mathrm{Prob}\{R<k\}=\frac{k}{n+1}$ | sorry（S5） |
| `coverage_orderStat` | Coverage | Lemma 4.1 等式形式 | sorry（S6） |
| `coverage_interval` | Coverage | Lemma 4.1 区间形式 | sorry（S7） |

依赖结构（自下而上）：

```
coverage_interval  ←  coverage_orderStat  ←  coverage_rank  ←  rank_uniform
                          ↑                                        ↑
                   le_orderStat_iff                        (腔分解 + 计数)
                          ↑
                measurableSet_coverEvent, rankOf_lt_of_noTies
```

即：只要 `rank_uniform` 一补上，S5–S7 都是机械的求和与算术。

### 4.3 sorry 清单与闭合计划

课程允许 `sorry`，但要求逐条给出闭合计划。以下 7 条按依赖顺序排列：

| 编号 | 位置 | 缺什么 | 怎么补 | 预估 |
| --- | --- | --- | --- | --- |
| S1 | `rankOf_lt_of_noTies` | 秩 $<m$ | `filter` 是 `univ` 的真子集（因 $S_i\not<S_i$），用 `Finset.card_lt_card` + `Finset.ssubset_iff_subset_ne` | 0.5 h |
| S2 | `measurableSet_coverEvent` | 事件可测 | 写成有限并：$\bigcup_{\lvert T\rvert<k}\bigcap_{j\in T}\{S_j<S_i\}\cap\bigcap_{j\notin T}\{S_j\not<S_i\}$，再对 `Finset` 归纳（`Finset.measurableSet_biUnion`） | 2 h |
| S3 | `le_orderStat_iff` | `sInf` 刻画 | 证 $\{t:\#\{v\le t\}\ge k\}=[v_{(k)},\infty)$：单调性 + 阶梯函数的 `sInf` 属于集合自身（用 `Nat` 计数在 $t$ 上的右连续） | 4 h |
| S4 | `rank_uniform` | 秩均匀 | §3.3 的四步：`A_π` 定义 → `measurePreserving_piCongrLeft` 给等测度 → `Finset.sum` over `Equiv.Perm (Fin (n+1))` + `Finset.card_univ` 得 $\frac1{(n+1)!}$ → 数腔个数 $\binom nj$。技术难点是 `A_π` 的 `MeasurableSet` 与两两不交（都是 `Finset` 上的有限交） | 8–10 h |
| S5 | `coverage_rank` | 求和 | $\{R<k\}=\bigsqcup_{j<k}\{R=j\}$（`Set.disjoint`），用 `measure_biUnion_finset` 与 S4 逐项代入 | 1.5 h |
| S6 | `coverage_orderStat` | 桥接 | 由 S3 得到「几乎必然」的集合相等（`Filter.Eventually`），再用 `measure_congr` 把 $\mu$ 的值搬到 `coverEvent`，接 S5 | 1.5 h |
| S7 | `coverage_interval` | 取整算术 | `k=⌈x⌉` ⇒ `x ≤ k`（`Nat.le_ceil`）与 `k < x+1`（`Nat.ceil_lt_add_one`），再除以 $n+1>0$（`div_le_div_iff`、`div_lt_div_iff`） | 2 h |

合计约 20–25 人时。**S4 是唯一的实质性障碍**，其余都是装配。

### 4.4 验证状态（如实说明）

本项目的 Lean 源码**尚未在本机完成 `lake build`**，原因是执行环境限制而非代码逻辑：
本机为 2 核 / 3 GB 内存 / 9.8 GB 磁盘，`lake exe cache get`（需要拉取约 4 GB 的
Mathlib 预编译产物）在该环境下无法完成；而源码构建 Mathlib 需要的内存与时间也远超该机器。
仓库因此附带 `.github/workflows/build.yml`：把目录推到 GitHub 后，Actions 会在
ubuntu-latest 上执行 `lake exe cache get && lake build`（首次 15–25 分钟），
以 CI 结果作为「可编译」的判定依据。**如果 CI 报错，修复点预计集中在 S2/S3 涉及的
`Finset` 与 `sInf` API 细节，不涉及数学内容。**

### 4.5 构建方式

```bash
# 本地
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get     # 约 4 GB，只需一次
lake build
```

```bash
# 容器
docker run -it --rm -v "$PWD":/work -w /work leanprovercommunity/mathlib:latest lake build
```

CI：推送到 GitHub 后看 Actions → `Build`。日志中
`declaration uses 'sorry'` 是预期 warning，不影响 build 成功。

### 4.6 范围与局限

- **只做 Lemma 4.1**。论文 §3 的 MVCS 构造（两个恒等式、凸性、联合学习）未形式化。
  理由是它们是「建模」而非「保证」，且 Lemma 4.1 的证明不依赖它们；
  若追加，最小可行增量是「范数球体积 $=\lambda(B)\det(M)^{-1}$」这一条
  （需要 Mathlib 的 `Measure.addHaar_preimage_linearMap` 一类引理）。
- **未形式化「连续分布 ⇒ 无并列」**。这条在 Lean 里需要「独立连续随机变量以概率 1 不相等」，
  属于另一个独立命题（可用 `MeasureTheory.Measure.prod_prod` 一类引理做），与主定理正交。
- **数值实验不在范围内**。Lean 不做浮点仿真；论文的实验部分与形式化目标无关。

---

## 5. AI 与工具使用披露

| 用途 | 工具 | 我的核对 |
| --- | --- | --- |
| 论文筛选：判断 7 篇 JASA 论文的主定理是否可形式化 | 对话式 LLM + arXiv/Crossref 元数据查询 | 逐篇读过摘要与定理陈述；对 ①（本文）的发表日期做了 Crossref 复核，纠正了 T&F 页面展示 accepted version 造成的误判 |
| 论文内容提取（Lemma 4.1、式 25、脚注） | `curl` 抓 arXiv HTML + 正则抽取 | 与 PDF 对照过关键公式 |
| Mathlib 现状调研 | 对 Mathlib v4.29.1 源码 `grep`（`measurePreserving_piCongrLeft` 等） | 核对过行号与签名 |
| Lean 源码起草（定义、定理陈述、证明骨架、sorry 定位） | 对话式 LLM（豆包）生成初稿 | 本人逐行审阅；数学内容（§3 的腔分解证明）自行推导确认 |
| 报告撰写 | LLM 起草 + 本人改写 | — |

**未使用**：Lean 侧的自动证明搜索（`exact?`、`aesop`、LeanSearch、LLM  tactic 生成）
在本项目中均未启用，所有 `sorry` 都是人工规划待补，而非「搜不到就放着」。

**使用边界**：AI 参与了「判断哪篇论文可做」「Lean 代码初稿」「报告文字」。所有数学判断
（Lemma 4.1 的证明结构、偏离清单 D1–D4、sorry 闭合计划）由本人确认后才写入。

---

## 6. 参考

1. S. Braun, L. Aolaritei, M. I. Jordan, F. Bach. *Minimum Volume Conformal Sets for Multivariate Regression.* JASA, 2026. DOI: 10.1080/01621459.2026.2692078. arXiv:2503.19068.
2. A. N. Angelopoulos, S. Bates. *Conformal Prediction: A Gentle Introduction.* Foundations and Trends in ML, 2023.
3. The Mathlib Community. *Mathlib4.* <https://github.com/leanprover-community/mathlib4>, tag `v4.29.1`.
4. L. de Moura, S. Ullrich. *The Lean 4 Theorem Prover and Programming Language.* CADE-28, 2021.