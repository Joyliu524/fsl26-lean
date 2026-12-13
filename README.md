# fsl26-lean

《统计学习前沿》(SX64002N) 期末项目：把 JASA 论文 *Minimum Volume Conformal Sets
for Multivariate Regression*（Braun, Aolaritei, Jordan, Bach, 2026）的
**Lemma 4.1（有限样本覆盖保证）** 重建为 Lean 4 + Mathlib 形式化证明。

- 论文 DOI：<https://doi.org/10.1080/01621459.2026.2692078>
- Lean 4：`v4.29.1`；Mathlib：`v4.29.1`（满足课程要求 ≥ v4.29）
- 目标：`lake build` 通过（允许 `sorry`，逐条见报告第 4 节）

## 文件

| 文件 | 内容 |
| --- | --- |
| `FSL26.lean` | 库根文件 |
| `FSL26/Basic.lean` | 分数、秩 `rankOf`、序统计量 `orderStat`、`qhat`、无并列假设 |
| `FSL26/Coverage.lean` | 主定理：`rank_uniform`、`coverage_rank`、`coverage_orderStat`、`coverage_interval` |
| `report.md` | 项目报告（Markdown） |

## 方式一：GitHub Actions（推荐，零本地依赖）

1. 新建一个 GitHub 仓库，把本目录（含 `.github/workflows/build.yml`）推上去；
2. 打开仓库的 **Actions** 页面，等 `Build` 运行结束（首次约 15–25 分钟）；
3. 绿色对勾 = `lake build` 通过。日志里 `declaration uses 'sorry'` 是预期 warning。

## 方式二：本地

```bash
# 1. 安装 elan（Lean 版本管理器，会自动装 lean/lake）
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
source "$HOME/.elan/bin/elan-init.sh" 2>/dev/null || export PATH="$HOME/.elan/bin:$PATH"

# 2. 取 Mathlib 预编译缓存（约 4 GB，只需一次）
lake exe cache get

# 3. 编译
lake build
```

资源要求：**内存 ≥ 8 GB、磁盘 ≥ 10 GB**。2 核 / 3 GB 的机器会在
`lake exe cache get` 或 `lake build` 阶段失败（Mathlib 加载需要 2–4 GB 常驻内存）。

编辑器：VS Code + `lean4` 扩展，打开本目录即可获得 goal view（不需要 Visual Studio）。

## 方式三：容器

```bash
docker run -it --rm -v "$PWD":/work -w /work leanprovercommunity/mathlib:latest lake build
```