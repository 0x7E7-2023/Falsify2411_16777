# Falsify2411_16777

[English](README.md) | 简体中文

用 Lean 4 否定下面这篇论文证明中的十处断言：

> Zhidong Zhang, *Equivalence between the zero distributions of the Riemann zeta function and a two-dimensional Ising model with randomly distributed competing interactions*, arXiv:2411.16777v4, *Phys. Lett. A* **591** (2026) 131910

本包含 34 条核心 Lean 4 定理（不用 Mathlib，没有 `sorry`，只用三个标准公理）和 16 份可重跑的 Z3 查询。页码和式号按 arXiv v4 的 PDF。

## 被否定的断言

| 论文断言 | 反例 | 定理组 |
|---|---|---|
| 第 25 页：旋转矩阵是幺正的 | 式 (28) 的块在任何 s ≠ 0 时都不幺正，式 (29) 和 R₁R₂R₁ 也不幺正 | 1、2 |
| 第 28 页：转移矩阵 V 自伴 | n=2 时 V₂V₁ 不厄米，式 (23) 保留或去掉 U 都一样 | 2 |
| 第 28 页：R₀⁻ 自伴，能量本征值 γ 为实数 | 在第 26 页要求的复温度下都不成立，e^{2K}=2+2i 是反例 | 2、4 |
| 第 28、31–32 页：对 ln Z 平均后，随机键可换成均值 | 对任意有限图、任意实温度，凡关于均值对称的非退化分布（含高斯）都有 E[ln Z] > ln Z(均值) | 3、7 |
| 第 29–30 页：式 (35)、(36) 是特征向量 | 只要有两根实键不等，对任意 n、任意复 K₁\* 都不是 | 3 |
| 第 30–31 页：式 (38)、(39) | 与 ζ 在临界线上有零点矛盾 | 5 |
| 第 33 页：K₁ = K₀ 时零点都在式 (41) 的圆上 | 轨迹是两个圆，v=2+i 就不在式 (41) 上 | 6 |
| 第 33 页：K₁ ≠ K₀ 时零点共圆 | 式 (42) 被积因子的零点和一块 16 构型晶格的配分函数零点都不共圆 | 8 |
| 第 35 页：结论与晶格大小、周期性无关 | 3×3 环面没有一个零点在式 (41) 的圆上，2×2 环面的零点不共圆 | 9 |
| 第 28、36 页：本征值为实数，所以线外没有零点 | 有本征值全为实数、满足 Hardy 定理和对称性，却在 s=3/4 处有零点的模型 | 10 |

## 复现

需要 [elan](https://github.com/leanprover/elan)（自动装 Lean 4.37.1）、Bash 与 coreutils（Windows 用 Git Bash）、Z3（`pip install z3-solver==5.5.0.0`）。

```bash
bash scripts/verify.sh            # 构建、公理审计、16 份 Z3 查询
bash scripts/verify.sh --no-z3    # 没有 Z3 时，只查 Lean 部分，结果标为 PARTIAL
```

脚本在下列任一情况下以非零码退出：

- 构建有警告；
- 主模块里**任何**常量（含辅助引理）用到三个标准公理以外的公理，`sorry` 和 `native_decide` 都属于这种情况；
- 主定理不是 34 条，或与本页索引对不上；
- 查询文件与 `smt/SHA256SUMS` 不符；
- 任何一份查询的回答不是 `unsat`，或找不到 Z3。

在 Linux 上，`lake check --paranoid`（需要 bubblewrap）还会用 Lean 4.37.1 自带的六个内核重放全部声明。CI 每次推送都从头运行这两项检查。

每条定理对应论文哪一页、哪个式子，以及成立条件，见 [docs/lean_audit_report.md](docs/lean_audit_report.md)。[最新 Release](https://github.com/0x7E7-2023/Falsify2411_16777/releases/latest) 附有一份三页的英文报告，每处断言都给出可以手算核对的论证。

## 目录

```text
Falsify2411_16777.lean               定理与证明
Falsify2411_16777/AxiomAudit.lean    公理审计
smt/                                 16 份 QF_NRA 查询与 SHA256SUMS
scripts/verify.sh                    一键检查
docs/falsification_summary_zh.md     按论文章节列出被否定的断言
docs/report.html                     PDF 报告的源文件
docs/lean_audit_report.md            逐条定理的条件与审计结果
```

`smt/` 里的文件是求解器查询，不是可由第三方检查器重放的证明对象。除 `cert5d_3x3_no_generalized_circle` 和 `cert5d_3x3_off_axis_root` 外，公式由 Z3 的 Python 接口生成，生成脚本没有保留。

## 定理索引

命名空间 `Falsify2411_16777`。除 `eq38_contradicts_any_zero`、`eq39_undefined_at_zero` 不依赖任何公理外，其余只依赖 `propext`、`Classical.choice`、`Quot.sound`。

| 组 | 论文位置 | 定理 |
|---|---|---|
| 1 | 第 25 页，式 (28)、(29) | `eq28_not_unitary`、`eq28_is_complex_orthogonal`、`eq29_not_unitary` |
| 2 | 第 25、28 页，式 (23)、(24)、(30)、(31) | `transfer_V_not_hermitian`、`transfer_V_eq23_not_hermitian`、`eq31_sym_R0_not_hermitian_at_complex_T`、`eq30_sym_R0_not_unitary_at_real_T` |
| 3 | 第 27–30 页，式 (34)–(36) | `no_bloch_eigenvector_of_unequal_bonds`、`no_eq35_eq36_eigenvector_n2`、`inhomogeneous_exact_mean_breaks_eq34_and_eq35` |
| 4 | 第 26–28 页，式 (25)、(34) | `complex_temp_nonreal_cosh_gamma` |
| 5 | 第 30–31 页，式 (38)、(39) | `eq38_contradicts_any_zero`、`eq39_undefined_at_zero` |
| 6 | 第 33 页，式 (41) | `fisher_two_circle_identity`、`fisher_locus_iff_two_circles`、`eq41_circle_misses_fisher_point` |
| 7 | 第 28、31–32 页，式 (40) | `disorder_avg_gt_mean_bond`、`disorder_avg_ne_mean_bond_2x2`、`disorder_avg_ne_mean_bond_2x2_mixed_sign` |
| 8 | 第 33 页，K₁ ≠ K₀ | `no_circle_contains_three_distinct_reals`、`no_circle_contains_three_collinear`、`anisotropic_onsager_zeros_not_on_any_circle`、`anisotropic_onsager_zeros_not_on_any_circle_or_line`、`onsagerF_eq_integrand`、`bk_poly`、`bk_poly_eq_onsager_factors`、`bk_zeros_not_on_any_circle_or_line` |
| 9 | 第 35 页，任意晶格 | `ising_2x2_exact_poly`、`ising_2x2_zeros_not_on_unit_circle`、`ising_2x2_zeros_not_on_any_circle_or_line`、`torus3_exact_poly`、`torus3_zeros_off_fisher_locus`、`torus3_zeros_not_on_eq41_circle` |
| 10 | 第 28、35–36 页 | `selfadjoint_hardy_symmetry_not_imply_RH` |

## 勘误

如果这里误读了论文的断言，或者某条定理与本页的说法不符，请提 issue，写明定理名和论文页码。

## 引用

见 [CITATION.cff](CITATION.cff)，或使用 GitHub 页面上的 “Cite this repository”。

## 许可

[MIT](LICENSE)
