# 论文 arXiv:2411.16777v4 中已被否定的断言

对象：Zhidong Zhang, *Equivalence between the zero distributions of the Riemann zeta function and a two-dimensional Ising model with randomly distributed competing interactions*, *Phys. Lett. A* 591 (2026) 131910。页码和式号按 arXiv v4 的 46 页 PDF。

下面每一条都先写论文的断言，再写反例。标“Lean”的已由 Lean 检查，标“查询”的由 Z3 检查，标“常规数学”的是书面论证。量化范围和条件见 [lean_audit_report.md](lean_audit_report.md)。

## 1. 定理 1 的证明（第 15–26 页）

**“旋转矩阵是幺正的”（第 25 页）。不成立。** 式 (28) 的块满足 R₁ᵀR₁=I，是复正交矩阵。R₁†R₁ 的 (0,0) 元是 1+2s²，只要 s≠0 就不等于 1。式 (29) 的矩阵和对称化乘积 R₁R₂R₁ 同样不幺正。
Lean：`eq28_not_unitary`、`eq28_is_complex_orthogonal`、`eq29_not_unitary`、`eq30_sym_R0_not_unitary_at_real_T`。查询：`cert1`、`cert1b`。

**配分函数等于 ζ(s)（第 20 页，式 (21)）。在临界线上不成立。** 级数 ∑n^(−s) 只在 Re s>1 收敛，临界线上它发散，不能表示配分函数（常规数学）。

## 2. 定理 2 的证明（第 27–28 页）

**“转移矩阵 V 自伴”（第 28 页）。不成立。** 第 22 页定义 V=V₂V₁。n=2 时 V₂V₁ 不厄米，式 (23) 保留或去掉翻转算符 U 都一样。
Lean：`transfer_V_not_hermitian`、`transfer_V_eq23_not_hermitian`。

**“R₀⁻ 自伴”（第 28 页）。在论文要求的复温度下不成立。** 第 26 页写明温度必须取复值。e^(2K)=2+2i 时，式 (31) 的块 a 对角元虚部为 297/520，厄米矩阵的对角元必须是实数。
Lean：`eq31_sym_R0_not_hermitian_at_complex_T`。

**“所有能量本征值 γ 为实数”（第 28 页）。在论文要求的复温度下不成立。** 同一温度下，对任何 cos ω，式 (34) 右侧虚部都是 297/520，所以 γ 不可能是实数。
Lean：`complex_temp_nonreal_cosh_gamma`。

**“由此证明只有一条临界线，线外没有零点”（第 28 页，第 35、36 页重复）。推不出来。** Lean 给出一个模型：H 对称、本征值全为实数，1/2+iE 都是零点，临界线上有任意高的零点，零点集满足 ζ 的两种对称性，却在 s=3/4 处还有一个零点。缺的前提是“每个零点都来自某个本征值”，而这正是定理 5 要证的结论。
Lean：`selfadjoint_hardy_symmetry_not_imply_RH`。

## 3. 定理 3 的证明（第 29–31 页）

**式 (35)、(36) 是 R₀⁻ 的特征向量（第 29–30 页）。随机键不全相等时不成立。** 只要有两根实键不等，对任意 n、任意复 K₁\*，形如 ηʲ(a,b) 的向量都不是 R₁R₂R₁ 的特征向量，式 (35)、(36) 都是这种形式。n=2 时又直接用 4×4 矩阵验证了一遍。
Lean：`no_bloch_eigenvector_of_unequal_bonds`、`no_eq35_eq36_eigenvector_n2`。

**式 (38)（第 30 页）。不成立。** 右边是单个指数函数，处处非零，于是 ζ 在临界线上没有零点，与论文第 36 页自己引用的 Hardy 定理矛盾。
Lean：`eq38_contradicts_any_zero`。

**式 (39)（第 30–31 页）。在零点处没有定义。** ζ=0 时等式里的对数不存在。
Lean：`eq39_undefined_at_zero`。

## 4. 定理 4 的证明（第 31–35 页）

**对 ln Z 平均后，随机键可换成均值 K₀（第 28、31–32 页，式 (40)）。不成立。** 对任意有限图、任意实温度和任意偏移 δ，只要 δ 的能量不是常数，就有 Z(J₀+δ)·Z(J₀−δ)>Z(J₀)²。取对数后按 ±δ 配对求平均，得 E[ln Z]>ln Z(J₀)。凡是关于均值对称的非退化分布都适用，包括第 16 页指定的高斯分布。取对数和求平均这一步是常规数学。
Lean：`disorder_avg_gt_mean_bond`，2×2 环面上的具体数值见 `disorder_avg_ne_mean_bond_2x2`、`disorder_avg_ne_mean_bond_2x2_mixed_sign`。查询：`cert6`、`cert6b`、`cert6c`，覆盖全部正实数温度。
单个样本的谱也对不上：两根键取 2K=3 ln 2 与 −ln 2 时，迹是 1445/64，均值键的迹是 85/8（Lean：`inhomogeneous_exact_mean_breaks_eq34_and_eq35`）。

**K₁=K₀ 时零点都在式 (41) 的圆上（第 33 页）。不成立。** 同一个铁磁模型的零点轨迹 |sinh 2K|=1 是两个圆，|v+1|=√2 和 |v−1|=√2，式 (41) 只有前一个。例如 v=2+i 使式 (42) 的被积因子为零，却不在式 (41) 的圆上。
Lean：`fisher_two_circle_identity`、`fisher_locus_iff_two_circles`、`eq41_circle_misses_fisher_point`。

**K₁≠K₀ 时零点共圆（第 33 页）。不成立。** 取 K₁=2K、K₀=K：

1. 式 (42) 被积因子的四个零点，在论文指定的 X=e^(−K₁−K₀) 和 v 两个平面上都不在同一个圆或直线上。Lean：`anisotropic_onsager_zeros_not_on_any_circle`、`anisotropic_onsager_zeros_not_on_any_circle_or_line`，用到几何引理 `no_circle_contains_three_distinct_reals`、`no_circle_contains_three_collinear`。查询：`cert4`、`cert4b`、`cert4c`。
2. 真实晶格的配分函数也是如此。取 Brascamp–Kunz 边界的 16 构型晶格，它的配分函数恰好等于两个被积因子的乘积，全部零点不在同一个圆或直线上。Lean：`onsagerF_eq_integrand`、`bk_poly`、`bk_poly_eq_onsager_factors`、`bk_zeros_not_on_any_circle_or_line`。最后一条用到两个负实根，它们由中间值定理保证存在（常规数学）。

**结论与晶格大小、周期性无关（第 35 页）。不成立。**

| 晶格 | 结果 | 依据 |
|---|---|---|
| 3×3 各向同性铁磁环面 | 多项式 102q¹²+144q¹⁰+198q⁸+48q⁶+18q⁴+2，q=e^(−2K)。没有一个零点在式 (41) 的圆上，也没有一个满足 \|sinh 2K\|=1 | Lean：`torus3_exact_poly`、`torus3_zeros_off_fisher_locus`、`torus3_zeros_not_on_eq41_circle` |
| 2×2 环面，键 (3,−1)，等价于铁磁键 (1,1) | 多项式 2(u⁸+6u⁴+1)。零点在 u=e^(−2K) 和 tanh K 平面上不在同一个圆或直线上，也没有一个在 \|u\|=1 上 | Lean：`ising_2x2_exact_poly`、`ising_2x2_zeros_not_on_unit_circle`、`ising_2x2_zeros_not_on_any_circle_or_line` |
| 2×2 环面，键 (2,−1)，等价于 (½,½) | 五个不同零点不在同一个圆或直线上 | 查询：`cert5`、`cert5b`、`cert5c` |
| 3×3 环面，列键 (1,−1,1) | 零点不在同一个圆或直线上 | 查询：`cert5d`（三份） |
| 2×3 环面，列键 (1,−1,1) | 八次因子的根都不在 \|x\|=1 上 | 查询：`cert5e` |

## 5. 定理 5 的证明（第 35–36 页）

证明依靠两条：定理 2 的“本征值为实数，所以线外没有零点”，定理 4 的“零点都在单位圆上，所以只有一条临界线”。前一条的推理不成立，见第 2 节。后一条依赖的共圆断言不成立，见第 4 节。

## 6. 两处事实错误（常规数学与文献）

- 第 10 页由式 (12) 的 M(x)=O(x^(1/2+ε)) 推出“广义黎曼猜想”。这个估计只涉及 ζ(s)，对应的是普通黎曼猜想。
- 第 3、36 页称已验证 100 billions（10¹¹）个零点并引文献 [20]。该文献（Gourdon）的题名就是“前 10¹³ 个零点”。

## 7. 相关文献

- H. J. Brascamp, H. Kunz, *J. Math. Phys.* 15 (1974) 65。第 4 节所用边界条件的出处，16 构型的乘积公式由本包独立证明。
- D. Schumayer, D. A. W. Hutchinson, *Rev. Mod. Phys.* 83 (2011) 307，即论文文献 [58]（核对的是 arXiv:1101.3116v1）。其中得到 ζ 因子的式子含波函数并对 λ 求和，论文式 (38) 只取了单项。
