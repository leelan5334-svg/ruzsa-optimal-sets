# Ruzsa 最优集合有多少个？

[英文稿](output/pdf/affine-stabilizers.pdf) · [TeX 源码](paper/affine-stabilizers.tex) · [编译说明](paper/README.md) · [有限界](证明.md) · [统一下界](统一下界.md) · [另一种证明](加强证明.md) · [Lean 主定理](lean/RuzsaOrbit.lean) · [全量核验](verification/full.txt) · [精确枚举](verification/census.txt) · [文献核对](references/README.md)

对 $A\subseteq\mathbb Z/m\mathbb Z$，令 $r_A(s)$ 为和等于 $s$ 的有序对 $(x,y)\in A^2$ 的个数，允许 $x=y$。只考虑每个余类都能表示的集合。在这些集合中，$\max_s r_A(s)$ 的最小值是 $R_m$，恰好达到最小值的不同集合总数是 $N_m$。平移或乘以单位后，只要集合不同就另计一次。

**对所有正模数有统一下界。** 存在绝对常数 $c>0$，使得
$$
\boxed{N_m\ge c\sqrt m\,\varphi(m)\quad(m\ge1),\qquad
 N_m\ge \frac c{40}\frac{m^{3/2}}{\log\log m}\quad(\log m\ge5).}
$$
这两项都已用 Lean 4.36.0 和纯 Mathlib 证明。因此 $\liminf_{m\to\infty}\log N_m/\log m\ge3/2$，对每个固定的 $\alpha<3/2$ 都有 $N_m>m^\alpha$ 最终成立。对任意奇素数 $p$ 还有 $p(p-1)^2\le R_pN_p^2$。这推进了 [Ding 等的问题 5](https://arxiv.org/pdf/2606.11069#page=17) 的下界。完整对数渐近式和最终单调性仍未确定。

## 两个层次的结果

记 $H$ 为把某个集合 $A$ 保持不变的所有仿射变换 $x\mapsto ux+b$，其中 $u$ 可逆。最优集合的仿射像仍最优，所以 $N_m\ge m\varphi(m)/|H|$。难点在于上界 $|H|$。

| 对象 | 界 | 核验方式 |
|---|---|---|
| $1\le r_A\le C$ 的任意集合 | $\lvert H\rvert\le4C^4 4^{\omega(m)}\lvert A\rvert$ | [Lean](lean/RuzsaOrbit/Counting.lean) |
| 每个 $m\ge1$ | $m^3\le16 R_m^9 64^{\omega(m)}N_m^2$ | [Lean](lean/RuzsaOrbit/Growth.lean) |
| 每个 $m\ge1$ | $R_m\le4608$，足以独立推出增长指数 | [Lean](lean/RuzsaOrbit/Carry.lean) |
| $1\le r_A\le C$ 的任意集合 | $\lvert H\rvert\le K_C\lvert A\rvert$，常数只依赖 $C$ | [Lean](lean/RuzsaOrbit/Linear.lean) |
| 所有正模数 | $N_m\gg\sqrt m\,\varphi(m)$，充分大时又有 $N_m\gg m^{3/2}/\log\log m$ | [Lean](lean/RuzsaOrbit/TotientLog.lean) |

$\omega(m)$ 是不同素因子数，$\varphi$ 是欧拉函数。对素数幂，$\omega(m)=1$，只用 Lean 已证的有限界就有 $N_m\gg m^{3/2}$。已发表或公开的外部估计中有更小的 $R_m$ 统一上界 [128](https://arxiv.org/abs/2607.06167)，没有用它填补形式化步骤。

## 最短阅读路线

1. [主证明第 2 至 5 节](证明.md)从仿射对称性出发。两个不平凡的乘子若各自固定一点，就会限制这两点在哪些素数上必须同余。接着利用 $2x$ 的表示数和两点的像限制变换个数。
2. [主证明第 6、7 节](证明.md)用有限域中的三条抛物线和四种进位修正，把绝对有界性和增长指数连在一起。
3. [统一下界第 1 至 4 节](统一下界.md)先从带权集合族中选出互不相交的素数集，再把模素数的作用提升到素数幂坐标。取 $a,x,y\in A$ 使 $x+y=2a+1$。三个点的像就能区分 $r$ 个变换的全部 $2^r$ 个子集，每个点却至多有 $C$ 种像。故 $2^r\le C^3$，从而去掉 $4^{\omega(m)}$。
4. [统一下界第 5、6 节](统一下界.md)用轨道大小和约数的对数矩推出两项计数下界。$K_C$ 很大，具体模数更适合代入显式不等式。另有[使用实权重集合族的证明](加强证明.md)，可独立比较。

## 源码与复核

| 文件 | 核心内容 |
|---|---|
| [Core](lean/RuzsaOrbit/Core.lean) · [Affine](lean/RuzsaOrbit/Affine.lean) | 最优值和集合总数、轨道计数、平移周期、交换子 |
| [Reflection](lean/RuzsaOrbit/Reflection.lean) · [Support](lean/RuzsaOrbit/Support.lean) | 主单位的幂、素数集合、同余类的和集大小 |
| [Counting](lean/RuzsaOrbit/Counting.lean) · [Prime](lean/RuzsaOrbit/Prime.lean) | 两点确定变换、稳定子上界、奇素数改进 |
| [Curves](lean/RuzsaOrbit/Curves.lean) · [Carry](lean/RuzsaOrbit/Carry.lean) | 平面上最多 18 种有序表示、循环群上的统一常数 |
| [Growth](lean/RuzsaOrbit/Growth.lean) · [主文件](lean/RuzsaOrbit.lean) | $64^{\omega(m)}$ 的控制、对数下界和每个 $\alpha<3/2$ 的最终不等式 |
| [Mask](lean/RuzsaOrbit/Mask.lean) · [MaskColour](lean/RuzsaOrbit/MaskColour.lean) · [MaskBudget](lean/RuzsaOrbit/MaskBudget.lean) | 有限抽样、条件期望、每轮的整数估计 |
| [Fragments](lean/RuzsaOrbit/Fragments.lean) · [FragmentCost](lean/RuzsaOrbit/FragmentCost.lean) · [MaskRounds](lean/RuzsaOrbit/MaskRounds.lean) | 保留重数的缩小步骤、期望损失、选出互不相交的集合 |
| [Active](lean/RuzsaOrbit/Active.lean) · [Component](lean/RuzsaOrbit/Component.lean) · [LocalPower](lean/RuzsaOrbit/LocalPower.lean) | 从点稳定子选乘子，再提升到素数幂坐标 |
| [Cancellation](lean/RuzsaOrbit/Cancellation.lean) · [Teams](lean/RuzsaOrbit/Teams.lean) · [Displacements](lean/RuzsaOrbit/Displacements.lean) | 消去共用坐标的乘法部分、选取变换、子集位移可加 |
| [Linear](lean/RuzsaOrbit/Linear.lean) | $2^r\le C^3$、统一线性界及 $N_m\gg\sqrt m\,\varphi(m)$ |
| [PrimeLogs](lean/RuzsaOrbit/PrimeLogs.lean) · [DivisorMass](lean/RuzsaOrbit/DivisorMass.lean) · [TotientLog](lean/RuzsaOrbit/TotientLog.lean) | 素因子对数和、约数的对数矩、$\log\log m$ 推论 |

在工作区根目录运行 `& .\problems\RuzsaOrbit\verify.ps1`。附加 `-LeanOnly` 可跳过有限枚举，附加 `-Record` 则在全套通过后刷新[记录](verification/full.txt)。脚本核对 9 个锁定依赖的 Git 版本，按顺序重编本题的所有模块，视警告为错误，并核对 [172 个声明的公理依赖](lean/Audit.lean)。公理仅为 `propext`、`Classical.choice` 和 `Quot.sound` 的子集。

本机使用独立的 `.build` 和只读依赖缓存 `.lake/packages`。在其他机器上可进入 [lean](lean)，按 `lean-toolchain` 和 `lake-manifest.json` 配置 Lake 依赖与缓存，运行 `lake build` 和 `lake env lean Audit.lean`。若已有同版本的依赖，可用 `RUZSA_PROJECT` 指向含 `.lake/packages` 的项目，用 `RUZSA_LEAN` 指定可执行文件，再运行 `python tools/verify.py`。

在本题目录中用 Python 3.10 或更高版本运行以下命令，无需第三方库。

~~~powershell
python tools/census.py 19
python tools/census.py 10007 --basis
python tools/check.py
python tools/check_linear.py
~~~

第一条给出 $R_{19}=4$、$N_{19}=114$，共一个仿射轨道，稳定子大小为 3。第二条只构造具有统一上界的集合，不检验最优性。第三条从头枚举 $1\le m\le20$，再用无剪枝的独立算法核对到 $m=12$。另有模 4 条件的反例、22 个有限域平面和 112 个循环群构造测试，见[完整数据](verification/census.txt)。

第四条检验 680 个允许重复成员的集合族、模 36,960 的非零平移例子，以及 $m\le10000$ 的欧拉乘积和约数对数矩。见[独立脚本](tools/check_linear.py)和[检验记录](verification/full.txt)。
