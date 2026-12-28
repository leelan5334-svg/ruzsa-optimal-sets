# Ruzsa 最优集合个数的文献与核验边界

[结果入口](../README.md) · [主证明](../证明.md) · [统一下界](../统一下界.md) · [另一种证明](../加强证明.md) · [核验记录](../verification/full.txt)

按北京时间 2026 年 12 月 27 日核对。这里把最优的表示上限 $R_m$、单个集合的大小 $|A|$ 和最优集合的总数 $N_m=|\mathcal A_m|$ 分开。三个量的估计不能互相替代。

## 题目与可比较的下界

- Y. Ding, H. Li, J. Li, W. Niu, X. Zhao, [*Adjacent comparison bounds and extremal sets for Ruzsa numbers*](https://arxiv.org/abs/2606.11069)。[第 17 页问题 5 和命题 5.6](https://arxiv.org/pdf/2606.11069#page=17)询问 $\log N_m$ 的渐近式以及 $N_m$ 是否最终不减，给出充分大时 $N_m\ge\sqrt{m/191}$，以及一个对数上界。[第 18 页备注 5.1](https://arxiv.org/pdf/2606.11069#page=18)已写出 $N_m\ge m\varphi(m)/|\mathrm{AffStab}(A)|$。若在无穷多个模数上有一个最优集合的稳定子不超过 $C|A|^2$，该备注还给出那些模数上的 $\varphi(m)/(191C)$ 下界。
- 本项目证明了所有模数的稳定子估计，对满足 $1\le r_A\le C$ 的每个集合都适用。[已经形式化的界](../lean/RuzsaOrbit/Counting.lean)为 $4C^4\,4^{\omega(m)}|A|$，足以把 $\liminf \log N_m/\log m$ 的下界提高到 $3/2$。[新的形式化证明](../lean/RuzsaOrbit/Linear.lean)将其改为 $K_C|A|$。两条论证都不需要假设存在额外对称性很少的最优集合。
- Y. Ding, Y.-C. Sun, L. Zhao, [*An improved upper bound on the Ruzsa number*](https://arxiv.org/abs/2607.06167)，[定理 1.1 和 1.3](https://arxiv.org/pdf/2607.06167#page=1)。定理 1.1 给出每个 $m$ 的 $R_m\le128$。有限域二次曲线也是这方面的已有方法。主证明第 7 节采用三条抛物线和四种进位修正，独立核验了较宽的常数 4608，足以完整推出所需的增长指数。这里没有改进 128。
- 精确枚举的 $m\le20$ 数据用于检查定义和轨道计数。[本地程序](../tools/census.py)直接保留每一个不同的最优子集，另计仿射轨道。某个最优例子的存在性、最优例子有多少种基数以及轨道数，和这里所数的不同集合总数是不同的问题。

## 加强证明的工具

- K. Frankston, J. Kahn, B. Narayanan, J. Park, [*Thresholds versus fractional expectation-thresholds*](https://arxiv.org/abs/1910.13433)。另见 E. Mossel, J. Niles-Weed, N. Sun, I. Zadik, [*A second moment proof of the spread lemma*](https://arxiv.org/abs/2209.11347)。[有限计数版本](../统一下界.md)和[实权重版本](../加强证明.md)都使用集合族逐步缩小的思路。这里元素是不同素数，包含某个子集的概率由这些素数的乘积控制，集合没有统一的基数上界。所需的带权版本在正文独立证明。
- J. B. Rosser, L. Schoenfeld, [*Approximate formulas for some functions of prime numbers*，定理 15、式 (3.41)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=9)，*Illinois Journal of Mathematics* 6 (1962), 64–94。这是 $m/\varphi(m)=O(\log\log m)$ 的经典来源。[本项目的证明](../lean/RuzsaOrbit/TotientLog.lean)独立从约数的对数矩给出 $\log m\ge5$ 时 $m\le40\varphi(m)\log\log m$，无需引用这一外部定理。
- 主证明的形式化使用固定版本 Mathlib 的[提升指数公式](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Multiplicity.lean)、[二次特征](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean)和[伯特兰定理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bertrand.lean)。所有 Lean 依赖版本见 [lake-manifest.json](../lean/lake-manifest.json)。

## 查重和结论范围

复查了原文、后续上界与公开检索结果，关键词包括 `Ruzsa numbers`、`extremal sets`、`optimal bases`、`affine stabilizer`、`Problem 5`、`bounded representation function`、`spread lemma`。可访问的资料中未找到上述一般模数计数下界的相同陈述。这不构成优先权保证。没有向任何平台投稿或联络作者。

[主定理](../lean/RuzsaOrbit.lean)明确断言每个 $\alpha<3/2$ 对所有充分大的 $m$ 都有 $N_m>m^\alpha$。既没有给出与之匹配的上界，也没有判断 $N_m$ 是否最终不减。[统一稳定子上界](../统一下界.md)及其计数推论均已形式化。另文保留的实权重版本和三变换合成法仅作独立的纸笔论证。
