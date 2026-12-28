# Ruzsa 最优集合计数

**Affine stabilizers and the number of optimal Ruzsa sets** · 2026-12-28 复核版

在循环群中，用有序对计数，允许两项相同。要求每个余数均可表示，令最大表示数最小。满足最优条件的不同集合总数记作 $N_m$。已证明

$$
N_m\gg\sqrt m\,\varphi(m),\qquad N_m\gg\frac{m^{3/2}}{\log\log m}\quad(m\to\infty).
$$

第一个不等式适用于所有正模数。证明给出仿射稳定子的一致线性上界。计数区分不同仿射像。完整对数渐近和最终单调性仍待确定。

## 阅读顺序

[中文成果摘要](RESULTS.md) · [复核记录和复现方法](VERIFY.md) · [下一步的研究价值](RESEARCH.md)

[主证明](problems/RuzsaOrbit/证明.md) · [统一下界](problems/RuzsaOrbit/统一下界.md) · [另一条证明](problems/RuzsaOrbit/加强证明.md) · [英文研究稿](problems/RuzsaOrbit/output/pdf/affine-stabilizers.pdf) · [Lean 主定理](problems/RuzsaOrbit/lean/RuzsaOrbit.lean) · [小模数枚举](problems/RuzsaOrbit/verification/census.txt) · [文献与问题](problems/RuzsaOrbit/references/README.md)

[仿射轨道枚举](problems/RuzsaOrbit/tools/census.py) · [表示数与稳定子测试](problems/RuzsaOrbit/tools/check_linear.py)

## 怎样检查

仓库根目录使用 Python 3.11 或更新版本运行下列命令。第一条仅依赖标准库。第二条需要固定版本的 Lean 4.36.0、Mathlib 和对应检查程序。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

[本轮检查记录](review/checks.txt)包含 172 项具名定理的导出指纹和 6 个检查程序对相同证明项的验收结果。[有限计算](review/computations.txt)另列。证明的范围以数学定义及实际导出的声明为准。

研究、证明整理和代码有 AI 参与。本记录不作首创性、平台验收或同行评审认定。相关出处随各篇正文列出。[依赖许可](licenses)保留原有归属。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [ruzsa-optimal-sets](https://github.com/leelan5334-svg/ruzsa-optimal-sets) · Ruzsa 最优集合计数 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。
