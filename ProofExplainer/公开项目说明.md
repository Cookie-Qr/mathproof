# 正整数迭代方程的 Lean 4 构造证明

证明存在正整数上的单射 f，使任意正整数 a,b 满足

    (f^{f(b)}(a) + f^{f(a)}(b)) / f^{f(ab)}(a+b) = 2^(ab) - 1

这里上标是迭代次数，分数在有理数中求值。

- 最终定理：Iteration/lean/Audit.lean 中的 Iteration.original_problem。
- 完整构造：Iteration/lean/Complete.lean；无额外数学假设。
- 中文详细自然语言证明：ProofExplainer/自然语言证明.md。
- 独立依赖安装与复验：ProofExplainer/跨环境复验.md。

工具链为 Lean 4.19.0 及同版本 Mathlib。最终公理审计仅使用 Lean 标准的 propext、Classical.choice 和 Quot.sound。运行验收脚本，不要只运行 lake build。

