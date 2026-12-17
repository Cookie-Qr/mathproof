> **直接在线阅读（无需下载）**：[Lean 源码目录](Iteration/lean) · [完整构造](Iteration/lean/Complete.lean) · [最终定理与公理审计](Iteration/lean/Audit.lean) · [中文自然语言证明](ProofExplainer/自然语言证明.md) · [复验说明](ProofExplainer/跨环境复验.md)

# 正整数迭代方程的 Lean 4 构造证明

证明存在正整数上的单射 f，使任意正整数 a,b 满足

    (f^{f(b)}(a) + f^{f(a)}(b)) / f^{f(ab)}(a+b) = 2^(ab) - 1

这里上标是迭代次数，分数在有理数中求值。

- 最终定理：Iteration/lean/Audit.lean 中的 Iteration.original_problem。
- 完整构造：Iteration/lean/Complete.lean；无额外数学假设。
- 中文详细自然语言证明：ProofExplainer/自然语言证明.md。
- 独立依赖安装与复验：ProofExplainer/跨环境复验.md。

工具链为 Lean 4.19.0 及同版本 Mathlib。最终公理审计仅使用 Lean 标准的 propext、Classical.choice 和 Quot.sound。运行验收脚本，不要只运行 lake build。



## 正式下载

请从 [v1.0.0 发布页](https://github.com/Cookie-Qr/mathproof/releases/tag/v1.0.0) 下载。完整目录和上述路径都在 [源码包（76 个文件）](https://github.com/Cookie-Qr/mathproof/releases/download/v1.0.0/mathproof-public-source-v2.zip) 里；不要用 GitHub 自动生成的 Source code ZIP 替代。

另附 [中文讲解视频（MP4）](https://github.com/Cookie-Qr/mathproof/releases/download/v1.0.0/mathproof-explainer-zh.mp4) 和 [中文字幕（SRT）](https://github.com/Cookie-Qr/mathproof/releases/download/v1.0.0/mathproof-explainer-zh.srt)。
