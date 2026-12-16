# 相邻禁团的两色 Erdős–Rothschild 问题：Pikhurko–Staden 猜想 1.14（Lean 4）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#核验摘要与-ai-贡献声明)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#核验摘要与-ai-贡献声明)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (4 页)](paper/rothschild_balance_paper.pdf) · [独立核验指南](verify/AGENT_VERIFY_GUIDE.md)

本项目使用 **Lean 4.36.0 + 纯 Mathlib** 无条件形式化并**闭合了 Pikhurko–Staden (*Forum Math. Sigma* 12:e8, 2024) 猜想 1.14 对任意固定 $k \ge 3$ 的情形**（将原文的 $3 \le k \le 10$ 推进到所有 $k \ge 3$）：Lean 语料完整验证了全部新证明的整数优化核心（两类严格局部变换、离散对数凹性、互素无并列、逐余数类渐近乘数、多部星染色与极大团计数，以及对接原文稳定性归约的清晰接口）。

---

## 核心形式化入口

- **15 条顶层验证定理**（`RothschildBalance` 与 `RB`）：`local_moves`、`discrete_shape`、`integer_optimum`、`score_normalization`、`turan_count`、`fixed_pattern_limit`、`residue_asymptotics`、`model_cliques`、`graph_lower_bound`、`stability_interface` 及 `RB` 下的 5 条图染色/极大团引理。

---

## 零依赖离线内核复验（无需安装 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载无二进制跨平台内核包 `RothschildBalance-4.36.0-kernel.zip`（11.56 MB），解压后使用官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

预期核验输出（退出码 `0`）：
- `SHA-256 a8066903c05bb11c2ab82e088515f6d3842ab520ef83a796c93709e526079402`（`rothschild-balance.jsonl`，73,103,929 字节，10,369 条定理）
- 公理严格限定为 `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## 核验摘要与 AI 贡献声明

- **证明语料规模**：22 个纯 Mathlib Lean 4.36.0 模块，零 `sorry`、零自定义公理。
- **AI 贡献声明**：本研究通过人机协作完成。核心数学证明与纯 Mathlib 的 Lean 4 形式化工作**主要由 AI 系统完成**（GPT-6.3-Astra，经由 Dots 与 Codex）；**Gemini 4 Neon**（经由 Antigravity）协助完成独立审计、无二进制跨平台验算包封装、论文排版、双语说明与仓库整理。人类作者负责选题定向、工作流编排、独立复核及学术规范把关，并对公开发布的全部内容负责。
