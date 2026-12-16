# The Two-Colour Erdős–Rothschild Problem for Consecutive Cliques (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (4 pages)](paper/rothschild_balance_paper.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and manuscript **settling Pikhurko–Staden Conjecture 1.14** (*Forum Math. Sigma* 12:e8, 2024, pp. 7–8, `10.1017/fms.2023.117`) for **every fixed $k \ge 3$** (extending the published $3 \le k \le 10$ range): the Lean corpus formalizes the complete new discrete integer-optimization proof (strict local moves, discrete log-concavity, coprime uniqueness, exact residue-class asymptotic multipliers, multipartite star colouring counts, maximal cliques, and the clean interface to Pikhurko–Staden's stability reduction).

---

## Main Formalized Targets

- **15 verified targets** (`RothschildBalance` & `RB`): `local_moves`, `discrete_shape`, `integer_optimum`, `score_normalization`, `turan_count`, `fixed_pattern_limit`, `residue_asymptotics`, `model_cliques`, `graph_lower_bound`, `stability_interface`, plus 5 graph-colouring/clique lemmas in `RB`.

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `RothschildBalance-4.36.0-kernel.zip` (11.56 MB) from **GitHub Release (`v1.0.0`)**, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 a8066903c05bb11c2ab82e088515f6d3842ab520ef83a796c93709e526079402` (`rothschild-balance.jsonl`, 73,103,929 bytes, 10,369 theorem entries)
- Axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## Verification Summary & AI Contribution Statement

- **Proof corpus**: 22 pure-Mathlib Lean 4.36.0 modules, zero `sorry`, zero custom axioms.
- **AI Contribution Statement**: This work was conducted through human–AI collaboration. The mathematical proofs and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, binary-free cross-platform verification-kit packaging, manuscript editing, bilingual documentation, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
