# Independent Verification Guide — The Two-Colour Erdős–Rothschild Problem for Consecutive Cliques (Lean 4)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip `RothschildBalance-4.36.0-kernel.zip` (11.56 MB, SHA-256 `27460d5c8c66a0ff6636365c97480fa330a37075ac095656afd1cb7d13e3fb74`).
3. Run from the extracted root directory:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

### Expected Output (Exit Code `0`)
- `SHA-256 a8066903c05bb11c2ab82e088515f6d3842ab520ef83a796c93709e526079402` (`rothschild-balance.jsonl`, 73,103,929 bytes, 10,369 theorem entries)
- **15 verified targets** (`RothschildBalance` & `RB`): `local_moves`, `discrete_shape`, `integer_optimum`, `score_normalization`, `turan_count`, `fixed_pattern_limit`, `residue_asymptotics`, `model_cliques`, `graph_lower_bound`, `stability_interface`, plus 5 graph-colouring/clique lemmas in `RB`.
- `Axioms Classical.choice, Quot.sound, propext` · `Lean default kernel accepts the solution` · `leanchecker exit 0`
