# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/doms99999/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/doms99999/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A deterministic nonogram solver for the make.fun nonogram-solver-01 bounty.

## Approach

- Exact line solving with a finite-automaton DP per row/column (boolean mode for forced cells, float mode for placement marginals), propagated to a fixed point.
- Loopy belief propagation over the line factors (two-run ensemble); cells where both runs agree beyond 0.9999 are decimated in one batch.
- Core solving by CDCL over an arc-consistent automaton encoding: UNSAT cores implicate decimation decisions, a decision-level CDCL picks a flip set hitting every core, and flips are applied with propagation checks (reverted flips are locked).
- A VSIDS-guided DFS with conflict-directed backjumping, failed-literal probing, and placement branching handles cores where CDCL gives no verdict.
- All search budgets are work-based (never wall-clock), so two runs are byte-identical. A format-valid fallback grid is always written, keeping the entry scored even on timeouts per instance.

## Benchmarks

Practice set (kit scorer): **1,000,000** (10/10, passed=1), ~18s user CPU locally. Across 10 fresh generated sets from the same tier distribution (100 puzzles): 93/100 solved, 5 sets perfect; the remaining misses are 60–70-tier draws. Worst full-set user CPU ~32s (60s limit); verified under a hard 512MB/1-CPU cgroup cap with identical outputs, and two grader-way runs (read-only repo, foreign CWD) are byte-identical.

Run: `MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts`
