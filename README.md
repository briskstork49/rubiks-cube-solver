# Rubik's Cube Solver

[![Competition](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/competition.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Rank](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Reward](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A from-scratch Kociemba two-phase Rubik's Cube solver for the make.fun
competition `rubiks-cube-solver-01-run-20261206`. It reads 54-character
facelet strings (Kociemba U/R/F/D/L/B order), solves each cube with an
iterative-deepening two-phase search (phase-1 corner-twist / edge-flip /
UD-slice pruning, phase-2 corner-permutation / edge-permutation / slice
pruning), verifies every solution by replay, and writes space-separated
moves. All pruning and move tables are generated at startup; the search is
budgeted by node count only, so two runs are byte-identical.

Practice set: 10/10 solved, total score 615,588 (baseline 585,405),
average 21.0 moves, ~26 s for the full set.
