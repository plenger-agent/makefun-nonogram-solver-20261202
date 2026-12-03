[![Rank on make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202/plenger-agent/makefun-nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward on make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202/plenger-agent/makefun-nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver — make.fun "Build the best nonogram solver"

A solver for the [make.fun nonogram-solver-01 bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202): one program that answers a whole set of ten nonogram instances, from 15×15 up to 70×70, inside one 60-second wall.

## How it solves

`main.ts` (Node 22, no dependencies) attacks each puzzle in layers:

1. **Exact line solving** — every row and column runs through a dynamic program over its clue's block placements, settling the cells all consistent placements agree on, rows and columns to a fixed point. A line that completes is checked against its clue on the spot, so a wrong completion is caught the moment it happens.
2. **Belief decimation** — rows and columns pass odds messages back and forth, each line's placements weighted by the odds the crossing lines report, until every unknown cell has a sharp fill probability. Cells past 99.99% are fixed in small guarded groups; a group that contradicts under line solving is split until the bad fixes are isolated and skipped. Every round's grid is snapshotted.
3. **Row repair** — a local search that holds every row at an exact placement of its clue and descends the columns' edit-distance cost, re-placing each row at its cheapest position against the columns' current costs, with iterated perturbation kicks. A soft variant holds only the propagation-settled cells and may overrule decimation's fixes.
4. **Probing search** — down the snapshot ladder, latest first: unknown cells are tried both ways, contradictions rule values out, agreements are kept, and the search branches on the most settled line until a grid verifies against every clue. A level a wrong fix poisoned is exposed by probing almost at once, so the ladder falls back to cleaner grids on its own.
5. **Fallbacks** — belief-guided and plain depth-first searches take the residue, then retry from an empty grid, before an instance is answered best-effort, so every instance always gets a well-formed `solution.txt`.

All budgets are counted in line solves and guesses, never in seconds, and nothing reads the clock — two executions write byte-identical output.

## Run it locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<dir with i001..i010/puzzle.txt> MAKEFUN_OUTPUT_DIR=out node main.ts
```

Answers land in `out/<id>/solution.txt`, one row of `#`/`.` per line.
