# Shared & Vendored Module Boundaries (`lean/`)

This index summarizes the reuse boundaries between vendored upstream mathematical kernels (`lean/vendor/`) and project-authored physical and operational modules (`lean/SixBirdsQGGR/`).

## Vendored Upstream Libraries (`lean/vendor/`)

| Directory | Upstream Source | Role & Reuse Boundary |
|---|---|---|
| `lean/vendor/xi/` | *Adequacy Residuals and Blind-Spot Currency* (`XiCore`, CC BY 4.0) | Abstract linear adequacy residual and blind-spot currency lemmas; physical operational applications require project-authored applicability proofs. |
| `lean/vendor/tower/` | *Six Birds Foundations VIII / Does the Ladder Compose* (`LadderCompose`) | Rational-kernel two-rung reached-tower library; real-valued operational ports and multirung bridges live under `SixBirdsQGGR/Routes/NestedTower/` and `SixBirdsQGGR/Towers/`. |
| `lean/vendor/quantum/` | *A Six Birds Eye View of Quantum Theory* (`Sbtq`) | Quantum-operator pinching modules compiling unchanged under Lean 4.28.0. |
| `lean/vendor/locality/` | *Six Birds Foundations IV* (`Locality.lean`, `DescentRepair.lean`) | Abstract locality and descent-repair kernels; physical locality requires constructing local history, Choi quotient, and update maps in `SixBirdsQGGR/`. |
| `lean/vendor/born/` | *An Audited Born Calculus on a Pre-Physical Stochastic Substrate* (`BornCalculus`, MIT / CC BY 4.0) | Pre-physical stochastic substrate and real rebit frame-metric-positive state space; distinct from physical recognition, strict-join packages, and dynamics. |

Separately, `lean/vendor/standalone/` and `lean/vendor/xiv/` hold self-contained helper packages authored for this project.

## Shared Modules & Withheld Unbuffered Clock Boundary

Ten supporting modules in `lean/SixBirdsQGGR/Completion/` are shared with the buffered gravitational-transport construction (`TransportWindow.lean`, `TransportHeadline.lean`, `Stage4BufferedReturn.lean`). Reusing those supporting modules confers **zero acceptance** on the earlier unbuffered Newtonian clock schedule, which triggered prematurely in `(-5/8, 0)` when the source was off and remains explicitly withheld.
