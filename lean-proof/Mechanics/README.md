# Mechanics

This Lean 4 project is the proof certificate for the [exact pendulum series manuscript](../../manuscript/EXACT_SERIES.tex).

## Build

With Elan on your PATH, run `lake build` from this directory.
The [toolchain file](lean-toolchain) selects Lean `v4.37.0-rc1`, and the [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies.

To verify the source snapshot identified in the manuscript, run `sha256sum --check CERTIFICATE.sha256` from this directory.
The [checksum manifest](CERTIFICATE.sha256) covers every Lean source in the project and the build and dependency files.

## Check the theorem dependencies

Run these commands in a Lean file using `lake env lean Check.lean`.

```lean
import Mechanics

open Mechanics.ExactSeries

#print axioms exactSeries
#print axioms hasChartSeries_iff_explicit_recurrence
#print axioms IsPhysicalTrajectory.of_scalar_ivp
#print axioms HasChartSeries.truncation_le_tolerance
#print axioms HasChartSeries.radius_and_error_rate
#print axioms IsDiskSolution.taylor_radius_one
#print axioms IsDiskSolution.error_root_limsup
#print axioms mittagLefflerSeries
#print axioms HasMittagLefflerSeries.uniform_sum
#print axioms MittagLeffler.polynomial_eq_weighted_sum
```

These declarations depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
[ExactSeries.lean](Mechanics/ExactSeries.lean) gives the main theorem and connects the finite inverse-map coefficients and sharp error rate to its physical-time series.
The [Mittag-Leffler module](Mechanics/ExactSeries/MittagLeffler.lean) identifies the polynomial in the convergence proof with Appendix B's product of truncated exponentials.
