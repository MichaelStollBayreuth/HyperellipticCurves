/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log
public import HyperellipticCurves.Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

import HyperellipticCurves.Mathlib.NumberTheory.Padics.PadicVal.Defs
import HyperellipticCurves.Series.MvPSeries

/-!
# Integrality of the scaled formal logarithm

Over a local ring of residue characteristic `p`, the coefficients of the formal logarithm
`ChabautyColeman.FormalGroupLaw.log` of a base-changed formal group law have only `p`-power
denominators (`ChabautyColeman.FormalGroupLaw.coeff_log_map_padic`).
`ChabautyColeman.FormalGroupLaw.coeff_log_map_scale` and
`ChabautyColeman.FormalGroupLaw.exists_integral_scaled_log` turn that into integrality after
scaling the variables by a uniformizer `π` with `p ∣ π ^ e` and `p > e + 1`
(`IsUniformizer π p e`). (The formal exponential — the compositional inverse of `log` — is
formalized in `HyperellipticCurves.Archive.FormalGroupExp`; the main theorems do not depend on it,
since they use the logarithm only as a homomorphism, never its injectivity.)

## Main statements
* `ChabautyColeman.FormalGroupLaw.coeff_log_map_scale`: the `π`-scaled coefficients of the
  logarithm lie in growing powers of the maximal ideal.
* `ChabautyColeman.FormalGroupLaw.exists_integral_scaled_log`: the `π`-scaled integral logarithm.

Blueprint nodes: `lem:log-scale-integral`, `lem:log-converge`.
-/

@[expose] public section

open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

namespace FormalGroupLaw

/-! ### Base change of the logarithm; p-adic denominator bounds -/

section logBaseChange

variable {O K : Type*} [CommRing O] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw O ι) [IsLocalRing O] {π : O} {p e : ℕ}

/-- **The `π`-scaled logarithm has integral coefficients**, with the growing power of the
maximal ideal made explicit: scaling the variables by a uniformizer `π` clears the
`p`-power denominator of `coeff_d Λ` and leaves the value in `𝔪 ^ (deg d - e·v_p(deg d))`.
So substituting `X_j ↦ π·U_j` lands the logarithm in `O⟦U⟧`, and the exponent
`deg d - e·v_p(deg d) → ∞` drives convergence on `𝔪^n`. -/
theorem coeff_log_map_scale (hram : IsUniformizer π p e) (hpe : e + 1 < p)
    (f : O →+* K) (i : ι) (d : ι →₀ ℕ) :
    ∃ c ∈ maximalIdeal O ^ (d.degree - e * multiplicity p d.degree),
      f π ^ d.degree * MvPowerSeries.coeff d ((Φ.map f).log i) = f c := by
  obtain ⟨b, hb⟩ := Φ.coeff_log_map_padic hram.prime hram.natCast_mem f i d
  obtain ⟨c, hcmem, hcv⟩ := hram.exists_pow_eq (v := multiplicity p d.degree) (k := d.degree)
    (by lia [Nat.mul_multiplicity_le_of_lt hpe d.degree])
  refine ⟨c * b, Ideal.mul_mem_right _ _ hcmem, ?_⟩
  rw [map_mul, ← hb, ← map_pow, hcv, map_mul, map_pow]
  ring

end logBaseChange

/-! ### The π-scaled integral logarithm -/

section logConvergence

variable {O K : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Φ : FormalGroupLaw O ι) {π : O} {p e : ℕ}

/-- Convergence of the logarithm on `𝔪^n`: after scaling the variables by a uniformizer
`π`, the logarithm of the base change `f_*Φ` descends to a power series `H` with
coefficients in `O` that tend to `0`. Concretely `H` is the integral form of `Λ(πU)`: its
base change is the `π`-scaled logarithm (`f (coeff_d H) = f(π)^{deg d} · coeff_d Λ`) and its
coefficients lie in growing powers of `𝔪`, so `H` — hence `Λ` on `𝔪^n` via `evalT` —
converges. The ramification bound enters only through `p > e + 1`, which keeps the
`p`-power denominators below the `π`-power gained. -/
theorem exists_integral_scaled_log (hram : IsUniformizer π p e) (hpe : e + 1 < p)
    (f : O →+* K) (i : ι) :
    ∃ H : MvPowerSeries ι O,
      (∀ d, f (coeff d H) = f π ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      Tendsto (fun d ↦ coeff d H) cofinite (𝓝 0) := by
  choose b hb1 hb2 using Φ.coeff_log_map_scale hram hpe f i
  exact ⟨b, fun d ↦ (hb2 d).symm, MvPSeries.tendsto_coeff_zero_of_mem_pow hb1
    ((Nat.tendsto_sub_mul_multiplicity_atTop hpe).comp Finsupp.tendsto_degree_cofinite)⟩

end logConvergence

end FormalGroupLaw

end ChabautyColeman

end
