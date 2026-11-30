/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem


/-!
# Dirichlet's unit theorem for the integral closure of `ℤ` in a number field

## Main statements

* `NumberField.instIsMulFGUnitsIntegralClosure`: the units of the integral closure of `ℤ` in `K`
  are finitely generated, for any `ℤ`-algebra structure on `K`.
* `NumberField.finrank_additive_units_integralClosure_int`: their rank is that of the units of
  `𝓞 K`.

Auxiliary material for the formalization of `2`-descent on hyperelliptic Jacobians; an
upstreaming candidate for Mathlib.
-/

@[expose] public section

open Module NumberField.InfinitePlace

namespace NumberField

/-- The rank of the unit group of the integral closure of `ℤ` in `K` is that of `𝓞 K`, for any
`ℤ`-algebra structure on `K`: as `Algebra ℤ K` is a subsingleton, it is `𝓞 K`. -/
theorem finrank_additive_units_integralClosure_int {K : Type*} [Field K] [Algebra ℤ K] :
    finrank ℤ (Additive (integralClosure ℤ K)ˣ) = finrank ℤ (Additive (𝓞 K)ˣ) := by
  obtain rfl := Subsingleton.elim ‹Algebra ℤ K› (Ring.toIntAlgebra K)
  rfl

variable (K : Type*) [Field K] [NumberField K]

variable {K}

/-- **Dirichlet's unit theorem** (finite generation) for the integral closure of `ℤ` in `K`, for any
`ℤ`-algebra structure on `K`: as `Algebra ℤ K` is a subsingleton, it is `𝓞 K`. The generality is
needed, as `AdjoinRoot g` carries a `ℤ`-algebra structure of its own, which is not reducibly
`Ring.toIntAlgebra`. -/
instance instIsMulFGUnitsIntegralClosure [Algebra ℤ K] : IsMulFG (integralClosure ℤ K)ˣ := by
  obtain rfl := Subsingleton.elim ‹Algebra ℤ K› (Ring.toIntAlgebra K)
  exact inferInstanceAs (IsMulFG (𝓞 K)ˣ)

end NumberField
