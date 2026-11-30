/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# The class group of the integral closure of `ℤ` in a number field

## Main statements

* `NumberField.instFiniteClassGroupIntegralClosure`: the class group of the integral closure of `ℤ`
  in `K` is finite, for any `ℤ`-algebra structure on `K`.
* `NumberField.isPrincipalIdealRing_integralClosure_iff`: the integral closure of `ℤ` in `K` is a
  principal ideal ring iff `𝓞 K` is.

Auxiliary material for the formalization of `2`-descent on hyperelliptic Jacobians; an
upstreaming candidate for Mathlib.
-/

@[expose] public section

open Module NumberField NumberField.InfinitePlace

namespace NumberField

/-- The **class number theorem** for the integral closure of `ℤ` in a number field `K`, for any
`ℤ`-algebra structure on `K`: as `Algebra ℤ K` is a subsingleton, it is `𝓞 K`. The generality is
needed, as `AdjoinRoot g` carries a `ℤ`-algebra structure of its own, which is not reducibly
`Ring.toIntAlgebra`. -/
instance instFiniteClassGroupIntegralClosure {K : Type*} [Field K] [NumberField K]
    [Algebra ℤ K] : Finite (ClassGroup (integralClosure ℤ K)) := by
  obtain rfl := Subsingleton.elim ‹Algebra ℤ K› (Ring.toIntAlgebra K)
  exact inferInstanceAs (Finite (ClassGroup (𝓞 K)))

/-- The integral closure of `ℤ` in a number field `K` is a principal ideal ring iff `𝓞 K` is, for
any `ℤ`-algebra structure on `K`: as `Algebra ℤ K` is a subsingleton, it is `𝓞 K`. -/
theorem isPrincipalIdealRing_integralClosure_iff {K : Type*} [Field K] [Algebra ℤ K] :
    IsPrincipalIdealRing (integralClosure ℤ K) ↔ IsPrincipalIdealRing (𝓞 K) := by
  obtain rfl := Subsingleton.elim ‹Algebra ℤ K› (Ring.toIntAlgebra K)
  rfl

end NumberField
