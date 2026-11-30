/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.GroupTheory.QuotientGroup.UnitsModPow

/-!
# Equality of classes of units modulo squares

## Main statements

* `Units.ModPow.mk_eq_mk_iff_isSquare_mul`, `AddUnits.ModNSMul.mk_eq_mk_iff_even_add`: two units
  have the same class modulo squares exactly when their product is a square.

Auxiliary material for the formalization of `2`-descent on hyperelliptic Jacobians;
upstreaming candidates for Mathlib.
-/

@[expose] public section

namespace Units.ModPow

variable {α : Type*} [CommMonoid α]

/-- Two units have the same class in `Units.ModPow α 2` exactly when their product is a square,
as `Units.ModPow α 2` has exponent `2`. -/
@[to_additive /-- Two additive units have the same class in `AddUnits.ModNSMul α 2` exactly when
their sum is even, as `AddUnits.ModNSMul α 2` has exponent `2`. -/]
theorem mk_eq_mk_iff_isSquare_mul {u v : αˣ} :
    (u : ModPow α 2) = v ↔ IsSquare ((u : α) * v) := by
  have hv : (v : ModPow α 2)⁻¹ = v := inv_eq_of_mul_eq_one_right (by rw [← sq, pow_eq_one])
  rw [← Units.val_mul, ← mk_eq_one_iff_isSquare, QuotientGroup.mk_mul,
    _root_.mul_eq_one_iff_eq_inv, hv]

end Units.ModPow
