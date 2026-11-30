/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution

-- For the proofs only: `MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero`.
import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv

/-!
# Substitution of multivariate power series as a ring homomorphism; base change

Substitution as a ring homomorphism (`MvPowerSeries.substRingHom`), also between series over
different variable types, and its compatibility with base change.

`EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv` proves that substitution is continuous for
any topological ring of coefficients (`MvPowerSeries.continuous_subst'`) and that substituting a
family without constant terms preserves the constant coefficient
(`MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero`).

## Main definitions

* `MvPowerSeries.substRingHom`: substitution as a ring homomorphism, for use where a plain ring
  homomorphism is wanted — in particular between series over *different* variable types.

## Main statements

* `MvPowerSeries.hasSubst_map_of_constantCoeff_zero`, `MvPowerSeries.map_substRingHom`: base
  change of a substitutable family, and its compatibility with substitution.

Auxiliary material for the formalization of the Chabauty–Coleman bound for hyperelliptic
curves; upstreaming candidates for Mathlib.
-/

@[expose] public section

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

section substitution

variable {τ : Type*} {a : τ → MvPowerSeries σ R}

/-- Base change of a family with vanishing constant coefficients is again substitutable. -/
theorem hasSubst_map_of_constantCoeff_zero {S : Type*} [CommRing S] [Finite τ] (φ : R →+* S)
    (ha : ∀ s, constantCoeff (a s) = 0) : HasSubst fun s ↦ map φ (a s) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by rw [constantCoeff_map, ha s, map_zero]

/-- Substitution of a substitutable family of power series, as a ring homomorphism. Same
underlying function as `MvPowerSeries.substAlgHom`, but usable where a plain ring
homomorphism is wanted (in particular between series over *different* variable types with no
algebra structure relating them). -/
noncomputable def substRingHom (ha : HasSubst a) :
    MvPowerSeries τ R →+* MvPowerSeries σ R :=
  (substAlgHom ha).toRingHom

theorem substRingHom_apply (ha : HasSubst a) (f : MvPowerSeries τ R) :
    substRingHom ha f = subst a f :=
  substAlgHom_apply ha f

@[simp]
theorem substRingHom_X (ha : HasSubst a) (s : τ) : substRingHom ha (X s) = a s := by
  rw [substRingHom_apply, subst_X ha]

theorem substRingHom_comp_C (ha : HasSubst a) :
    (substRingHom ha).comp (C : R →+* MvPowerSeries τ R) = C :=
  RingHom.ext fun r ↦ by rw [RingHom.comp_apply, substRingHom_apply, subst_C]

theorem constantCoeff_substRingHom (ha : HasSubst a) (ha' : ∀ s, constantCoeff (a s) = 0)
    (f : MvPowerSeries τ R) : constantCoeff (substRingHom ha f) = constantCoeff f := by
  rw [substRingHom_apply, constantCoeff_subst_of_constantCoeff_zero ha ha']

/-- Base change commutes with substitution. -/
theorem map_substRingHom {S : Type*} [CommRing S] (φ : R →+* S) (ha : HasSubst a)
    (haφ : HasSubst fun s ↦ map φ (a s)) (f : MvPowerSeries τ R) :
    map φ (substRingHom ha f) = substRingHom haφ (map φ f) := by
  rw [substRingHom_apply, substRingHom_apply, map_subst ha]

end substitution

end MvPowerSeries

end
