/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

-- Beyond the sibling: the extension `K_v →+* L_w` of adic completions.
public import EllipticCurves.Mathlib.AdicCompletionExtension
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-!
# Valuations in an extension of Dedekind domains

## Main statements

* `IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_le_one`,
  `IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_eq_one`: if an element of `K` is
  integral (resp. a unit) for the valuation of the prime of `R` below `w`, then its image in `L` is
  integral (resp. a unit) for the valuation of `w`.
* `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension_algebraMap`: the extension
  `K_v →+* L_w` of adic completions (`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension`,
  in `EllipticCurves.Mathlib.AdicCompletionExtension`) restricts to `K → L`.

Auxiliary material for the point lemma and the semilocal comparison of the `x - T` descent;
upstreaming candidates for Mathlib.
-/

@[expose] public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  [Algebra.IsIntegral R B] [Module.IsTorsionFree R B] (L : Type*) [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]

theorem valuation_algebraMap_le_one (w : HeightOneSpectrum B) {z : K}
    (hz : (w.under R).valuation K z ≤ 1) : w.valuation L (algebraMap K L z) ≤ 1 := by
  rw [← valuation_liesOver L (w.under R) w]
  exact pow_le_one₀ zero_le hz

theorem valuation_algebraMap_eq_one (w : HeightOneSpectrum B) {z : K}
    (hz : (w.under R).valuation K z = 1) : w.valuation L (algebraMap K L z) = 1 := by
  rw [← valuation_liesOver L (w.under R) w, hz, one_pow]

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

section Extension

variable {A : Type*} (K L : Type*) {B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Field K] [Field L]
  [Algebra K L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
  (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

@[simp]
theorem adicCompletionExtension_algebraMap (x : K) :
    adicCompletionExtension K L v w (algebraMap K (v.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
  ext
  rw [toCompletion_adicCompletionExtension, algebraMap_adicCompletion_toCompletion]
  exact UniformSpace.Completion.mapRingHom_coe _ ((WithVal.equiv (v.valuation K)).symm x)

end Extension

end IsDedekindDomain.HeightOneSpectrum
