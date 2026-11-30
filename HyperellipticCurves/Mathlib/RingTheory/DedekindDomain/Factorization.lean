/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Multiplicities of height one primes in ideals of a Dedekind domain

## Main statements

* `IsDedekindDomain.HeightOneSpectrum.multiplicity_asIdeal_mul`: the multiplicity of a prime in a
  product of nonzero ideals is the sum of the multiplicities.

These complement the factorization of fractional ideals in `EllipticCurves.Mathlib.FractionalIdeal`,
for the multiplicity of a prime in a relative norm (`Ideal.multiplicity_relNorm`); upstreaming
candidates for Mathlib.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace IsDedekindDomain.HeightOneSpectrum

variable [IsDedekindDomain R]

theorem asIdeal_dvd_asIdeal_iff {v w : HeightOneSpectrum R} : v.asIdeal ∣ w.asIdeal ↔ v = w := by
  rw [Ideal.dvd_iff_le]
  exact ⟨fun h ↦ HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top h).symm,
    fun h ↦ h ▸ le_rfl⟩

theorem multiplicity_asIdeal_of_ne {v w : HeightOneSpectrum R} (h : v ≠ w) :
    multiplicity v.asIdeal w.asIdeal = 0 :=
  multiplicity_eq_zero_of_not_dvd (asIdeal_dvd_asIdeal_iff.not.mpr h)

theorem multiplicity_asIdeal_mul (v : HeightOneSpectrum R) {I J : Ideal R} (hI : I ≠ ⊥)
    (hJ : J ≠ ⊥) :
    multiplicity v.asIdeal (I * J) = multiplicity v.asIdeal I + multiplicity v.asIdeal J :=
  multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero hI hJ))

end IsDedekindDomain.HeightOneSpectrum
