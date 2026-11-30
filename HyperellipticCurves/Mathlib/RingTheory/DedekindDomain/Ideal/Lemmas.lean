/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Uniformizers and the primes above a set of primes in Dedekind domains

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.primesAbove R B S`: the primes of `B` above the primes in
  `S`.

## Main statements

* `Ideal.exists_span_singleton_eq_mul_of_ne_bot`: at a nonzero maximal ideal `P` of a Dedekind
  domain there is an element `ϖ ∈ P ∖ P ^ 2`, recorded through the factorization
  `span {ϖ} = P * C` with `C ⊄ P`.
* `IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff`: for an integral extension, `w` lies
  above `S` exactly when `w.under R ∈ S`.
* `IsDedekindDomain.HeightOneSpectrum.primesAbove_finite`: only finitely many primes lie above a
  finite set of primes.
* `IsDedekindDomain.HeightOneSpectrum.primesAbove_singleton_finite`,
  `IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_singleton_iff`: the case of a single prime.

For an integral extension, `IsDedekindDomain.HeightOneSpectrum.primesAbove R B S` is the preimage
of `S` under `IsDedekindDomain.HeightOneSpectrum.under`; `EllipticCurves.Mathlib.Basic` states the
finiteness of this preimage as `IsDedekindDomain.HeightOneSpectrum.finite_preimage_under`.

Auxiliary material for the formalization of the Chabauty–Coleman bound and of `2`-descent for
hyperelliptic curves; upstreaming candidates for Mathlib.
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A uniformizer certificate at a nonzero maximal ideal `P` of a Dedekind domain: an element
`ϖ ∈ P ∖ P ^ 2`, recorded through the factorization `span {ϖ} = P * C` with `C ⊄ P` of the
principal ideal it generates. -/
theorem Ideal.exists_span_singleton_eq_mul_of_ne_bot [IsDedekindDomain R] (P : Ideal R)
    [P.IsMaximal] (hP : P ≠ ⊥) :
    ∃ (ϖ : R) (C : Ideal R), Ideal.span {ϖ} = P * C ∧ ¬ C ≤ P := by
  obtain ⟨ϖ, hϖ, hϖ2⟩ :=
    exists_mem_notMem_of_lt (Ideal.pow_lt_self P hP (Ideal.IsMaximal.ne_top ‹_›) 2 le_rfl)
  obtain ⟨C, hC⟩ : P ∣ Ideal.span {ϖ} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖ))
  refine ⟨ϖ, C, hC, fun hle ↦ hϖ2 ?_⟩
  obtain ⟨C', hC'⟩ := Ideal.dvd_iff_le.mpr hle
  exact Ideal.le_of_dvd ⟨C', by rw [hC, hC', sq, mul_assoc]⟩ (Ideal.mem_span_singleton_self ϖ)

namespace IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (B : Type*) [CommRing B]
  [IsDedekindDomain B] [Algebra R B]

/-- The height one primes of `B` lying above a set `S` of height one primes of `R`. -/
def primesAbove (S : Set (HeightOneSpectrum R)) : Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}

theorem mem_primesAbove_iff [Algebra.IsIntegral R B] (S : Set (HeightOneSpectrum R))
    (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.under R ∈ S :=
  ⟨fun ⟨v, hv, hva⟩ ↦ (HeightOneSpectrum.ext hva.symm : w.under R = v) ▸ hv,
    fun hw ↦ ⟨w.under R, hw, rfl⟩⟩

/-- Only finitely many primes of `B` lie above a finite set of primes of `R`: each fiber injects
into `Ideal.primesOver`, which is finite for a Dedekind extension. -/
theorem primesAbove_finite [Algebra.IsIntegral R B] [Module.IsTorsionFree R B]
    {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  exact (hS.biUnion fun v _ ↦
    (primesOver_finite v.asIdeal B).preimage asIdeal_injective.injOn).subset hsub

variable {R B}

theorem primesAbove_singleton_finite [Algebra.IsIntegral R B] [Module.IsTorsionFree R B]
    (v : HeightOneSpectrum R) : (primesAbove R B {v}).Finite :=
  primesAbove_finite R B (Set.finite_singleton v)

theorem mem_primesAbove_singleton_iff [Algebra.IsIntegral R B] {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum B} :
    w ∈ primesAbove R B {v} ↔ w.under R = v := mem_primesAbove_iff R B {v} w

end IsDedekindDomain.HeightOneSpectrum

end
