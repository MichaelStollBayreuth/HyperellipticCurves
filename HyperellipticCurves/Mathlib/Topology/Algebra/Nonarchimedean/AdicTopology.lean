/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

-- For the proofs only: `IsAdic.nonarchimedeanRing`.
import EllipticCurves.Mathlib.Chabauty.AdicTopology

/-!
# Consequences of `IsAdic`: null families and change of ideal

In a ring with the `I`-adic topology, a family that lies in powers of `I` with exponents tending
to `∞` tends to `0`. Being adic transfers between ideals whose filtrations are cofinal.

`EllipticCurves.Mathlib.Chabauty.AdicTopology` proves that an adic topology is linear and
nonarchimedean, that the powers of `I` are open and closed, and that the elements of `I` are
topologically nilpotent.

## Main statements

* `IsAdic.tendsto_zero_of_mem_pow`: a family lying in powers of `I` with exponents tending to `∞`
  tends to `0`.
* `IsAdic.of_le_of_pow_le`, `IsAdic.of_pow`: being adic transfers between ideals squeezed between
  powers of each other.

Auxiliary material for the formalization of the Chabauty–Coleman bound for hyperelliptic
curves; upstreaming candidates for Mathlib.
-/

@[expose] public section

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

open Filter Topology in
/-- In an `I`-adic ring, a family lying in growing powers of `I` (the exponents tending to
`∞`) tends to `0`. -/
theorem IsAdic.tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ}
    {g : γ → R} {e : γ → ℕ} (hg : ∀ i, g i ∈ I ^ e i) (he : Tendsto e l atTop) :
    Tendsto g l (𝓝 0) := by
  rw [hI.hasBasis_nhds_zero.tendsto_right_iff]
  intro k _
  filter_upwards [he.eventually_ge_atTop k] with i hi
  exact Ideal.pow_le_pow_right hi (hg i)

/-- Being adic transfers between ideals squeezed between powers of each other: if `I ≤ J` and
`J ^ e ≤ I`, the `I`-adic topology is also the `J`-adic one. -/
theorem IsAdic.of_le_of_pow_le (hI : IsAdic I) {J : Ideal R} {e : ℕ} (hIJ : I ≤ J)
    (hJI : J ^ e ≤ I) : IsAdic J := by
  have := hI.nonarchimedeanRing
  rw [isAdic_iff] at hI ⊢
  refine ⟨fun n ↦ Submodule.isOpen_mono (Ideal.pow_right_mono hIJ n) (hI.1 n), fun s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ := hI.2 s hs
  refine ⟨e * n, Set.Subset.trans ?_ hn⟩
  rw [pow_mul]
  exact Ideal.pow_right_mono hJI n

/-- The `J ^ e`-adic topology is the `J`-adic one (the filtrations are cofinal). -/
theorem IsAdic.of_pow {J : Ideal R} {e : ℕ} (he : 0 < e) (h : IsAdic (J ^ e)) : IsAdic J :=
  h.of_le_of_pow_le (Ideal.pow_le_self he.ne') le_rfl

end
