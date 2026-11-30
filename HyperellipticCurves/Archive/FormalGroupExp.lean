/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log
public import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesComp

/-!
# The formal exponential of a formal group law

The formal exponential `ChabautyColeman.FormalGroupLaw.exp` — the compositional inverse of
the logarithm via `MvPowerSeries.invSubst` — with the inverse identities
`ChabautyColeman.FormalGroupLaw.log_comp_exp`/`ChabautyColeman.FormalGroupLaw.exp_comp_log`, and
the order-`≥ 2` certificate `ChabautyColeman.FormalGroupLaw.two_le_order_log_sub_X` (from the
linear part `ChabautyColeman.FormalGroupLaw.coeff_single_log` of the logarithm, in
`EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log`) feeding the inverse construction. The
exponential serves to prove *injectivity* of the abelian logarithm
(`HyperellipticCurves.Archive.LogInjective`), on which the main theorems do not depend: the count
uses the logarithm only as a homomorphism with integral `π`-scaled coefficients, and the
basis/independence arguments run through the trace matrix
(`ChabautyColeman.det_traceMatrix_ne_zero`) instead.

Blueprint node: `lem:fgl-exp`.
-/

@[expose] public section

open MvPowerSeries

namespace ChabautyColeman.FormalGroupLaw

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw K ι)

/-- The logarithm has zero constant term and identity linear part, so `Λ i - X i` has
order `≥ 2`. -/
theorem two_le_order_log_sub_X (i : ι) : 2 ≤ (Φ.log i - X i).order := by
  refine nat_le_order fun e he ↦ ?_
  rw [map_sub, sub_eq_zero]
  rcases Nat.lt_or_ge e.degree 1 with h | h
  · rw [(Finsupp.degree_eq_zero_iff e).mp (by lia), coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, Φ.constantCoeff_log, constantCoeff_X]
  · obtain ⟨j, hj⟩ :=
      Multiset.card_eq_one.mp ((Finsupp.card_toMultiset e).trans (show e.degree = 1 by lia))
    rw [← e.toMultiset_toFinsupp, hj, Multiset.toFinsupp_singleton, Φ.coeff_single_log, coeff_X]
    simp [Finsupp.single_left_inj one_ne_zero, eq_comm (a := j)]

/-- The formal exponential of a formal group law: the compositional inverse of the
logarithm. -/
noncomputable def exp (i : ι) : MvPowerSeries ι K := invSubst Φ.log i

/-- `Λ ∘ Exp = X`: the logarithm composed with the exponential is the identity. -/
theorem log_comp_exp (i : ι) : subst Φ.exp (Φ.log i) = X i :=
  subst_invSubst (two_le_order_log_sub_X Φ) i

/-- `Exp ∘ Λ = X`: the exponential composed with the logarithm is the identity. -/
theorem exp_comp_log (i : ι) : subst Φ.log (Φ.exp i) = X i :=
  subst_a_invSubst (two_le_order_log_sub_X Φ) i

end ChabautyColeman.FormalGroupLaw

end
