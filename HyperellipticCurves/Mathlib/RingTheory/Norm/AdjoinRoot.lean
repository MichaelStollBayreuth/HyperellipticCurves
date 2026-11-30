/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

-- No Mathlib sibling (a new file): the factors `Polynomial.Factors f` and the projections
-- `AdjoinRoot.projFactor` (statements), and the norm of `AdjoinRoot.mk g p` as a resultant
-- (proofs).
public import EllipticCurves.Mathlib.Polynomial
public import HyperellipticCurves.Mathlib.RingTheory.Polynomial.Resultant.Basic

import HyperellipticCurves.Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic

/-!
# Norms in `R[X] ⧸ (f)` as resultants

## Main statements

* `AdjoinRoot.leadingCoeff_pow_mul_norm_mk_eq_resultant`: for `f` with invertible leading
  coefficient `c`, `c ^ deg p * N(mk f p) = Res(f, p)`; `AdjoinRoot.norm_mk_C` and
  `AdjoinRoot.leadingCoeff_mul_norm_of_sub_root` are the cases `p = C r` and `p = C x - X`.
* `AdjoinRoot.isSquare_mul_norm_mk_of_dvd_sq_sub`: for `a ∣ b ^ 2 - f`, the norm of `a(θ)` is a
  square up to an explicit constant.
* `AdjoinRoot.norm_projFactor_mk_C_sub_X`: the norm of the component of `x - T` at the factor
  `p` is `p(x)`.

These extend `AdjoinRoot.norm_mk_eq_resultant` of `EllipticCurves.Mathlib.Polynomial`, the norm of
`AdjoinRoot.mk g p` as the resultant of `g` and `p` for monic `g`, for the `x - T` descent;
upstreaming candidates for Mathlib.
-/

@[expose] public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]}

/-- **Norms and resultants**: for `f` with invertible leading coefficient `c`, the norm of `p(θ)`
in `R[X] ⧸ (f)` is `c⁻¹ ^ deg p * Res(f, p)`. This is `AdjoinRoot.norm_mk_eq_resultant` without
the hypothesis that `f` is monic: `AdjoinRoot.algEquivOfAssociated` identifies `R[X] ⧸ (f)` with
`R[X] ⧸ (c⁻¹ * f)`, and `Polynomial.resultant_C_mul_left` compares the resultants. -/
theorem leadingCoeff_pow_mul_norm_mk_eq_resultant {f : R[X]} (hf : IsUnit f.leadingCoeff)
    (p : R[X]) : f.leadingCoeff ^ p.natDegree * Algebra.norm R (mk f p) = f.resultant p := by
  obtain ⟨u, hu⟩ := hf
  have hm : (C (↑u⁻¹ : R) * f).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by simp [← hu])
  rw [← Algebra.norm_eq_of_algEquiv (algEquivOfAssociated R _ _
      (associated_unit_mul_left f _ (isUnit_C.mpr u⁻¹.isUnit)).symm), algEquivOfAssociated_mk,
    norm_mk_eq_resultant hm, natDegree_C_mul_of_isUnit u⁻¹.isUnit, resultant_C_mul_left, ← hu,
    ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

theorem norm_mk_C {f : R[X]} (hf : IsUnit f.leadingCoeff) (r : R) :
    Algebra.norm R (mk f (C r)) = r ^ f.natDegree := by
  simpa using leadingCoeff_pow_mul_norm_mk_eq_resultant hf (C r)

/-- For `g` with invertible leading coefficient `c`, the norm of `x - θ` in `R[X] ⧸ (g)` is
`c⁻¹ * g x`: the case `p = x - X` of `AdjoinRoot.leadingCoeff_pow_mul_norm_mk_eq_resultant`. -/
theorem leadingCoeff_mul_norm_of_sub_root (hg : IsUnit g.leadingCoeff) (x : R) :
    g.leadingCoeff * Algebra.norm R (of g x - root g) = g.eval x := by
  nontriviality R
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  have h := leadingCoeff_pow_mul_norm_mk_eq_resultant hg (C x - X)
  rwa [hd, pow_one, resultant_C_sub_X _ _ le_rfl, map_sub, mk_C, mk_X] at h

/-- If `f` is a square modulo `a`, then the norm of `a(θ)` in `K[X] ⧸ (f)` is a square up to the
factor `(-1) ^ (deg f * deg a) * lc(f) ^ deg a * lc(a) ^ deg f`: by
`AdjoinRoot.leadingCoeff_pow_mul_norm_mk_eq_resultant` and `Polynomial.resultant_comm`, the
product is `lc(a) ^ deg f * Res(a, f)`, a square by
`Polynomial.isSquare_leadingCoeff_pow_mul_resultant_of_dvd_sq_sub`. -/
theorem isSquare_mul_norm_mk_of_dvd_sq_sub {K : Type*} [Field K] {f a b : K[X]} (hf : f ≠ 0)
    (h : a ∣ b ^ 2 - f) :
    IsSquare ((-1) ^ (f.natDegree * a.natDegree) * f.leadingCoeff ^ a.natDegree *
      a.leadingCoeff ^ f.natDegree * Algebra.norm K (mk f a)) := by
  obtain ⟨s, hs⟩ := isSquare_leadingCoeff_pow_mul_resultant_of_dvd_sq_sub h
  have hN := leadingCoeff_pow_mul_norm_mk_eq_resultant
    (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)) a
  rw [resultant_comm] at hN
  have hsgn : (-1 : K) ^ (f.natDegree * a.natDegree) * (-1) ^ (f.natDegree * a.natDegree) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨s, hs ▸ ?_⟩
  linear_combination ((-1) ^ (f.natDegree * a.natDegree) * a.leadingCoeff ^ f.natDegree) * hN +
    (a.leadingCoeff ^ f.natDegree * a.resultant f) * hsgn

section Factors

variable {K : Type*} [Field K] {f : K[X]}

theorem norm_projFactor_mk_C_sub_X (hsq : Squarefree f) (p : f.Factors) (x : K) :
    Algebra.norm K (projFactor hsq p (mk f (C x - X))) = (p : K[X]).eval x := by
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  rw [projFactor_mk, norm_mk_eq_resultant p.monic, hd, resultant_C_sub_X _ _ le_rfl]

end Factors

end AdjoinRoot
