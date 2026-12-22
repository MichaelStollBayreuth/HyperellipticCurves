/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.RingTheory.Henselian

import HyperellipticCurves.Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.Polynomial.Div

/-!
# Hensel roots in a Henselian local ring

In a Henselian local ring `O`, `Mathlib`'s `HenselianLocalRing.exists_isRoot` lifts a simple root
modulo `𝔪` of any polynomial: for `g` with `g(a₀) ∈ 𝔪` and `g'(a₀)` a unit there is a root
`x ≡ a₀`. We add the **uniqueness** of that root (`ChabautyColeman.hensel_unique`, valid in any
local ring). Together these give the Weierstrass-disk root
`ChabautyColeman.exists_weierstrass_root`: for `y ∈ 𝔪`, a unique `x ≡ ω` with `f(x) = y²`, when
`f(ω) = 0` and `f'(ω)` is a unit — the implicit-function step of the disk charts.

A local ring that is adically complete at its maximal ideal is Henselian
(`IsAdicComplete.henselianLocalRing`), so the statements apply to the complete local rings of
the main theorems.

## Main statements

* `ChabautyColeman.hensel_unique`: uniqueness of a simple root modulo `𝔪`.
* `ChabautyColeman.exists_lift_curve_point`: a point of the residue curve with nonzero
  `y`-coordinate lifts to a point over `O`.
* `ChabautyColeman.exists_weierstrass_root`: existence of the Weierstrass-disk root of `f = y²`.
* `ChabautyColeman.exists_sq_eq_of_sub_one_mem`: an element congruent to `1` modulo `𝔪` is a
  square.

Blueprint node: `thm:hensel` (series/implicit-function form for `lem:disk-param`).
-/

@[expose] public section

open IsLocalRing Polynomial

namespace ChabautyColeman

variable {O : Type*} [CommRing O]

/-- **Hensel uniqueness**: if `x` and `x'` are congruent modulo `𝔪`, `f'(x')` is a unit, and
`f(x) = f(x')`, then `x = x'`. In particular a simple root modulo `𝔪` is unique. -/
theorem hensel_unique [IsLocalRing O] {f : O[X]} {x x' : O} (hxx : x - x' ∈ maximalIdeal O)
    (hu : IsUnit (f.derivative.eval x')) (heq : f.eval x = f.eval x') : x = x' := by
  set q := ((taylor x' f).divX).eval (x - x') with hqdef
  have key : f.eval x - f.eval x' = q * (x - x') := by
    have h3 := congrArg (Polynomial.eval (x - x')) (Polynomial.divX_mul_X_add (taylor x' f))
    simp only [eval_add, eval_mul, eval_X, eval_C] at h3
    rw [taylor_coeff_zero, taylor_eval, show (x - x') + x' = x by ring, ← hqdef] at h3
    rw [← h3]; ring
  have hmem : q - f.derivative.eval x' ∈ maximalIdeal O := by
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (x - x') 0 ((taylor x' f).divX)
    rw [sub_zero, ← hqdef, ← coeff_zero_eq_eval_zero, coeff_divX, taylor_coeff_one] at hc
    rw [hc]; exact Ideal.mul_mem_right c _ hxx
  have hqu : IsUnit q :=
    notMem_maximalIdeal.mp fun hqmem ↦
      (notMem_maximalIdeal.mpr hu) (by simpa using sub_mem hqmem hmem)
  exact sub_eq_zero.mp ((IsUnit.mul_right_eq_zero hqu).mp (by rw [← key, heq, sub_self]))

variable [HenselianLocalRing O]

/-- **Lifting a non-Weierstrass point from the residue field**: a point of the reduced curve
with invertible `y`-coordinate is the reduction of a point of the curve over `O`. -/
theorem exists_lift_curve_point {f : O[X]} (h2 : IsUnit (2 : O)) {x' y' : ResidueField O}
    (hy : y' ^ 2 = (f.map (residue O)).eval x') (hy0 : y' ≠ 0) :
    ∃ x y : O, y ^ 2 = f.eval x ∧ residue O x = x' ∧ residue O y = y' := by
  obtain ⟨x, rfl⟩ := residue_surjective x'
  obtain ⟨y₀, rfl⟩ := residue_surjective y'
  have hy0' : IsUnit y₀ := (residue_ne_zero_iff_isUnit _).mp hy0
  obtain ⟨y, hroot, hcong⟩ := HenselianLocalRing.exists_isRoot (f := X ^ 2 - C (f.eval x))
    (a₀ := y₀)
    ((residue_eq_zero_iff _).mp (by
      simp only [eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, sub_eq_zero]
      exact hy.trans (eval_map_apply _ _)))
    (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
        eval_X, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      exact h2.mul hy0')
  refine ⟨x, y, by simpa [sub_eq_zero] using hroot, rfl, ?_⟩
  exact residue_eq_of_sub_mem hcong

/-- The Weierstrass-disk root: for `y ∈ 𝔪`, a root `x ≡ ω` of `f(X) = y²`, existing since
`f(ω) = 0` (so `f(ω) - y² ∈ 𝔪`) and `f'(ω)` is a unit. Uniqueness is `hensel_unique`. -/
theorem exists_weierstrass_root {f : O[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) {ω : O}
    (hω : f.eval ω = 0) (hu : IsUnit (f.derivative.eval ω)) {y : O} (hy : y ∈ maximalIdeal O) :
    ∃ x, f.eval x = y ^ 2 ∧ x - ω ∈ maximalIdeal O := by
  have hmon : (f - C (y ^ 2)).Monic := hf.sub_of_left <|
    degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg)
  obtain ⟨x, hx1, hx2⟩ := HenselianLocalRing.is_henselian (f - C (y ^ 2)) hmon ω
    (by rw [eval_sub, eval_C, hω, zero_sub]
        exact neg_mem (Ideal.pow_mem_of_mem _ hy 2 (by norm_num)))
    (by rwa [derivative_sub, derivative_C, sub_zero])
  rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at hx1
  exact ⟨x, hx1, hx2⟩

/-- **Square roots in a Henselian local ring**: an element congruent to `1` modulo the maximal
ideal is a square, in residue characteristic `≠ 2`. Hensel's lemma for `X ^ 2 - c` at the
approximate root `1`. -/
theorem exists_sq_eq_of_sub_one_mem (h2 : IsUnit (2 : O)) {c : O}
    (hc : c - 1 ∈ maximalIdeal O) :
    ∃ d : O, d ^ 2 = c ∧ d - 1 ∈ maximalIdeal O := by
  obtain ⟨d, hd1, hd2⟩ := HenselianLocalRing.is_henselian (X ^ 2 - C c)
    (monic_X_pow_sub_C c two_ne_zero) 1 (by simpa using neg_mem hc)
    (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
        eval_pow, eval_X, one_pow, mul_one, Nat.cast_ofNat]
      exact h2)
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hd1
  exact ⟨d, hd1, hd2⟩

end ChabautyColeman

end
