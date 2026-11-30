/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Scaled
public import HyperellipticCurves.Series.FormalGroupLaw.Log
public import HyperellipticCurves.Series.MvPSeries

import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Invariance
import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesComp

/-!
# The logarithm as a homomorphism

The formal logarithm `Λ` of a formal group law is a homomorphism on `𝔪ⁿ`, for `𝔪 = (π)`
the maximal ideal of a local ring of residue characteristic `p` and absolute ramification
index at most `e < p - 1`: the `π`-scaled log `HL` (with
`f(coeff_d HL) = f(π)^{deg d}·coeff_d Λ`) turns the `π`-scaled formal group sum
`ChabautyColeman.FormalGroupLaw.scaledF` — `F(πX, πY)/π`, integral with decaying
coefficients, so convergent on all of `Oⁿ × Oⁿ` — into addition
(`ChabautyColeman.FormalGroupLaw.log_addHom`); `Λ(π·y) = f(evalT y (HL i))`.

The `K`-power-series identity `Λ(F(X,Y)) = Λ(X) + Λ(Y)`
(`ChabautyColeman.FormalGroupLaw.log_subst_F`, in
`EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log`) descends to the `π`-scaled integral forms,
`f` being injective (`ChabautyColeman.FormalGroupLaw.subst_scaledF_of_map_eq_rescale`, in
`EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Scaled`), and is then evaluated with
`ChabautyColeman.MvPSeries.evalT_subst`. The scaled log is uniquely determined by its scaling
relation (`ChabautyColeman.FormalGroupLaw.scaled_log_unique`).

The canonical form consumed downstream (`HyperellipticCurves.Log.Analytic.Lam`,
`HyperellipticCurves.Log.Analytic.ColemanIntegral`) is `ChabautyColeman.FormalGroupLaw.scaledLog`,
with its API `coeff_scaledLog_map`, `decay_scaledLog`, `evalT_scaledLog_add`.

(`Λ` is moreover *injective* on `(pO)ⁿ` in the unramified case, via the formal exponential; this is
formalized in `HyperellipticCurves.Archive.LogInjective`, and the main theorems do not use it.)

Blueprint node: `thm:log-iso`.
-/

@[expose] public section

open MvPowerSeries IsLocalRing Filter Topology ChabautyColeman.MvPSeries

namespace ChabautyColeman.FormalGroupLaw

/-! ### Decay of the coefficients of the scaled formal group law -/

section ScaledFTop

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Finite ι]
  (Φ : FormalGroupLaw O ι) {c : O}

/-- The coefficients of the scaled group law tend to zero, for a scaling factor in the
maximal ideal. -/
theorem decay_scaledF (hc : c ∈ maximalIdeal O) (j : ι) :
    Tendsto (fun d ↦ coeff d (Φ.scaledF c j)) cofinite (𝓝 0) := by
  refine MvPSeries.tendsto_coeff_zero_of_mem_pow
    (fun d ↦ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hc _)) ?_
  exact (tendsto_sub_atTop_nat 1).comp Finsupp.tendsto_degree_cofinite

end ScaledFTop

section ScaledFEval

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Finite ι] {c : O} (Φ : FormalGroupLaw O ι)

/-! ### Evaluation of the scaled group law at scaled points -/

/-- Evaluating the `c`-scaled group law and rescaling recovers the group law at the
`c`-scaled point: `c · (F(cy, cz)/c) = F(cy, cz)` at the level of `evalT`. -/
theorem mul_evalT_scaledF (hc : c ∈ maximalIdeal O) (y : ι ⊕ ι → O) (j : ι) :
    c * evalT y (Φ.scaledF c j) = evalT (fun s ↦ c * y s) (Φ.F j) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [evalT_eq_tsum, evalT_eq_tsum,
    ← (MvPSeries.summable_evalT y (Φ.decay_scaledF hc j)).tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  rw [coeff_scaledF]
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff j]
  · have hprod : (d.prod fun s k ↦ (c * y s) ^ k)
        = c ^ d.degree * d.prod fun s k ↦ y s ^ k := by
      rw [Finsupp.prod, Finsupp.prod,
        show (∏ s ∈ d.support, (c * y s) ^ d s) = ∏ s ∈ d.support, c ^ d s * y s ^ d s from
          Finset.prod_congr rfl fun s _ ↦ mul_pow _ _ _,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
    have hpp : c * c ^ (d.degree - 1) = c ^ d.degree := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hprod, ← hpp]
    ring

end ScaledFEval

section ScaledLogUnique

variable {O : Type*} [CommRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {f : O →+* K} {c : O} (Φ : FormalGroupLaw O ι)

/-- The `c`-scaled logarithms over `O` are uniquely determined by their scaling relation
(the base-change map `f` is injective), so any two packages producing such series — e.g.
`ChabautyColeman.FormalGroupLaw.log_addHom` and the canonical
`ChabautyColeman.FormalGroupLaw.scaledLog` — contain the same series. -/
theorem scaled_log_unique (hf : Function.Injective f) {HL HL' : ι → MvPowerSeries ι O}
    (h : ∀ i d, f (coeff d (HL i)) = f c ^ d.degree * coeff d ((Φ.map f).log i))
    (h' : ∀ i d, f (coeff d (HL' i)) = f c ^ d.degree * coeff d ((Φ.map f).log i)) :
    HL = HL' :=
  funext fun i ↦ MvPowerSeries.ext fun d ↦ hf ((h i d).trans (h' i d).symm)

end ScaledLogUnique

/-! ### The homomorphism property of the logarithm -/

section AddHom

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {π : O} {p e : ℕ}

open MvPSeries in
/-- **The formal logarithm is a homomorphism** on `𝔪ⁿ`, for a uniformizer `π` of a local ring of
residue characteristic `p` and absolute ramification index at most `e < p - 1`: the `π`-scaled log
`HL` turns the (everywhere-convergent) `π`-scaled formal group sum into addition. (Its injectivity
on `(pO)ⁿ` in the unramified case is formalized in `HyperellipticCurves.Archive.LogInjective`.)
-/ theorem log_addHom (hram : IsUniformizer π p e) (hpe : e + 1 < p) (hf : Function.Injective f)
    (Φ : FormalGroupLaw O ι) :
    ∃ HL : ι → MvPowerSeries ι O,
      (∀ i d, f (coeff d (HL i)) = f π ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      ∀ (y z : ι → O) (i : ι),
        evalT (fun j ↦ evalT (Sum.elim y z) (Φ.scaledF π j)) (HL i)
          = evalT y (HL i) + evalT z (HL i) := by
  choose HL hHL_scale hHL_decay using Φ.exists_integral_scaled_log hram hpe f
  refine ⟨HL, hHL_scale, fun y z i ↦ ?_⟩
  have hdX {emb : ι → ι ⊕ ι} (he : Function.Injective emb) : Tendsto (fun d ↦ coeff d
      (MvPowerSeries.subst (fun s : ι ↦ (X (emb s) : MvPowerSeries (ι ⊕ ι) O)) (HL i)))
      cofinite (𝓝 0) := by
    have h1 : (fun s : ι ↦ (X (emb s) : MvPowerSeries (ι ⊕ ι) O)) = X ∘ emb := rfl
    rw [h1, ← rename_eq_subst]
    exact decay_rename he (hHL_decay i)
  rw [← evalT_subst (Sum.elim y z) (Φ.hasSubst_scaledF π) (hHL_decay i)
      (Φ.decay_scaledF hram.mem),
    Φ.subst_scaledF_of_map_eq_rescale hf (fun j ↦ map_eq_rescale_iff.mpr (hHL_scale j)) i,
    evalT_add _ (hdX Sum.inl_injective) (hdX Sum.inr_injective),
    evalT_subst (Sum.elim y z) hasSubst_Xemb (hHL_decay i) fun s ↦ decay_X _,
    evalT_subst (Sum.elim y z) hasSubst_Yemb (hHL_decay i) fun s ↦ decay_X _]
  have hyl : (fun s ↦ MvPSeries.evalT (Sum.elim y z)
      (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) = y :=
    funext fun s ↦ by rw [evalT_X, Sum.elim_inl]
  have hzr : (fun s ↦ MvPSeries.evalT (Sum.elim y z)
      (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) = z :=
    funext fun s ↦ by rw [evalT_X, Sum.elim_inr]
  rw [hyl, hzr]

end AddHom

/-! ### The canonical scaled logarithm -/

section ScaledLogDef

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {π : O} {p e : ℕ} (Φ : FormalGroupLaw O ι)

/-- The `π`-scaled logarithm of a formal group law, as a power series over `O`: the
integral form of `Λ(πU)`, so that `y ↦ evalT y (scaledLog i)` represents `Λ(π·y)`. -/
noncomputable def scaledLog (hram : IsUniformizer π p e) (hpe : e + 1 < p)
    (f : O →+* K) (i : ι) : MvPowerSeries ι O :=
  (Φ.exists_integral_scaled_log hram hpe f i).choose

theorem coeff_scaledLog_map (hram : IsUniformizer π p e) (hpe : e + 1 < p)
    (f : O →+* K) (i : ι) (d : ι →₀ ℕ) :
    f (coeff d (Φ.scaledLog hram hpe f i)) = f π ^ d.degree * coeff d ((Φ.map f).log i) :=
  (Φ.exists_integral_scaled_log hram hpe f i).choose_spec.1 d

theorem decay_scaledLog (hram : IsUniformizer π p e) (hpe : e + 1 < p) (f : O →+* K) (i : ι) :
    Tendsto (fun d ↦ coeff d (Φ.scaledLog hram hpe f i)) cofinite (𝓝 0) :=
  (Φ.exists_integral_scaled_log hram hpe f i).choose_spec.2

end ScaledLogDef

section ScaledLogEval

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {π : O} {p e : ℕ}
  (Φ : FormalGroupLaw O ι)

/-- **Additivity of the formal logarithm**, for the canonical scaled log. -/
theorem evalT_scaledLog_add (hram : IsUniformizer π p e) (hpe : e + 1 < p)
    (hf : Function.Injective f) (y z : ι → O) (i : ι) :
    evalT (fun j ↦ evalT (Sum.elim y z) (Φ.scaledF π j)) (Φ.scaledLog hram hpe f i)
      = evalT y (Φ.scaledLog hram hpe f i) + evalT z (Φ.scaledLog hram hpe f i) := by
  obtain ⟨HL, hsc, hadd⟩ := Φ.log_addHom hram hpe hf
  have hEq : Φ.scaledLog hram hpe f = HL :=
    Φ.scaled_log_unique hf (Φ.coeff_scaledLog_map hram hpe f) hsc
  rw [hEq]
  exact hadd y z i

end ScaledLogEval

end ChabautyColeman.FormalGroupLaw

end
