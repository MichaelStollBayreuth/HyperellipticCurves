/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.GroupTheory.IndexNSmul

-- For the proofs only: the kernel of multiplication by `n` under an isomorphism, and its range
-- on a product.
import EllipticCurves.Mathlib.SelmerGroup

/-!
# The index of `n • G` in products, and `n`-torsion of subgroups

## Main statements

* `AddSubgroup.index_range_nsmul_prod_of_injective`: the index of `n • (M × T)` for `T` finite and
  `M` without `n`-torsion is the index of `n • M` times `#(M × T)[n]`, where `A[n]` is the kernel
  of multiplication by `n` on `A`.
* `AddSubgroup.index_range_nsmul_pi`: the index of `n • (ι → M)` is the `#ι`-th power of the index
  of `n • M`.
* `Subgroup.card_ker_powMonoidHom`: the elements of order dividing `n` of a subgroup `B` are those
  of `B ⊓ G[n]`.
* `Subgroup.card_map_le_card_inf_ker_powMonoidHom`: a homomorphism to a group of exponent `n`
  maps a finite subgroup `B` onto a group of order at most `#B[n]`.

This complements the index formula `AddSubgroup.index_range_nsmul_of_isAddFG` of
`EllipticCurves.Mathlib.SelmerGroup`, for the rank formula of the `2`-descent on hyperelliptic
Jacobians; upstreaming candidates for Mathlib.
-/

@[expose] public section

section AddCommGroup

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

theorem AddEquiv.card_ker_nsmulAddMonoidHom (e : M ≃+ N) (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := M) n).ker = Nat.card (nsmulAddMonoidHom (α := N) n).ker := by
  rw [← e.map_ker_nsmulAddMonoidHom n]
  exact Nat.card_congr (AddSubgroup.equivMapOfInjective _ (e : M →+ N) e.injective).toEquiv

variable (M) in
theorem nsmulAddMonoidHom_range_pi (ι : Type*) (n : ℕ) :
    (nsmulAddMonoidHom (α := ι → M) n).range =
      AddSubgroup.pi Set.univ fun _ ↦ (nsmulAddMonoidHom (α := M) n).range := by
  ext x
  simp [funext_iff, AddSubgroup.mem_pi, Classical.skolem]

end AddCommGroup

/-- The index of `n • (M × T)` for `T` finite and `M` without `n`-torsion. -/
theorem AddSubgroup.index_range_nsmul_prod_of_injective {M T : Type*} [AddCommGroup M]
    [AddCommGroup T] [Finite T] {n : ℕ} (hM : Function.Injective (nsmulAddMonoidHom (α := M) n)) :
    (nsmulAddMonoidHom (α := M × T) n).range.index =
      (nsmulAddMonoidHom (α := M) n).range.index *
        Nat.card (nsmulAddMonoidHom (α := M × T) n).ker := by
  rw [nsmulAddMonoidHom_range_prod, index_prod, index_range (f := nsmulAddMonoidHom (α := T) n),
    nsmulAddMonoidHom_ker_prod, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod,
    (AddMonoidHom.ker_eq_bot_iff _).mpr hM]
  simp

theorem AddSubgroup.index_range_nsmul_pi {ι M : Type*} [Fintype ι] [AddCommGroup M] (n : ℕ) :
    (nsmulAddMonoidHom (α := ι → M) n).range.index =
      (nsmulAddMonoidHom (α := M) n).range.index ^ Fintype.card ι := by
  rw [nsmulAddMonoidHom_range_pi, index_pi, Finset.prod_const, Finset.card_univ]

namespace Subgroup

variable {G H : Type*} [CommGroup G] [Group H]

/-- The elements of order dividing `n` of a subgroup `B` are those of `B ⊓ G[n]`. -/
theorem card_ker_powMonoidHom (B : Subgroup G) (n : ℕ) :
    Nat.card (powMonoidHom n : B →* B).ker =
      Nat.card (B ⊓ (powMonoidHom n : G →* G).ker : Subgroup G) := by
  rw [← Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv, inf_subgroupOf_left]
  congr 2
  ext b
  simp [mem_subgroupOf, Subtype.ext_iff]

/-- A homomorphism `φ` to a group of exponent `n` maps a finite subgroup `B` of a commutative
group onto a group of order at most `#B[n]`: `φ` kills `Bⁿ`, and `#(B/Bⁿ) = #B[n]`. -/
theorem card_map_le_card_inf_ker_powMonoidHom {B : Subgroup G} [Finite B] {n : ℕ} (φ : G →* H)
    (hφ : ∀ h : H, h ^ n = 1) :
    Nat.card (B.map φ) ≤ Nat.card (B ⊓ (powMonoidHom n : G →* G).ker : Subgroup G) := by
  have hsq : (powMonoidHom n : B →* B).range ≤ (φ.comp B.subtype).ker := by
    rintro _ ⟨b, rfl⟩
    simp [hφ]
  have h1 := card_ker_mul_card_range (φ.comp B.subtype)
  rw [MonoidHom.range_comp, range_subtype] at h1
  refine card_ker_powMonoidHom B n ▸
    Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := (φ.comp B.subtype).ker))
  rw [h1, ← card_ker_mul_card_range (powMonoidHom n : B →* B), mul_comm]
  exact Nat.mul_le_mul_right _ (card_le_of_le hsq)

end Subgroup
