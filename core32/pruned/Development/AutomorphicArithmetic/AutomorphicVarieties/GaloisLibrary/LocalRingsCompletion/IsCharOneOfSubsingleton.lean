import Mathlib

noncomputable section

open PowerSeries IsLocalRing

namespace UpperTheory.V.abelian₂

section Lift

variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]

theorem eq_of_sub_mem_pow (I : Ideal R) [IsHausdorff I R] {a b : R} (h : ∀ n, a - b ∈ I ^ n) : a = b := by
  apply sub_eq_zero.mp
  apply IsHausdorff.haus ‹IsHausdorff I R› (a - b)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact h n

end Lift

section Local

variable {O : Type*} [CommRing O] [IsLocalRing O]

end Local

section MuLam

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

end MuLam

section Char

variable {R : Type*} [CommRing R]

end Char

end UpperTheory.V.abelian₂

end

