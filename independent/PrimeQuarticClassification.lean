/-
Copyright (c) 2026 Witek-ops. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# Prime values of a fourth power plus four times a fourth power

Complete elementary classification for natural numbers, including zero:
`Nat.Prime (a ^ 4 + 4 * b ^ 4)` holds exactly when `a = 1` and `b = 1`.
This is an independent formalization of a classical exercise.
-/

@[expose] public section

namespace PrimeQuarticClassification

/-- Sophie Germain factorization written using natural-number distance. -/
theorem factorization (a b : ℕ) :
    a ^ 4 + 4 * b ^ 4 =
      ((Nat.dist a b) ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2) := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.dist_eq_sub_of_le h, Nat.add_sub_cancel_left]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.dist_eq_sub_of_le_right h, Nat.add_sub_cancel_left]
    ring

/-- A fourth power of a natural number is never prime. -/
theorem not_prime_fourth (a : ℕ) : ¬ Nat.Prime (a ^ 4) := by
  intro hp
  rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨hprime, hunit⟩ | ⟨hprime, hunit⟩ <;>
    rw [hunit] at hprime <;> exact Nat.not_prime_one hprime

/-- The full classification: the unique natural-number pair is `(1, 1)`. -/
theorem classification (a b : ℕ) :
    Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro hp
    have hb0 : b ≠ 0 := by
      intro hb
      subst b
      exact not_prime_fourth a (by simpa using hp)
    have hbsq : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb0) 2
    have habsq : 0 < (a + b) ^ 2 := pow_pos (by omega) 2
    have hright : 1 < (a + b) ^ 2 + b ^ 2 := by omega
    rw [factorization] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨hprime, hunit⟩ | ⟨hprime, hunit⟩
    · omega
    · have hb1 : b = 1 := by
        by_contra hb
        have hb2 : 2 ≤ b := by omega
        have hpow := Nat.pow_le_pow_left hb2 2
        norm_num at hpow
        omega
      subst b
      have hd : Nat.dist a 1 = 0 := by
        by_contra hd
        have hpos : 0 < (Nat.dist a 1) ^ 2 := pow_pos (Nat.pos_of_ne_zero hd) 2
        omega
      exact ⟨Nat.eq_of_dist_eq_zero hd, rfl⟩
  · rintro ⟨rfl, rfl⟩
    decide

/-- Equivalent solution-set statement. -/
theorem solution_set :
    {p : ℕ × ℕ | Nat.Prime (p.1 ^ 4 + 4 * p.2 ^ 4)} = {(1, 1)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  exact classification a b

/-- The one-variable specialization also has exactly one solution. -/
theorem one_variable (a : ℕ) : Nat.Prime (a ^ 4 + 4) ↔ a = 1 := by
  simpa using classification a 1

end PrimeQuarticClassification
