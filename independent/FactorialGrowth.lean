module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace IndependentFactorialGrowth

lemma block_lower (b m : ℕ) : b ^ m ≤ (b + m).factorial := by
  induction m with
  | zero => simpa only [Nat.pow_zero, Nat.add_zero] using
      (Nat.succ_le_of_lt (Nat.factorial_pos b))
  | succ m ih =>
    calc
      b ^ (m + 1) = b ^ m * b := Nat.pow_add_one b m
      _ ≤ (b + m).factorial * (b + m + 1) := Nat.mul_le_mul ih (by omega)
      _ = (b + (m + 1)).factorial := by
        simpa only [Nat.add_assoc, Nat.mul_comm] using
          (Nat.factorial_succ (b + m)).symm

theorem factorial_dominates_geometric :
    ∀ C K : ℕ, ∀ᶠ n : ℕ in Filter.atTop, C * K ^ n < n.factorial := by
  intro C K
  by_cases hK : K = 0
  · refine Filter.eventually_atTop.2 ⟨1, ?_⟩
    intro n hn
    rw [hK, Nat.zero_pow (show 0 < n by omega), Nat.mul_zero]
    exact Nat.factorial_pos n
  have hpos : 0 < K := Nat.pos_of_ne_zero hK
  refine Filter.eventually_atTop.2 ⟨2 * K + C * K ^ (2 * K), ?_⟩
  intro n hn
  let m := n - 2 * K
  have hm : C * K ^ (2 * K) ≤ m := by dsimp [m]; omega
  have hn' : n = 2 * K + m := by dsimp [m]; omega
  have hexp : m < 2 ^ m := Nat.lt_two_pow_self
  have hpow : 0 < K ^ m := Nat.pow_pos_iff.mpr (Or.inl hpos)
  calc
    C * K ^ n = (C * K ^ (2 * K)) * K ^ m := by rw [hn', Nat.pow_add, Nat.mul_assoc]
    _ ≤ m * K ^ m := Nat.mul_le_mul_right _ hm
    _ < 2 ^ m * K ^ m := Nat.mul_lt_mul_of_pos_right hexp hpow
    _ = (2 * K) ^ m := (Nat.mul_pow 2 K m).symm
    _ ≤ n.factorial := by rw [hn']; exact block_lower (2 * K) m

end IndependentFactorialGrowth

#print axioms IndependentFactorialGrowth.factorial_dominates_geometric
