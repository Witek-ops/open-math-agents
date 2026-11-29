/-
Copyright (c) 2026 Witek-ops. Released under Apache 2.0.
-/
module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Iterate
public import Lean.Elab.Tactic.Omega

/-!
# Termination of the division/rounding process of OEIS A067433

Source: https://oeis.org/A067433
For every positive start, the complete trajectory reaches 1.
This is an elementary formalization, not a claim of new mathematics.
-/
@[expose] public section
namespace OMA.S_oeis_a067433

def step (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else 3 * (n / 3 + 1)

theorem termination_bound (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, t ≤ 2 * n ∧ (step^[t]) n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨0, by omega, rfl⟩
    have hn2 : 2 ≤ n := by omega
    by_cases hd : n % 3 = 0
    · obtain ⟨t, ht, he⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨t + 1, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply, step, if_pos hd] using he
    · have htwo : step (step n) = n / 3 + 1 := by
        simp [step, hd]
      obtain ⟨t, ht, he⟩ := ih (n / 3 + 1) (by omega) (by omega)
      refine ⟨t + 2, by omega, ?_⟩
      rw [show t + 2 = (t + 1) + 1 by omega,
        Function.iterate_succ_apply, Function.iterate_succ_apply, htwo]
      exact he

theorem main : ∀ n : ℕ, 0 < n → ∃ t : ℕ, (step^[t]) n = 1 := by
  intro n hn
  obtain ⟨t, _, ht⟩ := termination_bound n hn
  exact ⟨t, ht⟩

end OMA.S_oeis_a067433
