import OMAStatements.S_oeis_a067433

open OMA.S_oeis_a067433

namespace OMA.A067433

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

end OMA.A067433

theorem OMA.solution : type_of% @OMA.S_oeis_a067433.main := by
  intro n hn
  obtain ⟨t, _, ht⟩ := OMA.A067433.termination_bound n hn
  exact ⟨t, ht⟩
