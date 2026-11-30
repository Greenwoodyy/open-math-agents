import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R2
-- Credit: @Greenwoodyy

namespace OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2_H1

theorem h21 : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp h2 h
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun _ => by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
    · exact absurd ((hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0))) (by omega)
    · exact h0)
  have h4 : (1 + p ^ e) % 4 = 2 := by
    rcases h with ⟨k, rfl⟩ | hp4
    · rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [h]
      rw [this]; simp
    · rw [Nat.add_mod, Nat.pow_mod, hp4]; simp
  obtain ⟨m, hm⟩ : 2 ∣ 1 + p ^ e := by omega
  have hmodd : ¬ 2 ∣ m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [Nat.factorization_def _ Nat.prime_two, hm, padicValNat.mul (by norm_num) hm0,
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd hmodd]


end OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2.H1 := OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2_H1.h21
