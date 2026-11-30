import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R3
-- Credit: @Greenwoodyy

namespace OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3_H1

theorem h31 : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have key : (1 + p ^ e) % 3 = (1 + (p % 3) ^ e % 3) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [key, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · rintro h hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [key] at h0
    rcases h with hp | ⟨hp, k, rfl⟩
    · rw [hp] at h0; simp at h0
    · rw [hp, ← two_mul, pow_mul, Nat.pow_mod] at h0; norm_num at h0


end OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3.H1 := OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3_H1.h31
