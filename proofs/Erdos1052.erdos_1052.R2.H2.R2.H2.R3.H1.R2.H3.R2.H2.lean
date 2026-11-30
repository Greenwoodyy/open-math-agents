import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R2
-- Credit: @Greenwoodyy

namespace OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2_H2

theorem h22 : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e hp h2 hp4 ⟨k, hk⟩
  subst hk
  have h4 : 4 ∣ 1 + p ^ (2 * k + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod, hp4, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [Nat.factorization_def _ Nat.prime_two]
  have h4' : (2:ℕ) ^ 2 ∣ 1 + p ^ (2 * k + 1) := by simpa using h4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le (by omega)).mp h4'

end OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2.H2 := OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2_H2.h22
