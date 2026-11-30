import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R1
-- Credit: @Greenwoodyy
-- H1 := ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R1.H1 := by
  intro p e
  have h : Nat.Coprime 1 (p ^ e) := Nat.coprime_one_left _
  simpa [add_comm] using (Nat.coprime_add_self_left).mpr h
