import OMAReductions.R_Green32_green_32_variants_log_regime_R1

-- Step Green32.green_32.variants.log_regime.R1.H2: hypothesis H2 of reduction Green32.green_32.variants.log_regime.R1
-- Credit: @Greenwoodyy
-- H2 := ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p : ℕ ↦ 10 * Real.log p) →     ∀ᶠ p : ℕ in atTop, 100 < ω p ∧ ω p < (p : ℝ)

open Asymptotics Filter

theorem green32_h2_aux (ω : ℕ → ℝ) (h : ω ~[atTop] (fun p : ℕ ↦ 10 * Real.log p)) :
    ∀ᶠ p : ℕ in atTop, 100 < ω p ∧ ω p < (p : ℝ) := by
  have h1 := h.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ p : ℕ in atTop, (21 : ℝ) ≤ Real.log (p : ℝ) := hlog.eventually_ge_atTop 21
  have h3 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
    (show (0 : ℝ) < 1 / 31 by norm_num)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  simp only [Pi.sub_apply, Real.norm_eq_abs, Function.comp_apply, id] at hp1 hp3
  have hL : 0 < Real.log (p : ℝ) := by linarith
  have hpos : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at hL
    · exact_mod_cast h0
  rw [abs_of_pos (by positivity : (0 : ℝ) < 10 * Real.log p)] at hp1
  rw [abs_of_pos hL, abs_of_pos hpos] at hp3
  have := abs_le.mp hp1
  constructor <;> nlinarith [this.1, this.2]

theorem OMA.solution : OMA.R_Green32_green_32_variants_log_regime_R1.H2 := by
  intro ω h
  exact green32_h2_aux ω h
