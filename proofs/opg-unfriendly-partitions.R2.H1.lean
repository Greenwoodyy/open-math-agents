import OMAReductions.R_opg_unfriendly_partitions_R2

-- Step opg-unfriendly-partitions.R2.H1: hypothesis H1 of reduction opg-unfriendly-partitions.R2
-- Credit: @Greenwoodyy
-- A proper 2-colouring puts every neighbour of a vertex in the other class, so no vertex has
-- a neighbour in its own class and the partition is unfriendly.

open OMA.S_opg_unfriendly_partitions in
theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R2.H1 := by
  intro V _ _ G hcol
  obtain ⟨C⟩ := hcol
  refine ⟨fun v => decide (C v = 1), fun v => ?_⟩
  have hempty : IsEmpty {w : V // G.Adj v w ∧ decide (C w = 1) = decide (C v = 1)} := by
    refine ⟨fun ⟨w, hadj, hsame⟩ => ?_⟩
    have hne : C v ≠ C w := C.valid hadj
    apply hne
    have h2 : ∀ x y : Fin 2, decide (y = 1) = decide (x = 1) → x = y := by decide
    exact h2 (C v) (C w) hsame
  rw [Cardinal.mk_eq_zero_iff.mpr hempty]
  exact zero_le
