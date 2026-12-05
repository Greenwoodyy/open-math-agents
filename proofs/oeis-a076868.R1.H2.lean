import OMAReductions.R_oeis_a076868_R1

-- Step oeis-a076868.R1.H2: hypothesis H2 of reduction oeis-a076868.R1
-- Credit: @Greenwoodyy

/-! The classical terms a(2) = 4 and a(3) = 6 of A076868 (spherical designs on S^2).
Existence: the regular tetrahedron (±a,±a,±a) with an even number of minus signs, a = √(1/3),
is a 2-design, and the octahedron {±e_i} is a 3-design; both are checked monomial by monomial
against the sphere moments of degree ≤ 3 (odd moments vanish by x ↦ -x, ∫x_i x_j = 0 for i ≠ j
by a coordinate reflection, ∫x_i^2 = |S^2|/3 by symmetry). Lower bounds: for a 2-design X and
x0 ∈ X, testing f = (⟨x0,x⟩ + 1/3)^2 (≥ 0, value 16/9 at x0, mean 4/9) forces |X| ≥ 4; for a
3-design, testing f = (1 + ⟨x0,x⟩)·⟨x0,x⟩^2 (≥ 0 on the sphere, value 2 at x0, mean 1/3) forces
|X| ≥ 6 (the Delsarte–Goethals–Seidel bound). -/
namespace WBDesign

open MeasureTheory OMA.S_oeis_a076868 MvPolynomial
open scoped Pointwise

noncomputable def negS (x : S2) : S2 := ⟨-(x : EuclideanSpace ℝ (Fin 3)), by
  have h := x.2
  simp only [Metric.mem_sphere, dist_zero_right, norm_neg] at h ⊢
  exact h⟩

lemma negS_val (x : S2) : ((negS x : S2) : EuclideanSpace ℝ (Fin 3)) = -(x : EuclideanSpace ℝ (Fin 3)) := rfl

lemma negS_negS (x : S2) : negS (negS x) = x := Subtype.ext (neg_neg _)

lemma continuous_negS : Continuous negS := Continuous.subtype_mk (continuous_subtype_val.neg) _

lemma measurable_negS : Measurable negS := continuous_negS.measurable

lemma map_negS : σ.map negS = σ := by
  ext s hs
  rw [Measure.map_apply measurable_negS hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (measurable_negS hs)]
  congr 1
  have key : Set.Ioo (0:ℝ) 1 • (Subtype.val '' (negS ⁻¹' s)) =
      -(Set.Ioo (0:ℝ) 1 • ((Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) '' s)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, Set.mem_neg]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨negS x, hx, rfl⟩, by simp [negS_val]⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨r, hr, _, ⟨negS x, ?_, rfl⟩, ?_⟩
      · rwa [negS_negS]
      · rw [negS_val, smul_neg, hy, neg_neg]
  rw [key]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 3)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) volume :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))).measurePreserving
  exact hmp.measure_preimage_equiv _

lemma continuous_ev (f : MvPolynomial (Fin 3) ℝ) : Continuous (ev f) := by
  unfold ev
  exact (MvPolynomial.continuous_eval f).comp
    (continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

lemma integrable_ev (f : MvPolynomial (Fin 3) ℝ) : Integrable (ev f) σ := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (continuous_ev f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_negS (g : S2 → ℝ) (hg : Continuous g) :
    ∫ x, g x ∂σ = ∫ x, g (negS x) ∂σ := by
  conv_lhs => rw [← map_negS]
  rw [integral_map measurable_negS.aemeasurable hg.aestronglyMeasurable]

/-- The monomial function `x ↦ ∏ x_i ^ d_i`. -/
noncomputable def mono (d : Fin 3 →₀ ℕ) (x : S2) : ℝ :=
  ∏ i, ((x : EuclideanSpace ℝ (Fin 3)) i) ^ d i

lemma ev_eq (f : MvPolynomial (Fin 3) ℝ) (x : S2) :
    ev f x = ∑ d ∈ f.support, f.coeff d * mono d x := by
  unfold ev mono
  rw [eval_eq']

lemma continuous_mono (d : Fin 3 →₀ ℕ) : Continuous (mono d) := by
  unfold mono
  exact continuous_finsetProd _ fun i _ =>
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).pow _

lemma mono_negS (d : Fin 3 →₀ ℕ) (x : S2) :
    mono d (negS x) = (-1) ^ (∑ i, d i) * mono d x := by
  unfold mono
  rw [negS_val, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [show ((-(x : EuclideanSpace ℝ (Fin 3))) i) = -((x : EuclideanSpace ℝ (Fin 3)) i) from rfl,
    neg_pow]

lemma degree_sum (d : Fin 3 →₀ ℕ) : (d.sum fun _ e => e) = ∑ i, d i := by
  rw [Finsupp.sum_fintype]
  intro i; rfl

lemma mono_zero_deg (d : Fin 3 →₀ ℕ) (h : ∑ i, d i = 0) (x : S2) : mono d x = 1 := by
  unfold mono
  apply Finset.prod_eq_one
  intro i _
  have : d i = 0 := by
    have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ _)
    exact this
  rw [this, pow_zero]

lemma integral_mono_odd (d : Fin 3 →₀ ℕ) (h : ∑ i, d i = 1) : ∫ x, mono d x ∂σ = 0 := by
  have h1 := integral_negS (mono d) (continuous_mono d)
  simp only [mono_negS, h, pow_one, neg_one_mul, integral_neg] at h1
  linarith

lemma total_pos : 0 < (σ Set.univ).toReal := by
  apply ENNReal.toReal_pos
  · exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  · exact measure_ne_top _ _

lemma p_ne_negS (p : S2) : p ≠ negS p := by
  intro h
  have h2 : (p : EuclideanSpace ℝ (Fin 3)) = -(p : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val h
  have h3 : (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have : (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel _
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hp := p.2
  simp only [Metric.mem_sphere, dist_zero_right, h3, norm_zero] at hp
  norm_num at hp

/-- A centrally symmetric pair `{p, -p}` averages every polynomial of degree ≤ 1 correctly. -/
lemma pair_design (p : S2) (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1) :
    ((({p, negS p} : Finset S2).card : ℝ))⁻¹ * ∑ x ∈ ({p, negS p} : Finset S2), ev f x =
      (σ Set.univ).toReal⁻¹ * ∫ x, ev f x ∂σ := by
  have hne := p_ne_negS p
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  have hint : ∫ x, ev f x ∂σ = ∑ d ∈ f.support, f.coeff d * ∫ x, mono d x ∂σ := by
    simp_rw [ev_eq]
    rw [integral_finsetSum]
    · congr 1; ext d; rw [integral_const_mul]
    · intro d _
      exact ((continuous_mono d).integrable_of_hasCompactSupport
        (by have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
            exact HasCompactSupport.of_compactSpace _)).const_mul _
  rw [hint, ev_eq, ev_eq, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i, d i ≤ 1 := by
    have := le_totalDegree hd
    rw [degree_sum] at this
    omega
  have hT := total_pos
  rcases Nat.lt_or_ge (∑ i, d i) 1 with h0 | h1
  · have h0' : ∑ i, d i = 0 := by omega
    simp only [mono_zero_deg d h0', integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def]
    field_simp
    ring
  · have h1' : ∑ i, d i = 1 := by omega
    rw [integral_mono_odd d h1', mono_negS, h1']
    ring

lemma exists_point : ∃ p : S2, (p : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := by
  refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
  simp

theorem H1_proof : ((∃ X : Finset S2, X.card = 1 ∧ IsDesign 0 X) ∧
      ∀ X : Finset S2, IsDesign 0 X → 1 ≤ X.card) ∧
    ((∃ X : Finset S2, X.card = 2 ∧ IsDesign 1 X) ∧
      ∀ X : Finset S2, IsDesign 1 X → 2 ≤ X.card) := by
  obtain ⟨p, -⟩ := exists_point
  have hT := total_pos
  -- the empty set is never a design (test with the constant 1)
  have nonempty : ∀ t (X : Finset S2), IsDesign t X → 1 ≤ X.card := by
    intro t X hX
    by_contra hc
    have h0 : X = ∅ := Finset.card_eq_zero.mp (by omega)
    have := hX 1 (by simp)
    subst h0
    simp only [Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty, mul_zero] at this
    have hev : ∀ x, ev 1 x = 1 := fun x => by simp [ev]
    simp only [hev, integral_const, smul_eq_mul, mul_one, measureReal_def] at this
    field_simp at this
    norm_num at this
  refine ⟨⟨⟨{p}, Finset.card_singleton p, ?_⟩, nonempty 0⟩, ⟨⟨{p, negS p}, ?_, ?_⟩, ?_⟩⟩
  · intro f hf
    obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
    have hev : ∀ x, ev (C c) x = c := fun x => by simp [ev]
    simp only [hev, Finset.card_singleton, Finset.sum_singleton, integral_const, smul_eq_mul,
      measureReal_def, Nat.cast_one, inv_one, one_mul]
    field_simp
  · exact Finset.card_pair (p_ne_negS p)
  · intro f hf
    exact pair_design p f hf
  · intro X hX
    have h1 := nonempty 1 X hX
    by_contra hc
    obtain ⟨q, rfl⟩ : ∃ q, X = {q} := Finset.card_eq_one.mp (by omega)
    have hq : (q : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0
      have := q.2
      simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at this
      norm_num at this
    obtain ⟨i, hi⟩ : ∃ i, (q : EuclideanSpace ℝ (Fin 3)) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq (PiLp.ext hall)
    have := hX (X i) (by simp [totalDegree_X])
    have hm : ev (X i) = mono (Finsupp.single i 1) := by
      ext x; simp [ev, mono, Finsupp.single_apply]
    rw [hm, integral_mono_odd _ (by simp)] at this
    simp [mono, Finsupp.single_apply] at this
    exact hi this

end WBDesign

namespace WBDesign2

open MeasureTheory OMA.S_oeis_a076868 MvPolynomial WBDesign
open scoped Pointwise

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def isoS (L : E3 ≃ₗᵢ[ℝ] E3) (x : S2) : S2 := ⟨L x, by
  have h := x.2
  simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] at h ⊢
  exact h⟩

lemma isoS_val (L : E3 ≃ₗᵢ[ℝ] E3) (x : S2) : ((isoS L x : S2) : E3) = L x := rfl

lemma measurable_isoS (L : E3 ≃ₗᵢ[ℝ] E3) : Measurable (isoS L) :=
  (Continuous.subtype_mk (L.continuous.comp continuous_subtype_val) _).measurable

lemma map_isoS (L : E3 ≃ₗᵢ[ℝ] E3) : σ.map (isoS L) = σ := by
  ext s hs
  rw [Measure.map_apply (measurable_isoS L) hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((measurable_isoS L) hs)]
  congr 1
  have key : Set.Ioo (0:ℝ) 1 • (Subtype.val '' (isoS L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0:ℝ) 1 • ((Subtype.val : S2 → E3) '' s)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨isoS L x, hx, rfl⟩, by rw [isoS_val, map_smul]⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨r, hr, _, ⟨isoS L.symm x, ?_, rfl⟩, ?_⟩
      · have : isoS L (isoS L.symm x) = x := Subtype.ext (by simp [isoS_val])
        rw [this]; exact hx
      · rw [isoS_val, ← map_smul, hy]
        exact L.symm_apply_apply y
  rw [key]
  have hmp : MeasurePreserving (L.toHomeomorph.toMeasurableEquiv) volume volume :=
    L.measurePreserving
  exact hmp.measure_preimage_equiv _

lemma integral_isoS (L : E3 ≃ₗᵢ[ℝ] E3) (g : S2 → ℝ) (hg : Continuous g) :
    ∫ x, g x ∂σ = ∫ x, g (isoS L x) ∂σ := by
  conv_lhs => rw [← map_isoS L]
  rw [integral_map (measurable_isoS L).aemeasurable hg.aestronglyMeasurable]

/-- coordinate function -/
noncomputable def c (i : Fin 3) (x : S2) : ℝ := (x : E3) i

lemma continuous_c (i : Fin 3) : Continuous (c i) :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

lemma cpt : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

lemma integrable_of_cont {g : S2 → ℝ} (hg : Continuous g) : Integrable g σ := by
  have := cpt
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- reflection in coordinate `i` -/
noncomputable def refl (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

lemma refl_apply (i k : Fin 3) (y : E3) : (refl i y) k = if k = i then -(y k) else y k := by
  simp only [refl, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> simp

lemma integral_cc_ne (i j : Fin 3) (hij : i ≠ j) : ∫ x, c i x * c j x ∂σ = 0 := by
  have h := integral_isoS (refl i) (fun x => c i x * c j x)
    ((continuous_c i).mul (continuous_c j))
  have h2 : ∀ x, c i (isoS (refl i) x) * c j (isoS (refl i) x) = -(c i x * c j x) := by
    intro x
    simp only [c, isoS_val, refl_apply, if_neg (Ne.symm hij), if_true]
    ring
  simp only [h2, integral_neg] at h
  linarith

/-- swapping coordinates `i` and `j` -/
noncomputable def swp (i j : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

lemma swp_apply (i j k : Fin 3) (y : E3) : (swp i j y) k = y (Equiv.swap i j k) := by
  simp [swp, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

lemma integral_sq_eq (i j : Fin 3) : ∫ x, c i x * c i x ∂σ = ∫ x, c j x * c j x ∂σ := by
  rw [integral_isoS (swp i j) (fun x => c i x * c i x) ((continuous_c i).mul (continuous_c i))]
  congr 1
  ext x
  simp only [c, isoS_val, swp_apply, Equiv.swap_apply_left]

lemma sum_sq (x : S2) : c 0 x * c 0 x + c 1 x * c 1 x + c 2 x * c 2 x = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (x : E3)
  have hx : ‖(x : E3)‖ = 1 := by simp
  rw [hx, Fin.sum_univ_three] at h
  simp only [c]
  nlinarith [h]

lemma integral_sq (i : Fin 3) : ∫ x, c i x * c i x ∂σ = (σ Set.univ).toReal / 3 := by
  have hint : ∀ k : Fin 3, Integrable (fun x => c k x * c k x) σ :=
    fun k => integrable_of_cont ((continuous_c k).mul (continuous_c k))
  have htot : ∫ x, (c 0 x * c 0 x + c 1 x * c 1 x + c 2 x * c 2 x) ∂σ = (σ Set.univ).toReal := by
    simp only [sum_sq, integral_const, smul_eq_mul, mul_one, measureReal_def]
  have h01 : Integrable (fun x => c 0 x * c 0 x + c 1 x * c 1 x) σ := (hint 0).add (hint 1)
  rw [integral_add h01 (hint 2), integral_add (hint 0) (hint 1)] at htot
  rw [← integral_sq_eq 0 1, ← integral_sq_eq 0 2] at htot
  rw [integral_sq_eq i 0]
  linarith

end WBDesign2

namespace WBDesign2

open MeasureTheory OMA.S_oeis_a076868 MvPolynomial WBDesign
open scoped Pointwise

lemma integral_odd (g : S2 → ℝ) (hg : Continuous g) (hodd : ∀ x, g (negS x) = -g x) :
    ∫ x, g x ∂σ = 0 := by
  have h := integral_negS g hg
  simp only [hodd, integral_neg] at h
  linarith

lemma integral_cc (i j : Fin 3) :
    ∫ x, c i x * c j x ∂σ = if i = j then (σ Set.univ).toReal / 3 else 0 := by
  split_ifs with h
  · subst h; exact integral_sq i
  · exact integral_cc_ne i j h

/-- the linear form `y ↦ ∑ a_i y_i` as a polynomial -/
noncomputable def Lin (a : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ := ∑ i, C (a i) * X i

lemma ev_Lin (a : Fin 3 → ℝ) (y : S2) : ev (Lin a) y = ∑ i, a i * c i y := by
  simp [ev, Lin, c]

lemma totalDegree_Lin (a : Fin 3 → ℝ) : (Lin a).totalDegree ≤ 1 := by
  unfold Lin
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_C, totalDegree_X]

lemma continuous_lin (a : Fin 3 → ℝ) : Continuous (fun y : S2 => ∑ i, a i * c i y) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_c i)

lemma lin_negS (a : Fin 3 → ℝ) (y : S2) :
    ∑ i, a i * c i (negS y) = -∑ i, a i * c i y := by
  simp only [c, negS_val, PiLp.neg_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma integral_lin (a : Fin 3 → ℝ) : ∫ y, ∑ i, a i * c i y ∂σ = 0 :=
  integral_odd _ (continuous_lin a) (lin_negS a)

lemma integral_lin_cube (a : Fin 3 → ℝ) : ∫ y, (∑ i, a i * c i y) ^ 3 ∂σ = 0 :=
  integral_odd _ ((continuous_lin a).pow 3) (fun y => by rw [lin_negS]; ring)

lemma integral_lin_sq (a : Fin 3 → ℝ) :
    ∫ y, (∑ i, a i * c i y) ^ 2 ∂σ = (σ Set.univ).toReal / 3 * ∑ i, a i ^ 2 := by
  have hexp : ∀ y, (∑ i, a i * c i y) ^ 2 = ∑ i, ∑ j, (a i * a j) * (c i y * c j y) := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [hexp]
  have hij : ∀ i j : Fin 3, Integrable (fun y => (a i * a j) * (c i y * c j y)) σ :=
    fun i j => (integrable_of_cont ((continuous_c i).mul (continuous_c j))).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  have hinner : ∀ i, ∫ y, ∑ j, (a i * a j) * (c i y * c j y) ∂σ
      = a i ^ 2 * ((σ Set.univ).toReal / 3) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hij i j)]
    simp_rw [integral_const_mul, integral_cc]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp_rw [hinner]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  ring

lemma sq_sum_c (x : S2) : ∑ i, c i x ^ 2 = 1 := by
  rw [Fin.sum_univ_three]; have := sum_sq x; nlinarith

lemma design_nonempty (t : ℕ) (X : Finset S2) (hX : IsDesign t X) : 1 ≤ X.card := by
  by_contra hc
  have h0 : X = ∅ := Finset.card_eq_zero.mp (by omega)
  have := hX 1 (by simp)
  subst h0
  have hT := total_pos
  simp only [Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty, mul_zero] at this
  have hev : ∀ x, ev 1 x = 1 := fun x => by simp [ev]
  simp only [hev, integral_const, smul_eq_mul, mul_one, measureReal_def] at this
  field_simp at this
  norm_num at this

lemma lower2 (X : Finset S2) (hX : IsDesign 2 X) : 4 ≤ X.card := by
  have hN := design_nonempty 2 X hX
  obtain ⟨x0, hx0⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
  let a : Fin 3 → ℝ := fun i => c i x0
  have ha : ∑ i, a i ^ 2 = 1 := sq_sum_c x0
  have hdeg : ((Lin a + C (1/3 : ℝ)) ^ 2).totalDegree ≤ 2 := by
    refine (totalDegree_pow _ _).trans ?_
    have : (Lin a + C (1/3 : ℝ)).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (totalDegree_Lin a) (by simp))
    omega
  have h := hX _ hdeg
  have hev : ∀ y, ev ((Lin a + C (1/3 : ℝ)) ^ 2) y = (∑ i, a i * c i y) ^ 2
      + (2/3) * (∑ i, a i * c i y) + 1/9 := by
    intro y
    have : ev ((Lin a + C (1/3 : ℝ)) ^ 2) y = (ev (Lin a) y + 1/3) ^ 2 := by simp [ev]
    rw [this, ev_Lin]; ring
  simp only [hev] at h
  have hT := total_pos
  have hint : ∫ y, ((∑ i, a i * c i y) ^ 2 + (2/3) * (∑ i, a i * c i y) + 1/9) ∂σ
      = (σ Set.univ).toReal / 3 + (σ Set.univ).toReal / 9 := by
    rw [integral_add, integral_add, integral_const_mul, integral_lin, integral_lin_sq, ha]
    · simp only [integral_const, smul_eq_mul, measureReal_def]; ring
    · exact integrable_of_cont ((continuous_lin a).pow 2)
    · exact (integrable_of_cont (continuous_lin a)).const_mul _
    · exact (integrable_of_cont ((continuous_lin a).pow 2)).add
        ((integrable_of_cont (continuous_lin a)).const_mul _)
    · exact integrable_const _
  rw [hint] at h
  have hrhs : (σ Set.univ).toReal⁻¹ * ((σ Set.univ).toReal / 3 + (σ Set.univ).toReal / 9) = 4/9 := by
    field_simp; ring
  rw [hrhs] at h
  have hself : ∑ i, a i * c i x0 = 1 := by
    simp only [a]; rw [← ha]; apply Finset.sum_congr rfl; intro i _; ring
  have hterm : (16/9 : ℝ) ≤ ∑ y ∈ X, ((∑ i, a i * c i y) ^ 2 + (2/3) * (∑ i, a i * c i y) + 1/9) := by
    have hnn : ∀ y ∈ X, 0 ≤ (∑ i, a i * c i y) ^ 2 + (2/3) * (∑ i, a i * c i y) + 1/9 := by
      intro y _; nlinarith [sq_nonneg (∑ i, a i * c i y + 1/3)]
    have := Finset.single_le_sum hnn hx0
    rw [hself] at this
    linarith
  have hNpos : (0 : ℝ) < X.card := by exact_mod_cast (by omega : 0 < X.card)
  by_contra hlt
  have hle : (X.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : X.card ≤ 3)
  have : (X.card : ℝ)⁻¹ * (16/9) ≤ 4/9 := by
    rw [← h]; exact mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hNpos.le)
  rw [inv_mul_le_iff₀ hNpos] at this
  linarith

lemma one_add_lin_nonneg (x0 y : S2) : 0 ≤ 1 + ∑ i, c i x0 * c i y := by
  have h1 := sq_sum_c x0
  have h2 := sq_sum_c y
  rw [Fin.sum_univ_three] at h1 h2 ⊢
  nlinarith [sq_nonneg (c 0 x0 + c 0 y), sq_nonneg (c 1 x0 + c 1 y), sq_nonneg (c 2 x0 + c 2 y)]

lemma lower3 (X : Finset S2) (hX : IsDesign 3 X) : 6 ≤ X.card := by
  have hN := design_nonempty 3 X hX
  obtain ⟨x0, hx0⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
  let a : Fin 3 → ℝ := fun i => c i x0
  have ha : ∑ i, a i ^ 2 = 1 := sq_sum_c x0
  have hdeg : ((1 + Lin a) * Lin a ^ 2).totalDegree ≤ 3 := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (1 + Lin a).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_Lin a))
    have h2 : (Lin a ^ 2).totalDegree ≤ 2 := by
      refine (totalDegree_pow _ _).trans ?_
      have := totalDegree_Lin a; omega
    omega
  have h := hX _ hdeg
  have hev : ∀ y, ev ((1 + Lin a) * Lin a ^ 2) y = (∑ i, a i * c i y) ^ 2
      + (∑ i, a i * c i y) ^ 3 := by
    intro y
    have : ev ((1 + Lin a) * Lin a ^ 2) y = (1 + ev (Lin a) y) * ev (Lin a) y ^ 2 := by simp [ev]
    rw [this, ev_Lin]; ring
  simp only [hev] at h
  have hT := total_pos
  have hi2 : Integrable (fun y => (∑ i, a i * c i y) ^ 2) σ :=
    integrable_of_cont ((continuous_lin a).pow 2)
  have hi3 : Integrable (fun y => (∑ i, a i * c i y) ^ 3) σ :=
    integrable_of_cont ((continuous_lin a).pow 3)
  rw [integral_add hi2 hi3, integral_lin_cube, integral_lin_sq, ha] at h
  have hrhs : (σ Set.univ).toReal⁻¹ * ((σ Set.univ).toReal / 3 * 1 + 0) = 1/3 := by
    field_simp; ring
  rw [hrhs] at h
  have hself : ∑ i, a i * c i x0 = 1 := by
    simp only [a]; rw [← ha]; apply Finset.sum_congr rfl; intro i _; ring
  have hterm : (2 : ℝ) ≤ ∑ y ∈ X, ((∑ i, a i * c i y) ^ 2 + (∑ i, a i * c i y) ^ 3) := by
    have hnn : ∀ y ∈ X, 0 ≤ (∑ i, a i * c i y) ^ 2 + (∑ i, a i * c i y) ^ 3 := by
      intro y _
      have h1 := one_add_lin_nonneg x0 y
      have : (∑ i, a i * c i y) ^ 2 + (∑ i, a i * c i y) ^ 3
          = (1 + ∑ i, c i x0 * c i y) * (∑ i, a i * c i y) ^ 2 := by simp only [a]; ring
      rw [this]; exact mul_nonneg h1 (sq_nonneg _)
    have := Finset.single_le_sum hnn hx0
    rw [hself] at this
    linarith
  have hNpos : (0 : ℝ) < X.card := by exact_mod_cast (by omega : 0 < X.card)
  by_contra hlt
  have hle : (X.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : X.card ≤ 5)
  have : (X.card : ℝ)⁻¹ * 2 ≤ 1/3 := by
    rw [← h]; exact mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hNpos.le)
  rw [inv_mul_le_iff₀ hNpos] at this
  linarith

end WBDesign2

namespace WBDesign2

open MeasureTheory OMA.S_oeis_a076868 MvPolynomial WBDesign
open scoped Pointwise

lemma mono_three (d : Fin 3 →₀ ℕ) (x : S2) : mono d x = c 0 x ^ d 0 * c 1 x ^ d 1 * c 2 x ^ d 2 := by
  simp [mono, c, Fin.prod_univ_three]

lemma design_of_moments (t : ℕ) (X : Finset S2)
    (h : ∀ d : Fin 3 →₀ ℕ, ∑ i, d i ≤ t →
      (X.card : ℝ)⁻¹ * ∑ x ∈ X, mono d x = (σ Set.univ).toReal⁻¹ * ∫ x, mono d x ∂σ) :
    IsDesign t X := by
  intro f hf
  have hint : ∫ x, ev f x ∂σ = ∑ d ∈ f.support, f.coeff d * ∫ x, mono d x ∂σ := by
    simp_rw [ev_eq]
    rw [integral_finsetSum]
    · congr 1; ext d; rw [integral_const_mul]
    · intro d _
      exact (integrable_of_cont (continuous_mono d)).const_mul _
  rw [hint]
  simp_rw [ev_eq]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i, d i ≤ t := by
    have := le_totalDegree hd
    rw [degree_sum] at this
    omega
  have := h d hdeg
  rw [← Finset.mul_sum]
  calc (X.card : ℝ)⁻¹ * (f.coeff d * ∑ x ∈ X, mono d x)
      = f.coeff d * ((X.card : ℝ)⁻¹ * ∑ x ∈ X, mono d x) := by ring
    _ = f.coeff d * ((σ Set.univ).toReal⁻¹ * ∫ x, mono d x ∂σ) := by rw [this]
    _ = (σ Set.univ).toReal⁻¹ * (f.coeff d * ∫ x, mono d x ∂σ) := by ring

/-- the moments of the normalized surface measure up to degree 3 -/
noncomputable def Mf (p q r : ℕ) : ℝ :=
  if p + q + r = 0 then 1 else if p + q + r = 2 ∧ (p = 2 ∨ q = 2 ∨ r = 2) then 1/3 else 0

lemma continuous_mon3 (p q r : ℕ) : Continuous (fun x : S2 => c 0 x ^ p * c 1 x ^ q * c 2 x ^ r) :=
  (((continuous_c 0).pow p).mul ((continuous_c 1).pow q)).mul ((continuous_c 2).pow r)

lemma sphere_mom (p q r : ℕ) (h : p + q + r ≤ 3) :
    (σ Set.univ).toReal⁻¹ * ∫ x, c 0 x ^ p * c 1 x ^ q * c 2 x ^ r ∂σ = Mf p q r := by
  have hT := total_pos
  rcases Nat.even_or_odd (p + q + r) with he | ho
  · have h02 : p + q + r = 0 ∨ p + q + r = 2 := by
      obtain ⟨k, hk⟩ := he; omega
    rcases h02 with h0 | h2
    · obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 0 ∧ r = 0 := by omega
      simp only [pow_zero, mul_one, integral_const, smul_eq_mul, measureReal_def, Mf]
      norm_num
      field_simp
    · have hp : p ≤ 2 := by omega
      have hq : q ≤ 2 := by omega
      have hr : r ≤ 2 := by omega
      have hii : ∀ i : Fin 3, (σ Set.univ).toReal⁻¹ * ∫ x, c i x * c i x ∂σ = 1/3 := by
        intro i; rw [integral_sq]; field_simp
      have hij : ∀ i j : Fin 3, i ≠ j → (σ Set.univ).toReal⁻¹ * ∫ x, c i x * c j x ∂σ = 0 := by
        intro i j hne; rw [integral_cc_ne i j hne, mul_zero]
      interval_cases p <;> interval_cases q <;> interval_cases r <;> (try omega) <;>
        simp only [pow_zero, pow_one, one_mul, mul_one, pow_two] <;>
        first
        | (rw [hii 0]; simp [Mf])
        | (rw [hii 1]; simp [Mf])
        | (rw [hii 2]; simp [Mf])
        | (rw [hij 0 1 (by decide)]; simp [Mf])
        | (rw [hij 0 2 (by decide)]; simp [Mf])
        | (rw [hij 1 2 (by decide)]; simp [Mf])
  · have hodd : ∀ x, (fun x : S2 => c 0 x ^ p * c 1 x ^ q * c 2 x ^ r) (negS x)
        = -((fun x : S2 => c 0 x ^ p * c 1 x ^ q * c 2 x ^ r) x) := by
      intro x
      have cn : ∀ i, c i (negS x) = -c i x := fun i => by simp only [c, negS_val, PiLp.neg_apply]
      show c 0 (negS x) ^ p * c 1 (negS x) ^ q * c 2 (negS x) ^ r = -(c 0 x ^ p * c 1 x ^ q * c 2 x ^ r)
      rw [cn, cn, cn, neg_pow, neg_pow (c 1 x), neg_pow (c 2 x)]
      have e : (-1 : ℝ) ^ p * (-1) ^ q * (-1) ^ r = -1 := by
        rw [← pow_add, ← pow_add, ho.neg_one_pow]
      linear_combination (c 0 x ^ p * c 1 x ^ q * c 2 x ^ r) * e
    rw [integral_odd _ (continuous_mon3 p q r) hodd, mul_zero]
    have h1 : p + q + r ≠ 0 := by obtain ⟨k, hk⟩ := ho; omega
    have h2 : p + q + r ≠ 2 := by obtain ⟨k, hk⟩ := ho; omega
    rw [Mf, if_neg h1, if_neg (fun hh => h2 hh.1)]

end WBDesign2

namespace WBDesign3

open MeasureTheory OMA.S_oeis_a076868 MvPolynomial WBDesign WBDesign2
open scoped Pointwise

lemma mem_of (v : E3) (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    v ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h2 : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simpa [sq_abs] using h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp h2

noncomputable def ta : ℝ := Real.sqrt (1/3)

lemma ta_sq : ta ^ 2 = 1/3 := Real.sq_sqrt (by norm_num)

noncomputable def tv (s0 s1 s2 : ℝ) : E3 := !₂[ta * s0, ta * s1, ta * s2]

lemma tv_mem (s0 s1 s2 : ℝ) (h0 : s0 ^ 2 = 1) (h1 : s1 ^ 2 = 1) (h2 : s2 ^ 2 = 1) :
    tv s0 s1 s2 ∈ Metric.sphere (0 : E3) 1 := by
  apply mem_of
  simp only [tv]
  simp
  rw [mul_pow, mul_pow, mul_pow, h0, h1, h2, ta_sq]; norm_num

noncomputable def tpt : Fin 4 → S2 := ![
  ⟨tv 1 1 1, tv_mem _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩,
  ⟨tv 1 (-1) (-1), tv_mem _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩,
  ⟨tv (-1) 1 (-1), tv_mem _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩,
  ⟨tv (-1) (-1) 1, tv_mem _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩]

lemma c_tv (i : Fin 3) (s0 s1 s2 : ℝ) (h) : c i (⟨tv s0 s1 s2, h⟩ : S2) = ta * ![s0, s1, s2] i := by
  fin_cases i <;> simp [c, tv]

lemma ta_pos : 0 < ta := Real.sqrt_pos.mpr (by norm_num)

lemma tpt_inj : Function.Injective tpt := by
  have hne : ta ≠ -ta := by linarith [ta_pos]
  intro i j hij
  have h0 := congrArg (c 0) hij
  have h1 := congrArg (c 1) hij
  fin_cases i <;> fin_cases j <;> simp [tpt, c_tv] at h0 h1 ⊢ <;> linarith [ta_pos]

def sgn : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

lemma tpt_c (k : Fin 4) (i : Fin 3) : c i (tpt k) = ta * sgn k i := by
  fin_cases k <;> fin_cases i <;> simp [tpt, c, tv, sgn]

lemma tet_mom (p q r : ℕ) (h : p + q + r ≤ 2) :
    ((4 : ℕ) : ℝ)⁻¹ * ∑ k, c 0 (tpt k) ^ p * c 1 (tpt k) ^ q * c 2 (tpt k) ^ r = Mf p q r := by
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  have hr : r ≤ 2 := by omega
  simp only [tpt_c, Fin.sum_univ_four]
  simp [sgn]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> (try omega) <;>
    simp [Mf] <;> nlinarith [ta_sq]

def osgn : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

lemma osgn_mem (k : Fin 6) : WithLp.toLp 2 (osgn k) ∈ Metric.sphere (0 : E3) 1 := by
  apply mem_of
  fin_cases k <;> simp [osgn]

noncomputable def opt (k : Fin 6) : S2 := ⟨WithLp.toLp 2 (osgn k), osgn_mem k⟩

lemma opt_c (k : Fin 6) (i : Fin 3) : c i (opt k) = osgn k i := by
  simp [opt, c]

lemma opt_inj : Function.Injective opt := by
  intro i j hij
  have h0 := congrArg (c 0) hij
  have h1 := congrArg (c 1) hij
  have h2 := congrArg (c 2) hij
  simp only [opt_c] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp [osgn] at h0 h1 h2 ⊢ <;> linarith

lemma oct_mom (p q r : ℕ) (h : p + q + r ≤ 3) :
    ((6 : ℕ) : ℝ)⁻¹ * ∑ k, c 0 (opt k) ^ p * c 1 (opt k) ^ q * c 2 (opt k) ^ r = Mf p q r := by
  have hp : p ≤ 3 := by omega
  have hq : q ≤ 3 := by omega
  have hr : r ≤ 3 := by omega
  simp only [opt_c, Fin.sum_univ_six]
  simp [osgn]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> (try omega) <;>
    simp [Mf] <;> norm_num

lemma design_of_pts {n : ℕ} (t : ℕ) (pt : Fin n → S2) (hinj : Function.Injective pt)
    (hm : ∀ p q r : ℕ, p + q + r ≤ t →
      ((n : ℕ) : ℝ)⁻¹ * ∑ k, c 0 (pt k) ^ p * c 1 (pt k) ^ q * c 2 (pt k) ^ r = Mf p q r)
    (ht : t ≤ 3) :
    (Finset.univ.map ⟨pt, hinj⟩).card = n ∧ IsDesign t (Finset.univ.map ⟨pt, hinj⟩) := by
  refine ⟨by simp, design_of_moments t _ ?_⟩
  intro d hd
  rw [Fin.sum_univ_three] at hd
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, mono_three]
  rw [hm _ _ _ hd, sphere_mom _ _ _ (by omega)]

theorem H2_proof : ((∃ X : Finset S2, X.card = 4 ∧ IsDesign 2 X) ∧
      ∀ X : Finset S2, IsDesign 2 X → 4 ≤ X.card) ∧
    ((∃ X : Finset S2, X.card = 6 ∧ IsDesign 3 X) ∧
      ∀ X : Finset S2, IsDesign 3 X → 6 ≤ X.card) :=
  ⟨⟨⟨_, design_of_pts 2 tpt tpt_inj tet_mom (by norm_num)⟩, lower2⟩,
    ⟨⟨_, design_of_pts 3 opt opt_inj oct_mom (by norm_num)⟩, lower3⟩⟩

end WBDesign3

theorem OMA.solution : OMA.R_oeis_a076868_R1.H2 := WBDesign3.H2_proof
