import OMAReductions.R_oeis_a238878_R1
import Mathlib.Data.Set.Card

/-!
# A238878: for every n ≤ 50, a(n) > 0, and a(n) = 1 only for the listed n

Finite check of step `oeis-a238878.R1.H1`. For each n ≤ 50 we exhibit one or two
witnesses k ≤ n such that `pr(pr(k)) - pr(k) + 1` and `pr(pr(k*n)) - pr(k*n) + 1`
are both prime. The 119 selected prime ranks (up to the 15401-st prime 168869)
are certified by a kernel-checked prime-count scan; primality is trial division.
Two distinct witnesses give `a n ≥ 2` (so `a n ≠ 1`) off the listed exceptions.
-/

namespace A238878W

def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | Nat.succ f, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (Nat.beq (Nat.mod n d) 0) false (tdiv n f (Nat.succ d)))

theorem tdiv_iff (n : ℕ) : ∀ f d : ℕ, n < (d + f) * (d + f) →
    (tdiv n f d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n)
  | 0, d, h => by
    simp only [tdiv, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at h
    omega
  | Nat.succ f, d, h => by
    simp only [tdiv]
    by_cases h1 : n < d * d
    · have hb : Nat.blt n (Nat.mul d d) = true := by
        simpa [Nat.blt_eq] using h1
      rw [hb, cond_true]
      simp only [true_iff]
      intro m hm hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · have hb : Nat.blt n (Nat.mul d d) = false :=
        Bool.eq_false_iff.mpr (fun h' => h1 (by rw [Nat.blt_eq] at h'; exact h'))
      rw [hb, cond_false]
      by_cases h2 : n % d = 0
      · have hb2 : Nat.beq (Nat.mod n d) 0 = true := by
          rw [Nat.beq_eq]; exact h2
        rw [hb2, cond_true]
        simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨d, le_refl d, by omega, fun h3 => h3 (Nat.dvd_of_mod_eq_zero h2)⟩
      · have hb2 : Nat.beq (Nat.mod n d) 0 = false :=
          Bool.eq_false_iff.mpr (fun h' => h2 (by rw [Nat.beq_eq] at h'; exact h'))
        rw [hb2, cond_false]
        have hh : n < (Nat.succ d + f) * (Nat.succ d + f) := by
          have e : Nat.succ d + f = d + Nat.succ f := by omega
          rw [e]; exact h
        rw [tdiv_iff n f (Nat.succ d) hh]
        constructor
        · intro hall m hm hmm
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv)
          · exact hall m hlt hmm
        · intro hall m hm hmm
          exact hall m (Nat.le_of_succ_le hm) hmm


/-- Trial division by odd numbers `d, d + 2, ...` (for odd `n` and odd `d`). -/
def tdiv2 (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | Nat.succ f, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (Nat.beq (Nat.mod n d) 0) false (tdiv2 n f (Nat.add d 2)))

theorem tdiv2_iff (n : ℕ) (hn : n % 2 = 1) : ∀ f d : ℕ, d % 2 = 1 → n < (d + 2 * f) * (d + 2 * f) →
    (tdiv2 n f d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n)
  | 0, d, _, h => by
    simp only [tdiv2, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at h
    omega
  | Nat.succ f, d, hd, h => by
    simp only [tdiv2]
    by_cases h1 : n < d * d
    · have hb : Nat.blt n (Nat.mul d d) = true := by
        simpa [Nat.blt_eq] using h1
      rw [hb, cond_true]
      simp only [true_iff]
      intro m hm hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · have hb : Nat.blt n (Nat.mul d d) = false :=
        Bool.eq_false_iff.mpr (fun h' => h1 (by rw [Nat.blt_eq] at h'; exact h'))
      rw [hb, cond_false]
      by_cases h2 : n % d = 0
      · have hb2 : Nat.beq (Nat.mod n d) 0 = true := by
          rw [Nat.beq_eq]; exact h2
        rw [hb2, cond_true]
        simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨d, le_refl d, by omega, fun h3 => h3 (Nat.dvd_of_mod_eq_zero h2)⟩
      · have hb2 : Nat.beq (Nat.mod n d) 0 = false :=
          Bool.eq_false_iff.mpr (fun h' => h2 (by rw [Nat.beq_eq] at h'; exact h'))
        rw [hb2, cond_false]
        have hh : n < (Nat.add d 2 + 2 * f) * (Nat.add d 2 + 2 * f) := by
          have e : Nat.add d 2 + 2 * f = d + 2 * Nat.succ f := by simp [Nat.add_eq]; omega
          rw [e]; exact h
        rw [tdiv2_iff n hn f (Nat.add d 2) (by simp [Nat.add_eq]; omega) hh]
        constructor
        · intro hall m hm hmm hdvd
          rcases (by omega : m = d ∨ m = d + 1 ∨ d + 2 ≤ m) with he | he | hlt
          · exact h2 (Nat.mod_eq_zero_of_dvd (he ▸ hdvd))
          · have h2m : 2 ∣ m := ⟨(d + 1) / 2, by omega⟩
            have := Nat.mod_eq_zero_of_dvd (h2m.trans hdvd)
            omega
          · exact hall m (by simp [Nat.add_eq]; omega) hmm hdvd
        · intro hall m hm hmm
          exact hall m (by simp [Nat.add_eq] at hm; omega) hmm


def LIM : ℕ := 168870

def isPr (n : ℕ) : Bool :=
  or (Nat.beq n 2) (and (Nat.ble 3 n) (and (Nat.beq (Nat.mod n 2) 1) (tdiv2 n 220 3)))

theorem isPr_iff {n : ℕ} (h : n < LIM) : isPr n = true ↔ n.Prime := by
  unfold isPr
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.beq_eq]
  constructor
  · rintro (rfl | ⟨h3, hodd0, ht⟩)
    · exact Nat.prime_two
    · have hodd : n % 2 = 1 := hodd0
      rw [tdiv2_iff n hodd 220 3 (by norm_num) (by unfold LIM at h; omega)] at ht
      rw [Nat.prime_def_le_sqrt]
      refine ⟨by omega, fun m hm hms hdvd => ?_⟩
      have hmm := Nat.le_sqrt.mp hms
      rcases (by omega : m = 2 ∨ 3 ≤ m) with he | h3m
      · have := Nat.mod_eq_zero_of_dvd (he ▸ hdvd); omega
      · exact ht m h3m hmm hdvd
  · intro hp
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact Or.inl h2
    · right
      have h3 : 3 ≤ n := by
        rcases (by omega : n = 1 ∨ 3 ≤ n ∨ n = 0) with rfl | h | rfl
        · exact absurd hp Nat.not_prime_one
        · exact h
        · exact absurd hp Nat.not_prime_zero
      refine ⟨h3, hodd, ?_⟩
      rw [tdiv2_iff n hodd 220 3 (by norm_num) (by unfold LIM at h; omega)]
      intro m hm hmm hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with he | he
      · omega
      · subst he
        have : m * m ≤ m := hmm
        have : m * 3 ≤ m * m := Nat.mul_le_mul_left m hm
        omega

/-- Checkpoints `(p, idx)`: `p` is prime and `Nat.count Nat.Prime p = idx`. -/
def CL : List (ℕ × ℕ) := [(2, 0), (3, 1), (5, 2), (7, 3), (11, 4), (13, 5), (17, 6), (23, 8), (31, 10), (41, 12), (43, 13), (59, 16), (61, 17), (71, 19), (83, 22), (89, 23), (103, 26), (109, 28), (127, 30), (139, 33), (151, 35), (173, 39), (179, 40), (181, 41), (191, 42), (199, 45), (211, 46), (223, 47), (271, 57), (281, 59), (283, 60), (293, 61), (307, 62), (311, 63), (317, 65), (337, 67), (349, 69), (353, 70), (431, 82), (461, 88), (463, 89), (541, 99), (563, 102), (571, 104), (599, 108), (719, 127), (743, 131), (751, 132), (797, 138), (811, 140), (823, 142), (827, 143), (877, 150), (911, 155), (953, 161), (971, 163), (1031, 172), (1087, 180), (1217, 198), (1297, 210), (1409, 222), (1741, 270), (1753, 272), (1777, 274), (1801, 278), (1823, 280), (1913, 292), (2027, 306), (2063, 310), (2099, 316), (2239, 332), (2269, 336), (2309, 342), (2351, 348), (2521, 368), (2713, 395), (3299, 462), (3359, 472), (3433, 480), (3533, 493), (3727, 519), (3833, 531), (3911, 540), (4051, 558), (4057, 559), (4153, 570), (4261, 584), (4789, 643), (5441, 718), (5651, 742), (5701, 750), (5743, 755), (6229, 810), (6323, 822), (6353, 826), (7109, 910), (7523, 952), (7649, 970), (7723, 979), (14969, 1752), (15227, 1776), (15401, 1799), (15413, 1800), (19777, 2238), (20441, 2308), (22549, 2520), (24439, 2712), (31181, 3358), (32003, 3432), (32969, 3532), (34919, 3726), (36083, 3832), (38377, 4050), (38459, 4056), (40693, 4260), (46307, 4788), (56633, 5742), (78721, 7722), (168869, 15400)]

def popT (m c : ℕ) : List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [] => some []
  | e :: t =>
    if e.1 < m then none
    else if e.1 = m then
      if isPr m = true ∧ e.2 = c then some t else none
    else some (e :: t)

def scan : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ × List (ℕ × ℕ))
  | 0, m, c, T => some (m, c, T)
  | Nat.succ f, m, c, T =>
    match popT m c T with
    | none => none
    | some T' =>
      cond (isPr m) (scan f (Nat.succ m) (Nat.succ c) T') (scan f (Nat.succ m) c T')

theorem popT_sound {m c : ℕ} (hc : c = Nat.count Nat.Prime m) (hm : m < LIM) :
    ∀ (T T' : List (ℕ × ℕ)), popT m c T = some T' →
      ∀ x ∈ T, x ∈ T' ∨ (x.1.Prime ∧ Nat.count Nat.Prime x.1 = x.2)
  | [], T', h => by simp
  | e :: t, T', h => by
    simp only [popT] at h
    by_cases hlt : e.1 < m
    · rw [if_pos hlt] at h; cases h
    · rw [if_neg hlt] at h
      by_cases heq : e.1 = m
      · rw [if_pos heq] at h
        by_cases hok : isPr m = true ∧ e.2 = c
        · rw [if_pos hok] at h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · right
            have hpr : m.Prime := (isPr_iff hm).mp hok.1
            subst heq
            exact ⟨hpr, by rw [hok.2, hc]⟩
          · simp only [Option.some.injEq] at h
            left; rwa [← h]
        · rw [if_neg hok] at h; cases h
      · rw [if_neg heq] at h
        intro x hx
        left
        simp only [Option.some.injEq] at h
        rwa [← h]

theorem scan_sound : ∀ (f m c : ℕ) (T : List (ℕ × ℕ)) (r : ℕ × ℕ × List (ℕ × ℕ)),
    scan f m c T = some r → m + f ≤ LIM → c = Nat.count Nat.Prime m →
    r.1 = m + f ∧ r.2.1 = Nat.count Nat.Prime (m + f) ∧
      ∀ x ∈ T, x ∈ r.2.2 ∨ (x.1.Prime ∧ Nat.count Nat.Prime x.1 = x.2)
  | 0, m, c, T, r, h, _, hc => by
    simp only [scan, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc, fun x hx => Or.inl hx⟩
  | Nat.succ f, m, c, T, r, h, hlim, hc => by
    simp only [scan] at h
    cases hp : popT m c T with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some T' =>
      rw [hp] at h
      dsimp only at h
      have hmL : m < LIM := by omega
      have hpop := popT_sound hc hmL T T' hp
      cases hq : isPr m
      · rw [hq, cond_false] at h
        have hnp : ¬ m.Prime := fun hpr => by rw [(isPr_iff hmL).mpr hpr] at hq; exact absurd hq (by simp)
        have hc' : c = Nat.count Nat.Prime (Nat.succ m) := by
          rw [Nat.count_succ, if_neg hnp, hc]; rfl
        obtain ⟨h1, h2, h3⟩ := scan_sound f (Nat.succ m) c T' r h (by omega) hc'
        refine ⟨by rw [h1]; omega, by rw [h2]; congr 1; omega, ?_⟩
        intro x hx
        rcases hpop x hx with hx' | hg
        · exact h3 x hx'
        · exact Or.inr hg
      · rw [hq, cond_true] at h
        have hpr : m.Prime := (isPr_iff hmL).mp hq
        have hc' : Nat.succ c = Nat.count Nat.Prime (Nat.succ m) := by
          rw [Nat.count_succ, if_pos hpr, hc]
        obtain ⟨h1, h2, h3⟩ := scan_sound f (Nat.succ m) (Nat.succ c) T' r h (by omega) hc'
        refine ⟨by rw [h1]; omega, by rw [h2]; congr 1; omega, ?_⟩
        intro x hx
        rcases hpop x hx with hx' | hg
        · exact h3 x hx'
        · exact Or.inr hg

set_option maxRecDepth 100000 in
theorem ch0 : scan 2500 0 0 (CL.drop 0) = some (2500, 367, CL.drop 74) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch1 : scan 2500 2500 367 (CL.drop 74) = some (5000, 669, CL.drop 88) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch2 : scan 2500 5000 669 (CL.drop 88) = some (7500, 950, CL.drop 96) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch3 : scan 2500 7500 950 (CL.drop 96) = some (10000, 1229, CL.drop 99) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch4 : scan 2500 10000 1229 (CL.drop 99) = some (12500, 1492, CL.drop 99) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch5 : scan 2500 12500 1492 (CL.drop 99) = some (15000, 1754, CL.drop 100) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch6 : scan 2500 15000 1754 (CL.drop 100) = some (17500, 2014, CL.drop 103) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch7 : scan 2500 17500 2014 (CL.drop 103) = some (20000, 2262, CL.drop 104) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch8 : scan 2500 20000 2262 (CL.drop 104) = some (22500, 2515, CL.drop 105) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch9 : scan 2500 22500 2515 (CL.drop 105) = some (25000, 2762, CL.drop 107) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch10 : scan 2500 25000 2762 (CL.drop 107) = some (27500, 3004, CL.drop 107) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch11 : scan 2500 27500 3004 (CL.drop 107) = some (30000, 3245, CL.drop 107) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch12 : scan 2500 30000 3245 (CL.drop 107) = some (32500, 3487, CL.drop 109) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch13 : scan 2500 32500 3487 (CL.drop 109) = some (35000, 3732, CL.drop 111) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch14 : scan 2500 35000 3732 (CL.drop 111) = some (37500, 3968, CL.drop 112) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch15 : scan 2500 37500 3968 (CL.drop 112) = some (40000, 4203, CL.drop 114) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch16 : scan 2500 40000 4203 (CL.drop 114) = some (42500, 4447, CL.drop 115) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch17 : scan 2500 42500 4447 (CL.drop 115) = some (45000, 4675, CL.drop 115) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch18 : scan 2500 45000 4675 (CL.drop 115) = some (47500, 4895, CL.drop 116) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch19 : scan 2500 47500 4895 (CL.drop 116) = some (50000, 5133, CL.drop 116) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch20 : scan 2500 50000 5133 (CL.drop 116) = some (52500, 5359, CL.drop 116) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch21 : scan 2500 52500 5359 (CL.drop 116) = some (55000, 5590, CL.drop 116) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch22 : scan 2500 55000 5590 (CL.drop 116) = some (57500, 5827, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch23 : scan 2500 57500 5827 (CL.drop 117) = some (60000, 6057, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch24 : scan 2500 60000 6057 (CL.drop 117) = some (62500, 6275, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch25 : scan 2500 62500 6275 (CL.drop 117) = some (65000, 6493, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch26 : scan 2500 65000 6493 (CL.drop 117) = some (67500, 6725, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch27 : scan 2500 67500 6725 (CL.drop 117) = some (70000, 6935, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch28 : scan 2500 70000 6935 (CL.drop 117) = some (72500, 7172, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch29 : scan 2500 72500 7172 (CL.drop 117) = some (75000, 7393, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch30 : scan 2500 75000 7393 (CL.drop 117) = some (77500, 7613, CL.drop 117) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch31 : scan 2500 77500 7613 (CL.drop 117) = some (80000, 7837, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch32 : scan 2500 80000 7837 (CL.drop 118) = some (82500, 8065, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch33 : scan 2500 82500 8065 (CL.drop 118) = some (85000, 8277, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch34 : scan 2500 85000 8277 (CL.drop 118) = some (87500, 8492, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch35 : scan 2500 87500 8492 (CL.drop 118) = some (90000, 8713, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch36 : scan 2500 90000 8713 (CL.drop 118) = some (92500, 8935, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch37 : scan 2500 92500 8935 (CL.drop 118) = some (95000, 9157, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch38 : scan 2500 95000 9157 (CL.drop 118) = some (97500, 9375, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch39 : scan 2500 97500 9375 (CL.drop 118) = some (100000, 9592, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch40 : scan 2500 100000 9592 (CL.drop 118) = some (102500, 9814, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch41 : scan 2500 102500 9814 (CL.drop 118) = some (105000, 10024, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch42 : scan 2500 105000 10024 (CL.drop 118) = some (107500, 10234, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch43 : scan 2500 107500 10234 (CL.drop 118) = some (110000, 10453, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch44 : scan 2500 110000 10453 (CL.drop 118) = some (112500, 10662, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch45 : scan 2500 112500 10662 (CL.drop 118) = some (115000, 10871, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch46 : scan 2500 115000 10871 (CL.drop 118) = some (117500, 11086, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch47 : scan 2500 117500 11086 (CL.drop 118) = some (120000, 11301, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch48 : scan 2500 120000 11301 (CL.drop 118) = some (122500, 11522, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch49 : scan 2500 122500 11522 (CL.drop 118) = some (125000, 11734, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch50 : scan 2500 125000 11734 (CL.drop 118) = some (127500, 11940, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch51 : scan 2500 127500 11940 (CL.drop 118) = some (130000, 12159, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch52 : scan 2500 130000 12159 (CL.drop 118) = some (132500, 12367, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch53 : scan 2500 132500 12367 (CL.drop 118) = some (135000, 12576, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch54 : scan 2500 135000 12576 (CL.drop 118) = some (137500, 12802, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch55 : scan 2500 137500 12802 (CL.drop 118) = some (140000, 13010, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch56 : scan 2500 140000 13010 (CL.drop 118) = some (142500, 13222, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch57 : scan 2500 142500 13222 (CL.drop 118) = some (145000, 13422, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch58 : scan 2500 145000 13422 (CL.drop 118) = some (147500, 13634, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch59 : scan 2500 147500 13634 (CL.drop 118) = some (150000, 13848, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch60 : scan 2500 150000 13848 (CL.drop 118) = some (152500, 14065, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch61 : scan 2500 152500 14065 (CL.drop 118) = some (155000, 14272, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch62 : scan 2500 155000 14272 (CL.drop 118) = some (157500, 14482, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch63 : scan 2500 157500 14482 (CL.drop 118) = some (160000, 14683, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch64 : scan 2500 160000 14683 (CL.drop 118) = some (162500, 14885, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch65 : scan 2500 162500 14885 (CL.drop 118) = some (165000, 15093, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch66 : scan 2500 165000 15093 (CL.drop 118) = some (167500, 15302, CL.drop 118) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch67 : scan 1370 167500 15302 (CL.drop 118) = some (168870, 15401, CL.drop 119) := by
  decide +kernel

theorem count_zero : Nat.count Nat.Prime 0 = 0 := by simp [Nat.count]

theorem or_cert {T T' : List (ℕ × ℕ)}
    (h : ∀ x ∈ T, x ∈ T' ∨ (x.1.Prime ∧ Nat.count Nat.Prime x.1 = x.2))
    (h' : ∀ x ∈ T', x.1.Prime ∧ Nat.count Nat.Prime x.1 = x.2) :
    ∀ x ∈ T, x.1.Prime ∧ Nat.count Nat.Prime x.1 = x.2 := by
  intro x hx; rcases h x hx with hx' | hg
  · exact h' x hx'
  · exact hg

theorem all_certified : ∀ x ∈ CL, x.1.Prime ∧ Nat.count Nat.Prime x.1 = x.2 := by
  have i0 := scan_sound 2500 0 0 (CL.drop 0) _ ch0 (by unfold LIM; norm_num) count_zero
  have i1 := scan_sound 2500 2500 367 (CL.drop 74) _ ch1 (by unfold LIM; norm_num) i0.2.1
  have i2 := scan_sound 2500 5000 669 (CL.drop 88) _ ch2 (by unfold LIM; norm_num) i1.2.1
  have i3 := scan_sound 2500 7500 950 (CL.drop 96) _ ch3 (by unfold LIM; norm_num) i2.2.1
  have i4 := scan_sound 2500 10000 1229 (CL.drop 99) _ ch4 (by unfold LIM; norm_num) i3.2.1
  have i5 := scan_sound 2500 12500 1492 (CL.drop 99) _ ch5 (by unfold LIM; norm_num) i4.2.1
  have i6 := scan_sound 2500 15000 1754 (CL.drop 100) _ ch6 (by unfold LIM; norm_num) i5.2.1
  have i7 := scan_sound 2500 17500 2014 (CL.drop 103) _ ch7 (by unfold LIM; norm_num) i6.2.1
  have i8 := scan_sound 2500 20000 2262 (CL.drop 104) _ ch8 (by unfold LIM; norm_num) i7.2.1
  have i9 := scan_sound 2500 22500 2515 (CL.drop 105) _ ch9 (by unfold LIM; norm_num) i8.2.1
  have i10 := scan_sound 2500 25000 2762 (CL.drop 107) _ ch10 (by unfold LIM; norm_num) i9.2.1
  have i11 := scan_sound 2500 27500 3004 (CL.drop 107) _ ch11 (by unfold LIM; norm_num) i10.2.1
  have i12 := scan_sound 2500 30000 3245 (CL.drop 107) _ ch12 (by unfold LIM; norm_num) i11.2.1
  have i13 := scan_sound 2500 32500 3487 (CL.drop 109) _ ch13 (by unfold LIM; norm_num) i12.2.1
  have i14 := scan_sound 2500 35000 3732 (CL.drop 111) _ ch14 (by unfold LIM; norm_num) i13.2.1
  have i15 := scan_sound 2500 37500 3968 (CL.drop 112) _ ch15 (by unfold LIM; norm_num) i14.2.1
  have i16 := scan_sound 2500 40000 4203 (CL.drop 114) _ ch16 (by unfold LIM; norm_num) i15.2.1
  have i17 := scan_sound 2500 42500 4447 (CL.drop 115) _ ch17 (by unfold LIM; norm_num) i16.2.1
  have i18 := scan_sound 2500 45000 4675 (CL.drop 115) _ ch18 (by unfold LIM; norm_num) i17.2.1
  have i19 := scan_sound 2500 47500 4895 (CL.drop 116) _ ch19 (by unfold LIM; norm_num) i18.2.1
  have i20 := scan_sound 2500 50000 5133 (CL.drop 116) _ ch20 (by unfold LIM; norm_num) i19.2.1
  have i21 := scan_sound 2500 52500 5359 (CL.drop 116) _ ch21 (by unfold LIM; norm_num) i20.2.1
  have i22 := scan_sound 2500 55000 5590 (CL.drop 116) _ ch22 (by unfold LIM; norm_num) i21.2.1
  have i23 := scan_sound 2500 57500 5827 (CL.drop 117) _ ch23 (by unfold LIM; norm_num) i22.2.1
  have i24 := scan_sound 2500 60000 6057 (CL.drop 117) _ ch24 (by unfold LIM; norm_num) i23.2.1
  have i25 := scan_sound 2500 62500 6275 (CL.drop 117) _ ch25 (by unfold LIM; norm_num) i24.2.1
  have i26 := scan_sound 2500 65000 6493 (CL.drop 117) _ ch26 (by unfold LIM; norm_num) i25.2.1
  have i27 := scan_sound 2500 67500 6725 (CL.drop 117) _ ch27 (by unfold LIM; norm_num) i26.2.1
  have i28 := scan_sound 2500 70000 6935 (CL.drop 117) _ ch28 (by unfold LIM; norm_num) i27.2.1
  have i29 := scan_sound 2500 72500 7172 (CL.drop 117) _ ch29 (by unfold LIM; norm_num) i28.2.1
  have i30 := scan_sound 2500 75000 7393 (CL.drop 117) _ ch30 (by unfold LIM; norm_num) i29.2.1
  have i31 := scan_sound 2500 77500 7613 (CL.drop 117) _ ch31 (by unfold LIM; norm_num) i30.2.1
  have i32 := scan_sound 2500 80000 7837 (CL.drop 118) _ ch32 (by unfold LIM; norm_num) i31.2.1
  have i33 := scan_sound 2500 82500 8065 (CL.drop 118) _ ch33 (by unfold LIM; norm_num) i32.2.1
  have i34 := scan_sound 2500 85000 8277 (CL.drop 118) _ ch34 (by unfold LIM; norm_num) i33.2.1
  have i35 := scan_sound 2500 87500 8492 (CL.drop 118) _ ch35 (by unfold LIM; norm_num) i34.2.1
  have i36 := scan_sound 2500 90000 8713 (CL.drop 118) _ ch36 (by unfold LIM; norm_num) i35.2.1
  have i37 := scan_sound 2500 92500 8935 (CL.drop 118) _ ch37 (by unfold LIM; norm_num) i36.2.1
  have i38 := scan_sound 2500 95000 9157 (CL.drop 118) _ ch38 (by unfold LIM; norm_num) i37.2.1
  have i39 := scan_sound 2500 97500 9375 (CL.drop 118) _ ch39 (by unfold LIM; norm_num) i38.2.1
  have i40 := scan_sound 2500 100000 9592 (CL.drop 118) _ ch40 (by unfold LIM; norm_num) i39.2.1
  have i41 := scan_sound 2500 102500 9814 (CL.drop 118) _ ch41 (by unfold LIM; norm_num) i40.2.1
  have i42 := scan_sound 2500 105000 10024 (CL.drop 118) _ ch42 (by unfold LIM; norm_num) i41.2.1
  have i43 := scan_sound 2500 107500 10234 (CL.drop 118) _ ch43 (by unfold LIM; norm_num) i42.2.1
  have i44 := scan_sound 2500 110000 10453 (CL.drop 118) _ ch44 (by unfold LIM; norm_num) i43.2.1
  have i45 := scan_sound 2500 112500 10662 (CL.drop 118) _ ch45 (by unfold LIM; norm_num) i44.2.1
  have i46 := scan_sound 2500 115000 10871 (CL.drop 118) _ ch46 (by unfold LIM; norm_num) i45.2.1
  have i47 := scan_sound 2500 117500 11086 (CL.drop 118) _ ch47 (by unfold LIM; norm_num) i46.2.1
  have i48 := scan_sound 2500 120000 11301 (CL.drop 118) _ ch48 (by unfold LIM; norm_num) i47.2.1
  have i49 := scan_sound 2500 122500 11522 (CL.drop 118) _ ch49 (by unfold LIM; norm_num) i48.2.1
  have i50 := scan_sound 2500 125000 11734 (CL.drop 118) _ ch50 (by unfold LIM; norm_num) i49.2.1
  have i51 := scan_sound 2500 127500 11940 (CL.drop 118) _ ch51 (by unfold LIM; norm_num) i50.2.1
  have i52 := scan_sound 2500 130000 12159 (CL.drop 118) _ ch52 (by unfold LIM; norm_num) i51.2.1
  have i53 := scan_sound 2500 132500 12367 (CL.drop 118) _ ch53 (by unfold LIM; norm_num) i52.2.1
  have i54 := scan_sound 2500 135000 12576 (CL.drop 118) _ ch54 (by unfold LIM; norm_num) i53.2.1
  have i55 := scan_sound 2500 137500 12802 (CL.drop 118) _ ch55 (by unfold LIM; norm_num) i54.2.1
  have i56 := scan_sound 2500 140000 13010 (CL.drop 118) _ ch56 (by unfold LIM; norm_num) i55.2.1
  have i57 := scan_sound 2500 142500 13222 (CL.drop 118) _ ch57 (by unfold LIM; norm_num) i56.2.1
  have i58 := scan_sound 2500 145000 13422 (CL.drop 118) _ ch58 (by unfold LIM; norm_num) i57.2.1
  have i59 := scan_sound 2500 147500 13634 (CL.drop 118) _ ch59 (by unfold LIM; norm_num) i58.2.1
  have i60 := scan_sound 2500 150000 13848 (CL.drop 118) _ ch60 (by unfold LIM; norm_num) i59.2.1
  have i61 := scan_sound 2500 152500 14065 (CL.drop 118) _ ch61 (by unfold LIM; norm_num) i60.2.1
  have i62 := scan_sound 2500 155000 14272 (CL.drop 118) _ ch62 (by unfold LIM; norm_num) i61.2.1
  have i63 := scan_sound 2500 157500 14482 (CL.drop 118) _ ch63 (by unfold LIM; norm_num) i62.2.1
  have i64 := scan_sound 2500 160000 14683 (CL.drop 118) _ ch64 (by unfold LIM; norm_num) i63.2.1
  have i65 := scan_sound 2500 162500 14885 (CL.drop 118) _ ch65 (by unfold LIM; norm_num) i64.2.1
  have i66 := scan_sound 2500 165000 15093 (CL.drop 118) _ ch66 (by unfold LIM; norm_num) i65.2.1
  have i67 := scan_sound 1370 167500 15302 (CL.drop 118) _ ch67 (by unfold LIM; norm_num) i66.2.1
  have hend : ∀ x ∈ CL.drop 119, x.1.Prime ∧ Nat.count Nat.Prime x.1 = x.2 := by
    intro x hx; cases hx
  have z68 := hend
  have z67 := or_cert i67.2.2 z68
  have z66 := or_cert i66.2.2 z67
  have z65 := or_cert i65.2.2 z66
  have z64 := or_cert i64.2.2 z65
  have z63 := or_cert i63.2.2 z64
  have z62 := or_cert i62.2.2 z63
  have z61 := or_cert i61.2.2 z62
  have z60 := or_cert i60.2.2 z61
  have z59 := or_cert i59.2.2 z60
  have z58 := or_cert i58.2.2 z59
  have z57 := or_cert i57.2.2 z58
  have z56 := or_cert i56.2.2 z57
  have z55 := or_cert i55.2.2 z56
  have z54 := or_cert i54.2.2 z55
  have z53 := or_cert i53.2.2 z54
  have z52 := or_cert i52.2.2 z53
  have z51 := or_cert i51.2.2 z52
  have z50 := or_cert i50.2.2 z51
  have z49 := or_cert i49.2.2 z50
  have z48 := or_cert i48.2.2 z49
  have z47 := or_cert i47.2.2 z48
  have z46 := or_cert i46.2.2 z47
  have z45 := or_cert i45.2.2 z46
  have z44 := or_cert i44.2.2 z45
  have z43 := or_cert i43.2.2 z44
  have z42 := or_cert i42.2.2 z43
  have z41 := or_cert i41.2.2 z42
  have z40 := or_cert i40.2.2 z41
  have z39 := or_cert i39.2.2 z40
  have z38 := or_cert i38.2.2 z39
  have z37 := or_cert i37.2.2 z38
  have z36 := or_cert i36.2.2 z37
  have z35 := or_cert i35.2.2 z36
  have z34 := or_cert i34.2.2 z35
  have z33 := or_cert i33.2.2 z34
  have z32 := or_cert i32.2.2 z33
  have z31 := or_cert i31.2.2 z32
  have z30 := or_cert i30.2.2 z31
  have z29 := or_cert i29.2.2 z30
  have z28 := or_cert i28.2.2 z29
  have z27 := or_cert i27.2.2 z28
  have z26 := or_cert i26.2.2 z27
  have z25 := or_cert i25.2.2 z26
  have z24 := or_cert i24.2.2 z25
  have z23 := or_cert i23.2.2 z24
  have z22 := or_cert i22.2.2 z23
  have z21 := or_cert i21.2.2 z22
  have z20 := or_cert i20.2.2 z21
  have z19 := or_cert i19.2.2 z20
  have z18 := or_cert i18.2.2 z19
  have z17 := or_cert i17.2.2 z18
  have z16 := or_cert i16.2.2 z17
  have z15 := or_cert i15.2.2 z16
  have z14 := or_cert i14.2.2 z15
  have z13 := or_cert i13.2.2 z14
  have z12 := or_cert i12.2.2 z13
  have z11 := or_cert i11.2.2 z12
  have z10 := or_cert i10.2.2 z11
  have z9 := or_cert i9.2.2 z10
  have z8 := or_cert i8.2.2 z9
  have z7 := or_cert i7.2.2 z8
  have z6 := or_cert i6.2.2 z7
  have z5 := or_cert i5.2.2 z6
  have z4 := or_cert i4.2.2 z5
  have z3 := or_cert i3.2.2 z4
  have z2 := or_cert i2.2.2 z3
  have z1 := or_cert i1.2.2 z2
  have z0 := or_cert i0.2.2 z1
  intro x hx; exact z0 x hx

theorem nth_of_cl {p idx : ℕ} (h : (p, idx) ∈ CL) : Nat.nth Nat.Prime idx = p := by
  have hci := all_certified (p, idx) h
  have hp : p.Prime := by simpa using hci.1
  have hc : Nat.count Nat.Prime p = idx := by simpa using hci.2
  exact hc ▸ Nat.nth_count hp

theorem prAt_1 : Nat.nth Nat.Prime 0 = 2 :=
  nth_of_cl (by decide +kernel : (2, 0) ∈ CL)
theorem prAt_2 : Nat.nth Nat.Prime 1 = 3 :=
  nth_of_cl (by decide +kernel : (3, 1) ∈ CL)
theorem prAt_3 : Nat.nth Nat.Prime 2 = 5 :=
  nth_of_cl (by decide +kernel : (5, 2) ∈ CL)
theorem prAt_4 : Nat.nth Nat.Prime 3 = 7 :=
  nth_of_cl (by decide +kernel : (7, 3) ∈ CL)
theorem prAt_5 : Nat.nth Nat.Prime 4 = 11 :=
  nth_of_cl (by decide +kernel : (11, 4) ∈ CL)
theorem prAt_6 : Nat.nth Nat.Prime 5 = 13 :=
  nth_of_cl (by decide +kernel : (13, 5) ∈ CL)
theorem prAt_7 : Nat.nth Nat.Prime 6 = 17 :=
  nth_of_cl (by decide +kernel : (17, 6) ∈ CL)
theorem prAt_9 : Nat.nth Nat.Prime 8 = 23 :=
  nth_of_cl (by decide +kernel : (23, 8) ∈ CL)
theorem prAt_11 : Nat.nth Nat.Prime 10 = 31 :=
  nth_of_cl (by decide +kernel : (31, 10) ∈ CL)
theorem prAt_13 : Nat.nth Nat.Prime 12 = 41 :=
  nth_of_cl (by decide +kernel : (41, 12) ∈ CL)
theorem prAt_14 : Nat.nth Nat.Prime 13 = 43 :=
  nth_of_cl (by decide +kernel : (43, 13) ∈ CL)
theorem prAt_17 : Nat.nth Nat.Prime 16 = 59 :=
  nth_of_cl (by decide +kernel : (59, 16) ∈ CL)
theorem prAt_18 : Nat.nth Nat.Prime 17 = 61 :=
  nth_of_cl (by decide +kernel : (61, 17) ∈ CL)
theorem prAt_20 : Nat.nth Nat.Prime 19 = 71 :=
  nth_of_cl (by decide +kernel : (71, 19) ∈ CL)
theorem prAt_23 : Nat.nth Nat.Prime 22 = 83 :=
  nth_of_cl (by decide +kernel : (83, 22) ∈ CL)
theorem prAt_24 : Nat.nth Nat.Prime 23 = 89 :=
  nth_of_cl (by decide +kernel : (89, 23) ∈ CL)
theorem prAt_27 : Nat.nth Nat.Prime 26 = 103 :=
  nth_of_cl (by decide +kernel : (103, 26) ∈ CL)
theorem prAt_29 : Nat.nth Nat.Prime 28 = 109 :=
  nth_of_cl (by decide +kernel : (109, 28) ∈ CL)
theorem prAt_31 : Nat.nth Nat.Prime 30 = 127 :=
  nth_of_cl (by decide +kernel : (127, 30) ∈ CL)
theorem prAt_34 : Nat.nth Nat.Prime 33 = 139 :=
  nth_of_cl (by decide +kernel : (139, 33) ∈ CL)
theorem prAt_36 : Nat.nth Nat.Prime 35 = 151 :=
  nth_of_cl (by decide +kernel : (151, 35) ∈ CL)
theorem prAt_40 : Nat.nth Nat.Prime 39 = 173 :=
  nth_of_cl (by decide +kernel : (173, 39) ∈ CL)
theorem prAt_41 : Nat.nth Nat.Prime 40 = 179 :=
  nth_of_cl (by decide +kernel : (179, 40) ∈ CL)
theorem prAt_42 : Nat.nth Nat.Prime 41 = 181 :=
  nth_of_cl (by decide +kernel : (181, 41) ∈ CL)
theorem prAt_43 : Nat.nth Nat.Prime 42 = 191 :=
  nth_of_cl (by decide +kernel : (191, 42) ∈ CL)
theorem prAt_46 : Nat.nth Nat.Prime 45 = 199 :=
  nth_of_cl (by decide +kernel : (199, 45) ∈ CL)
theorem prAt_47 : Nat.nth Nat.Prime 46 = 211 :=
  nth_of_cl (by decide +kernel : (211, 46) ∈ CL)
theorem prAt_48 : Nat.nth Nat.Prime 47 = 223 :=
  nth_of_cl (by decide +kernel : (223, 47) ∈ CL)
theorem prAt_58 : Nat.nth Nat.Prime 57 = 271 :=
  nth_of_cl (by decide +kernel : (271, 57) ∈ CL)
theorem prAt_60 : Nat.nth Nat.Prime 59 = 281 :=
  nth_of_cl (by decide +kernel : (281, 59) ∈ CL)
theorem prAt_61 : Nat.nth Nat.Prime 60 = 283 :=
  nth_of_cl (by decide +kernel : (283, 60) ∈ CL)
theorem prAt_62 : Nat.nth Nat.Prime 61 = 293 :=
  nth_of_cl (by decide +kernel : (293, 61) ∈ CL)
theorem prAt_63 : Nat.nth Nat.Prime 62 = 307 :=
  nth_of_cl (by decide +kernel : (307, 62) ∈ CL)
theorem prAt_64 : Nat.nth Nat.Prime 63 = 311 :=
  nth_of_cl (by decide +kernel : (311, 63) ∈ CL)
theorem prAt_66 : Nat.nth Nat.Prime 65 = 317 :=
  nth_of_cl (by decide +kernel : (317, 65) ∈ CL)
theorem prAt_68 : Nat.nth Nat.Prime 67 = 337 :=
  nth_of_cl (by decide +kernel : (337, 67) ∈ CL)
theorem prAt_70 : Nat.nth Nat.Prime 69 = 349 :=
  nth_of_cl (by decide +kernel : (349, 69) ∈ CL)
theorem prAt_71 : Nat.nth Nat.Prime 70 = 353 :=
  nth_of_cl (by decide +kernel : (353, 70) ∈ CL)
theorem prAt_83 : Nat.nth Nat.Prime 82 = 431 :=
  nth_of_cl (by decide +kernel : (431, 82) ∈ CL)
theorem prAt_89 : Nat.nth Nat.Prime 88 = 461 :=
  nth_of_cl (by decide +kernel : (461, 88) ∈ CL)
theorem prAt_90 : Nat.nth Nat.Prime 89 = 463 :=
  nth_of_cl (by decide +kernel : (463, 89) ∈ CL)
theorem prAt_100 : Nat.nth Nat.Prime 99 = 541 :=
  nth_of_cl (by decide +kernel : (541, 99) ∈ CL)
theorem prAt_103 : Nat.nth Nat.Prime 102 = 563 :=
  nth_of_cl (by decide +kernel : (563, 102) ∈ CL)
theorem prAt_105 : Nat.nth Nat.Prime 104 = 571 :=
  nth_of_cl (by decide +kernel : (571, 104) ∈ CL)
theorem prAt_109 : Nat.nth Nat.Prime 108 = 599 :=
  nth_of_cl (by decide +kernel : (599, 108) ∈ CL)
theorem prAt_128 : Nat.nth Nat.Prime 127 = 719 :=
  nth_of_cl (by decide +kernel : (719, 127) ∈ CL)
theorem prAt_132 : Nat.nth Nat.Prime 131 = 743 :=
  nth_of_cl (by decide +kernel : (743, 131) ∈ CL)
theorem prAt_133 : Nat.nth Nat.Prime 132 = 751 :=
  nth_of_cl (by decide +kernel : (751, 132) ∈ CL)
theorem prAt_139 : Nat.nth Nat.Prime 138 = 797 :=
  nth_of_cl (by decide +kernel : (797, 138) ∈ CL)
theorem prAt_141 : Nat.nth Nat.Prime 140 = 811 :=
  nth_of_cl (by decide +kernel : (811, 140) ∈ CL)
theorem prAt_143 : Nat.nth Nat.Prime 142 = 823 :=
  nth_of_cl (by decide +kernel : (823, 142) ∈ CL)
theorem prAt_144 : Nat.nth Nat.Prime 143 = 827 :=
  nth_of_cl (by decide +kernel : (827, 143) ∈ CL)
theorem prAt_151 : Nat.nth Nat.Prime 150 = 877 :=
  nth_of_cl (by decide +kernel : (877, 150) ∈ CL)
theorem prAt_156 : Nat.nth Nat.Prime 155 = 911 :=
  nth_of_cl (by decide +kernel : (911, 155) ∈ CL)
theorem prAt_162 : Nat.nth Nat.Prime 161 = 953 :=
  nth_of_cl (by decide +kernel : (953, 161) ∈ CL)
theorem prAt_164 : Nat.nth Nat.Prime 163 = 971 :=
  nth_of_cl (by decide +kernel : (971, 163) ∈ CL)
theorem prAt_173 : Nat.nth Nat.Prime 172 = 1031 :=
  nth_of_cl (by decide +kernel : (1031, 172) ∈ CL)
theorem prAt_181 : Nat.nth Nat.Prime 180 = 1087 :=
  nth_of_cl (by decide +kernel : (1087, 180) ∈ CL)
theorem prAt_199 : Nat.nth Nat.Prime 198 = 1217 :=
  nth_of_cl (by decide +kernel : (1217, 198) ∈ CL)
theorem prAt_211 : Nat.nth Nat.Prime 210 = 1297 :=
  nth_of_cl (by decide +kernel : (1297, 210) ∈ CL)
theorem prAt_223 : Nat.nth Nat.Prime 222 = 1409 :=
  nth_of_cl (by decide +kernel : (1409, 222) ∈ CL)
theorem prAt_271 : Nat.nth Nat.Prime 270 = 1741 :=
  nth_of_cl (by decide +kernel : (1741, 270) ∈ CL)
theorem prAt_273 : Nat.nth Nat.Prime 272 = 1753 :=
  nth_of_cl (by decide +kernel : (1753, 272) ∈ CL)
theorem prAt_275 : Nat.nth Nat.Prime 274 = 1777 :=
  nth_of_cl (by decide +kernel : (1777, 274) ∈ CL)
theorem prAt_279 : Nat.nth Nat.Prime 278 = 1801 :=
  nth_of_cl (by decide +kernel : (1801, 278) ∈ CL)
theorem prAt_281 : Nat.nth Nat.Prime 280 = 1823 :=
  nth_of_cl (by decide +kernel : (1823, 280) ∈ CL)
theorem prAt_293 : Nat.nth Nat.Prime 292 = 1913 :=
  nth_of_cl (by decide +kernel : (1913, 292) ∈ CL)
theorem prAt_307 : Nat.nth Nat.Prime 306 = 2027 :=
  nth_of_cl (by decide +kernel : (2027, 306) ∈ CL)
theorem prAt_311 : Nat.nth Nat.Prime 310 = 2063 :=
  nth_of_cl (by decide +kernel : (2063, 310) ∈ CL)
theorem prAt_317 : Nat.nth Nat.Prime 316 = 2099 :=
  nth_of_cl (by decide +kernel : (2099, 316) ∈ CL)
theorem prAt_333 : Nat.nth Nat.Prime 332 = 2239 :=
  nth_of_cl (by decide +kernel : (2239, 332) ∈ CL)
theorem prAt_337 : Nat.nth Nat.Prime 336 = 2269 :=
  nth_of_cl (by decide +kernel : (2269, 336) ∈ CL)
theorem prAt_343 : Nat.nth Nat.Prime 342 = 2309 :=
  nth_of_cl (by decide +kernel : (2309, 342) ∈ CL)
theorem prAt_349 : Nat.nth Nat.Prime 348 = 2351 :=
  nth_of_cl (by decide +kernel : (2351, 348) ∈ CL)
theorem prAt_369 : Nat.nth Nat.Prime 368 = 2521 :=
  nth_of_cl (by decide +kernel : (2521, 368) ∈ CL)
theorem prAt_396 : Nat.nth Nat.Prime 395 = 2713 :=
  nth_of_cl (by decide +kernel : (2713, 395) ∈ CL)
theorem prAt_463 : Nat.nth Nat.Prime 462 = 3299 :=
  nth_of_cl (by decide +kernel : (3299, 462) ∈ CL)
theorem prAt_473 : Nat.nth Nat.Prime 472 = 3359 :=
  nth_of_cl (by decide +kernel : (3359, 472) ∈ CL)
theorem prAt_481 : Nat.nth Nat.Prime 480 = 3433 :=
  nth_of_cl (by decide +kernel : (3433, 480) ∈ CL)
theorem prAt_494 : Nat.nth Nat.Prime 493 = 3533 :=
  nth_of_cl (by decide +kernel : (3533, 493) ∈ CL)
theorem prAt_520 : Nat.nth Nat.Prime 519 = 3727 :=
  nth_of_cl (by decide +kernel : (3727, 519) ∈ CL)
theorem prAt_532 : Nat.nth Nat.Prime 531 = 3833 :=
  nth_of_cl (by decide +kernel : (3833, 531) ∈ CL)
theorem prAt_541 : Nat.nth Nat.Prime 540 = 3911 :=
  nth_of_cl (by decide +kernel : (3911, 540) ∈ CL)
theorem prAt_559 : Nat.nth Nat.Prime 558 = 4051 :=
  nth_of_cl (by decide +kernel : (4051, 558) ∈ CL)
theorem prAt_560 : Nat.nth Nat.Prime 559 = 4057 :=
  nth_of_cl (by decide +kernel : (4057, 559) ∈ CL)
theorem prAt_571 : Nat.nth Nat.Prime 570 = 4153 :=
  nth_of_cl (by decide +kernel : (4153, 570) ∈ CL)
theorem prAt_585 : Nat.nth Nat.Prime 584 = 4261 :=
  nth_of_cl (by decide +kernel : (4261, 584) ∈ CL)
theorem prAt_644 : Nat.nth Nat.Prime 643 = 4789 :=
  nth_of_cl (by decide +kernel : (4789, 643) ∈ CL)
theorem prAt_719 : Nat.nth Nat.Prime 718 = 5441 :=
  nth_of_cl (by decide +kernel : (5441, 718) ∈ CL)
theorem prAt_743 : Nat.nth Nat.Prime 742 = 5651 :=
  nth_of_cl (by decide +kernel : (5651, 742) ∈ CL)
theorem prAt_751 : Nat.nth Nat.Prime 750 = 5701 :=
  nth_of_cl (by decide +kernel : (5701, 750) ∈ CL)
theorem prAt_756 : Nat.nth Nat.Prime 755 = 5743 :=
  nth_of_cl (by decide +kernel : (5743, 755) ∈ CL)
theorem prAt_811 : Nat.nth Nat.Prime 810 = 6229 :=
  nth_of_cl (by decide +kernel : (6229, 810) ∈ CL)
theorem prAt_823 : Nat.nth Nat.Prime 822 = 6323 :=
  nth_of_cl (by decide +kernel : (6323, 822) ∈ CL)
theorem prAt_827 : Nat.nth Nat.Prime 826 = 6353 :=
  nth_of_cl (by decide +kernel : (6353, 826) ∈ CL)
theorem prAt_911 : Nat.nth Nat.Prime 910 = 7109 :=
  nth_of_cl (by decide +kernel : (7109, 910) ∈ CL)
theorem prAt_953 : Nat.nth Nat.Prime 952 = 7523 :=
  nth_of_cl (by decide +kernel : (7523, 952) ∈ CL)
theorem prAt_971 : Nat.nth Nat.Prime 970 = 7649 :=
  nth_of_cl (by decide +kernel : (7649, 970) ∈ CL)
theorem prAt_980 : Nat.nth Nat.Prime 979 = 7723 :=
  nth_of_cl (by decide +kernel : (7723, 979) ∈ CL)
theorem prAt_1753 : Nat.nth Nat.Prime 1752 = 14969 :=
  nth_of_cl (by decide +kernel : (14969, 1752) ∈ CL)
theorem prAt_1777 : Nat.nth Nat.Prime 1776 = 15227 :=
  nth_of_cl (by decide +kernel : (15227, 1776) ∈ CL)
theorem prAt_1800 : Nat.nth Nat.Prime 1799 = 15401 :=
  nth_of_cl (by decide +kernel : (15401, 1799) ∈ CL)
theorem prAt_1801 : Nat.nth Nat.Prime 1800 = 15413 :=
  nth_of_cl (by decide +kernel : (15413, 1800) ∈ CL)
theorem prAt_2239 : Nat.nth Nat.Prime 2238 = 19777 :=
  nth_of_cl (by decide +kernel : (19777, 2238) ∈ CL)
theorem prAt_2309 : Nat.nth Nat.Prime 2308 = 20441 :=
  nth_of_cl (by decide +kernel : (20441, 2308) ∈ CL)
theorem prAt_2521 : Nat.nth Nat.Prime 2520 = 22549 :=
  nth_of_cl (by decide +kernel : (22549, 2520) ∈ CL)
theorem prAt_2713 : Nat.nth Nat.Prime 2712 = 24439 :=
  nth_of_cl (by decide +kernel : (24439, 2712) ∈ CL)
theorem prAt_3359 : Nat.nth Nat.Prime 3358 = 31181 :=
  nth_of_cl (by decide +kernel : (31181, 3358) ∈ CL)
theorem prAt_3433 : Nat.nth Nat.Prime 3432 = 32003 :=
  nth_of_cl (by decide +kernel : (32003, 3432) ∈ CL)
theorem prAt_3533 : Nat.nth Nat.Prime 3532 = 32969 :=
  nth_of_cl (by decide +kernel : (32969, 3532) ∈ CL)
theorem prAt_3727 : Nat.nth Nat.Prime 3726 = 34919 :=
  nth_of_cl (by decide +kernel : (34919, 3726) ∈ CL)
theorem prAt_3833 : Nat.nth Nat.Prime 3832 = 36083 :=
  nth_of_cl (by decide +kernel : (36083, 3832) ∈ CL)
theorem prAt_4051 : Nat.nth Nat.Prime 4050 = 38377 :=
  nth_of_cl (by decide +kernel : (38377, 4050) ∈ CL)
theorem prAt_4057 : Nat.nth Nat.Prime 4056 = 38459 :=
  nth_of_cl (by decide +kernel : (38459, 4056) ∈ CL)
theorem prAt_4261 : Nat.nth Nat.Prime 4260 = 40693 :=
  nth_of_cl (by decide +kernel : (40693, 4260) ∈ CL)
theorem prAt_4789 : Nat.nth Nat.Prime 4788 = 46307 :=
  nth_of_cl (by decide +kernel : (46307, 4788) ∈ CL)
theorem prAt_5743 : Nat.nth Nat.Prime 5742 = 56633 :=
  nth_of_cl (by decide +kernel : (56633, 5742) ∈ CL)
theorem prAt_7723 : Nat.nth Nat.Prime 7722 = 78721 :=
  nth_of_cl (by decide +kernel : (78721, 7722) ∈ CL)
theorem prAt_15401 : Nat.nth Nat.Prime 15400 = 168869 :=
  nth_of_cl (by decide +kernel : (168869, 15400) ∈ CL)

theorem isPrime_2 : Nat.Prime 2 :=
  (isPr_iff (by unfold LIM; norm_num : 2 < LIM)).mp (by decide +kernel)
theorem isPrime_3 : Nat.Prime 3 :=
  (isPr_iff (by unfold LIM; norm_num : 3 < LIM)).mp (by decide +kernel)
theorem isPrime_7 : Nat.Prime 7 :=
  (isPr_iff (by unfold LIM; norm_num : 7 < LIM)).mp (by decide +kernel)
theorem isPrime_11 : Nat.Prime 11 :=
  (isPr_iff (by unfold LIM; norm_num : 11 < LIM)).mp (by decide +kernel)
theorem isPrime_29 : Nat.Prime 29 :=
  (isPr_iff (by unfold LIM; norm_num : 29 < LIM)).mp (by decide +kernel)
theorem isPrime_43 : Nat.Prime 43 :=
  (isPr_iff (by unfold LIM; norm_num : 43 < LIM)).mp (by decide +kernel)
theorem isPrime_61 : Nat.Prime 61 :=
  (isPr_iff (by unfold LIM; norm_num : 61 < LIM)).mp (by decide +kernel)
theorem isPrime_97 : Nat.Prime 97 :=
  (isPr_iff (by unfold LIM; norm_num : 97 < LIM)).mp (by decide +kernel)
theorem isPrime_139 : Nat.Prime 139 :=
  (isPr_iff (by unfold LIM; norm_num : 139 < LIM)).mp (by decide +kernel)
theorem isPrime_149 : Nat.Prime 149 :=
  (isPr_iff (by unfold LIM; norm_num : 149 < LIM)).mp (by decide +kernel)
theorem isPrime_223 : Nat.Prime 223 :=
  (isPr_iff (by unfold LIM; norm_num : 223 < LIM)).mp (by decide +kernel)
theorem isPrime_283 : Nat.Prime 283 :=
  (isPr_iff (by unfold LIM; norm_num : 283 < LIM)).mp (by decide +kernel)
theorem isPrime_349 : Nat.Prime 349 :=
  (isPr_iff (by unfold LIM; norm_num : 349 < LIM)).mp (by decide +kernel)
theorem isPrime_373 : Nat.Prime 373 :=
  (isPr_iff (by unfold LIM; norm_num : 373 < LIM)).mp (by decide +kernel)
theorem isPrime_461 : Nat.Prime 461 :=
  (isPr_iff (by unfold LIM; norm_num : 461 < LIM)).mp (by decide +kernel)
theorem isPrime_491 : Nat.Prime 491 :=
  (isPr_iff (by unfold LIM; norm_num : 491 < LIM)).mp (by decide +kernel)
theorem isPrime_659 : Nat.Prime 659 :=
  (isPr_iff (by unfold LIM; norm_num : 659 < LIM)).mp (by decide +kernel)
theorem isPrime_727 : Nat.Prime 727 :=
  (isPr_iff (by unfold LIM; norm_num : 727 < LIM)).mp (by decide +kernel)
theorem isPrime_859 : Nat.Prime 859 :=
  (isPr_iff (by unfold LIM; norm_num : 859 < LIM)).mp (by decide +kernel)
theorem isPrime_907 : Nat.Prime 907 :=
  (isPr_iff (by unfold LIM; norm_num : 907 < LIM)).mp (by decide +kernel)
theorem isPrime_1019 : Nat.Prime 1019 :=
  (isPr_iff (by unfold LIM; norm_num : 1019 < LIM)).mp (by decide +kernel)
theorem isPrime_1087 : Nat.Prime 1087 :=
  (isPr_iff (by unfold LIM; norm_num : 1087 < LIM)).mp (by decide +kernel)
theorem isPrime_1187 : Nat.Prime 1187 :=
  (isPr_iff (by unfold LIM; norm_num : 1187 < LIM)).mp (by decide +kernel)
theorem isPrime_1471 : Nat.Prime 1471 :=
  (isPr_iff (by unfold LIM; norm_num : 1471 < LIM)).mp (by decide +kernel)
theorem isPrime_1543 : Nat.Prime 1543 :=
  (isPr_iff (by unfold LIM; norm_num : 1543 < LIM)).mp (by decide +kernel)
theorem isPrime_1621 : Nat.Prime 1621 :=
  (isPr_iff (by unfold LIM; norm_num : 1621 < LIM)).mp (by decide +kernel)
theorem isPrime_1721 : Nat.Prime 1721 :=
  (isPr_iff (by unfold LIM; norm_num : 1721 < LIM)).mp (by decide +kernel)
theorem isPrime_1753 : Nat.Prime 1753 :=
  (isPr_iff (by unfold LIM; norm_num : 1753 < LIM)).mp (by decide +kernel)
theorem isPrime_1783 : Nat.Prime 1783 :=
  (isPr_iff (by unfold LIM; norm_num : 1783 < LIM)).mp (by decide +kernel)
theorem isPrime_1933 : Nat.Prime 1933 :=
  (isPr_iff (by unfold LIM; norm_num : 1933 < LIM)).mp (by decide +kernel)
theorem isPrime_2003 : Nat.Prime 2003 :=
  (isPr_iff (by unfold LIM; norm_num : 2003 < LIM)).mp (by decide +kernel)
theorem isPrime_2837 : Nat.Prime 2837 :=
  (isPr_iff (by unfold LIM; norm_num : 2837 < LIM)).mp (by decide +kernel)
theorem isPrime_3371 : Nat.Prime 3371 :=
  (isPr_iff (by unfold LIM; norm_num : 3371 < LIM)).mp (by decide +kernel)
theorem isPrime_3583 : Nat.Prime 3583 :=
  (isPr_iff (by unfold LIM; norm_num : 3583 < LIM)).mp (by decide +kernel)
theorem isPrime_4723 : Nat.Prime 4723 :=
  (isPr_iff (by unfold LIM; norm_num : 4723 < LIM)).mp (by decide +kernel)
theorem isPrime_4909 : Nat.Prime 4909 :=
  (isPr_iff (by unfold LIM; norm_num : 4909 < LIM)).mp (by decide +kernel)
theorem isPrime_4951 : Nat.Prime 4951 :=
  (isPr_iff (by unfold LIM; norm_num : 4951 < LIM)).mp (by decide +kernel)
theorem isPrime_5419 : Nat.Prime 5419 :=
  (isPr_iff (by unfold LIM; norm_num : 5419 < LIM)).mp (by decide +kernel)
theorem isPrime_5501 : Nat.Prime 5501 :=
  (isPr_iff (by unfold LIM; norm_num : 5501 < LIM)).mp (by decide +kernel)
theorem isPrime_5527 : Nat.Prime 5527 :=
  (isPr_iff (by unfold LIM; norm_num : 5527 < LIM)).mp (by decide +kernel)
theorem isPrime_6199 : Nat.Prime 6199 :=
  (isPr_iff (by unfold LIM; norm_num : 6199 < LIM)).mp (by decide +kernel)
theorem isPrime_6571 : Nat.Prime 6571 :=
  (isPr_iff (by unfold LIM; norm_num : 6571 < LIM)).mp (by decide +kernel)
theorem isPrime_6679 : Nat.Prime 6679 :=
  (isPr_iff (by unfold LIM; norm_num : 6679 < LIM)).mp (by decide +kernel)
theorem isPrime_13217 : Nat.Prime 13217 :=
  (isPr_iff (by unfold LIM; norm_num : 13217 < LIM)).mp (by decide +kernel)
theorem isPrime_13451 : Nat.Prime 13451 :=
  (isPr_iff (by unfold LIM; norm_num : 13451 < LIM)).mp (by decide +kernel)
theorem isPrime_13613 : Nat.Prime 13613 :=
  (isPr_iff (by unfold LIM; norm_num : 13613 < LIM)).mp (by decide +kernel)
theorem isPrime_17539 : Nat.Prime 17539 :=
  (isPr_iff (by unfold LIM; norm_num : 17539 < LIM)).mp (by decide +kernel)
theorem isPrime_18133 : Nat.Prime 18133 :=
  (isPr_iff (by unfold LIM; norm_num : 18133 < LIM)).mp (by decide +kernel)
theorem isPrime_20029 : Nat.Prime 20029 :=
  (isPr_iff (by unfold LIM; norm_num : 20029 < LIM)).mp (by decide +kernel)
theorem isPrime_21727 : Nat.Prime 21727 :=
  (isPr_iff (by unfold LIM; norm_num : 21727 < LIM)).mp (by decide +kernel)
theorem isPrime_27823 : Nat.Prime 27823 :=
  (isPr_iff (by unfold LIM; norm_num : 27823 < LIM)).mp (by decide +kernel)
theorem isPrime_28571 : Nat.Prime 28571 :=
  (isPr_iff (by unfold LIM; norm_num : 28571 < LIM)).mp (by decide +kernel)
theorem isPrime_29437 : Nat.Prime 29437 :=
  (isPr_iff (by unfold LIM; norm_num : 29437 < LIM)).mp (by decide +kernel)
theorem isPrime_31193 : Nat.Prime 31193 :=
  (isPr_iff (by unfold LIM; norm_num : 31193 < LIM)).mp (by decide +kernel)
theorem isPrime_32251 : Nat.Prime 32251 :=
  (isPr_iff (by unfold LIM; norm_num : 32251 < LIM)).mp (by decide +kernel)
theorem isPrime_34327 : Nat.Prime 34327 :=
  (isPr_iff (by unfold LIM; norm_num : 34327 < LIM)).mp (by decide +kernel)
theorem isPrime_34403 : Nat.Prime 34403 :=
  (isPr_iff (by unfold LIM; norm_num : 34403 < LIM)).mp (by decide +kernel)
theorem isPrime_36433 : Nat.Prime 36433 :=
  (isPr_iff (by unfold LIM; norm_num : 36433 < LIM)).mp (by decide +kernel)
theorem isPrime_41519 : Nat.Prime 41519 :=
  (isPr_iff (by unfold LIM; norm_num : 41519 < LIM)).mp (by decide +kernel)
theorem isPrime_50891 : Nat.Prime 50891 :=
  (isPr_iff (by unfold LIM; norm_num : 50891 < LIM)).mp (by decide +kernel)
theorem isPrime_70999 : Nat.Prime 70999 :=
  (isPr_iff (by unfold LIM; norm_num : 70999 < LIM)).mp (by decide +kernel)
theorem isPrime_153469 : Nat.Prime 153469 :=
  (isPr_iff (by unfold LIM; norm_num : 153469 < LIM)).mp (by decide +kernel)

open OMA.S_oeis_a238878

theorem P_of {n k pk pkn ppk ppkn ek ekn : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hpk : pr k = pk) (hpkn : pr (k * n) = pkn)
    (hppk : pr pk = ppk) (hppkn : pr pkn = ppkn)
    (hek : ppk - pk + 1 = ek) (hekn : ppkn - pkn + 1 = ekn)
    (hpek : ek.Prime) (hpekn : ekn.Prime) : P n k := by
  refine ⟨hk0, hkn, ?_, ?_⟩
  · rw [hpk, hppk, hek]; exact hpek
  · rw [hpkn, hppkn, hekn]; exact hpekn

theorem a_pos_of_P {n k : ℕ} (h : P n k) : 0 < a n := by
  unfold a
  have hfin : {t : ℕ | P n t}.Finite :=
    (Set.finite_Icc 1 n).subset (fun x hx => Set.mem_Icc.mpr ⟨hx.1, hx.2.1⟩)
  exact Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem h hfin)

theorem a_ne_one_of_two {n k1 k2 : ℕ} (hne : k1 ≠ k2) (h1 : P n k1) (h2 : P n k2) : a n ≠ 1 := by
  unfold a
  have hsub : ({k1, k2} : Set ℕ) ⊆ {t | P n t} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hfin : {t : ℕ | P n t}.Finite :=
    (Set.finite_Icc 1 n).subset (fun x hx => Set.mem_Icc.mpr ⟨hx.1, hx.2.1⟩)
  have hc : ({k1, k2} : Set ℕ).ncard = 2 := Set.ncard_pair hne
  have : 2 ≤ Set.ncard {t : ℕ | P n t} :=
    hc ▸ Set.ncard_le_ncard hsub hfin
  omega

theorem sol_1 : (0 < a 1) ∧ (a 1 = 1 → 1 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have hP := (P_of (n := 1) (k := 1) (pk := 2) (pkn := 2) (ppk := 3) (ppkn := 3) (ek := 2) (ekn := 2)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_1)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_2)
      (by norm_num) (by norm_num) isPrime_2 isPrime_2)
  refine ⟨a_pos_of_P hP, fun h => ?_⟩
  decide

theorem sol_2 : (0 < a 2) ∧ (a 2 = 1 → 2 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 2) (k := 1) (pk := 2) (pkn := 3) (ppk := 3) (ppkn := 5) (ek := 2) (ekn := 3)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_2)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_3)
      (by norm_num) (by norm_num) isPrime_2 isPrime_3)
  have h2 := (P_of (n := 2) (k := 2) (pk := 3) (pkn := 7) (ppk := 5) (ppkn := 17) (ek := 3) (ekn := 11)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_4)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_7)
      (by norm_num) (by norm_num) isPrime_3 isPrime_11)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_3 : (0 < a 3) ∧ (a 3 = 1 → 3 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 3) (k := 1) (pk := 2) (pkn := 5) (ppk := 3) (ppkn := 11) (ek := 2) (ekn := 7)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_3)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_5)
      (by norm_num) (by norm_num) isPrime_2 isPrime_7)
  have h2 := (P_of (n := 3) (k := 2) (pk := 3) (pkn := 13) (ppk := 5) (ppkn := 41) (ek := 3) (ekn := 29)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_6)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_13)
      (by norm_num) (by norm_num) isPrime_3 isPrime_29)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_4 : (0 < a 4) ∧ (a 4 = 1 → 4 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have hP := (P_of (n := 4) (k := 1) (pk := 2) (pkn := 7) (ppk := 3) (ppkn := 17) (ek := 2) (ekn := 11)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_4)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_7)
      (by norm_num) (by norm_num) isPrime_2 isPrime_11)
  refine ⟨a_pos_of_P hP, fun h => ?_⟩
  decide

theorem sol_5 : (0 < a 5) ∧ (a 5 = 1 → 5 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have hP := (P_of (n := 5) (k := 4) (pk := 7) (pkn := 71) (ppk := 17) (ppkn := 353) (ek := 11) (ekn := 283)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_20)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_71)
      (by norm_num) (by norm_num) isPrime_11 isPrime_283)
  refine ⟨a_pos_of_P hP, fun h => ?_⟩
  decide

theorem sol_6 : (0 < a 6) ∧ (a 6 = 1 → 6 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 6) (k := 1) (pk := 2) (pkn := 13) (ppk := 3) (ppkn := 41) (ek := 2) (ekn := 29)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_6)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_13)
      (by norm_num) (by norm_num) isPrime_2 isPrime_29)
  have h2 := (P_of (n := 6) (k := 3) (pk := 5) (pkn := 61) (ppk := 11) (ppkn := 283) (ek := 7) (ekn := 223)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_18)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_61)
      (by norm_num) (by norm_num) isPrime_7 isPrime_223)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 3) h1 h2)⟩

theorem sol_7 : (0 < a 7) ∧ (a 7 = 1 → 7 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 7) (k := 1) (pk := 2) (pkn := 17) (ppk := 3) (ppkn := 59) (ek := 2) (ekn := 43)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_7)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_17)
      (by norm_num) (by norm_num) isPrime_2 isPrime_43)
  have h2 := (P_of (n := 7) (k := 2) (pk := 3) (pkn := 43) (ppk := 5) (ppkn := 191) (ek := 3) (ekn := 149)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_14)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_43)
      (by norm_num) (by norm_num) isPrime_3 isPrime_149)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_8 : (0 < a 8) ∧ (a 8 = 1 → 8 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 8) (k := 3) (pk := 5) (pkn := 89) (ppk := 11) (ppkn := 461) (ek := 7) (ekn := 373)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_24)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_89)
      (by norm_num) (by norm_num) isPrime_7 isPrime_373)
  have h2 := (P_of (n := 8) (k := 6) (pk := 13) (pkn := 223) (ppk := 41) (ppkn := 1409) (ek := 29) (ekn := 1187)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_6) (by unfold pr; exact prAt_48)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_223)
      (by norm_num) (by norm_num) isPrime_29 isPrime_1187)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 3 ≠ 6) h1 h2)⟩

theorem sol_9 : (0 < a 9) ∧ (a 9 = 1 → 9 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 9) (k := 1) (pk := 2) (pkn := 23) (ppk := 3) (ppkn := 83) (ek := 2) (ekn := 61)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_9)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_23)
      (by norm_num) (by norm_num) isPrime_2 isPrime_61)
  have h2 := (P_of (n := 9) (k := 2) (pk := 3) (pkn := 61) (ppk := 5) (ppkn := 283) (ek := 3) (ekn := 223)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_18)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_61)
      (by norm_num) (by norm_num) isPrime_3 isPrime_223)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_10 : (0 < a 10) ∧ (a 10 = 1 → 10 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 10) (k := 2) (pk := 3) (pkn := 71) (ppk := 5) (ppkn := 353) (ek := 3) (ekn := 283)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_20)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_71)
      (by norm_num) (by norm_num) isPrime_3 isPrime_283)
  have h2 := (P_of (n := 10) (k := 4) (pk := 7) (pkn := 173) (ppk := 17) (ppkn := 1031) (ek := 11) (ekn := 859)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_40)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_173)
      (by norm_num) (by norm_num) isPrime_11 isPrime_859)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 4) h1 h2)⟩

theorem sol_11 : (0 < a 11) ∧ (a 11 = 1 → 11 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 11) (k := 1) (pk := 2) (pkn := 31) (ppk := 3) (ppkn := 127) (ek := 2) (ekn := 97)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_11)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_31)
      (by norm_num) (by norm_num) isPrime_2 isPrime_97)
  have h2 := (P_of (n := 11) (k := 6) (pk := 13) (pkn := 317) (ppk := 41) (ppkn := 2099) (ek := 29) (ekn := 1783)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_6) (by unfold pr; exact prAt_66)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_317)
      (by norm_num) (by norm_num) isPrime_29 isPrime_1783)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 6) h1 h2)⟩

theorem sol_12 : (0 < a 12) ∧ (a 12 = 1 → 12 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 12) (k := 2) (pk := 3) (pkn := 89) (ppk := 5) (ppkn := 461) (ek := 3) (ekn := 373)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_24)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_89)
      (by norm_num) (by norm_num) isPrime_3 isPrime_373)
  have h2 := (P_of (n := 12) (k := 3) (pk := 5) (pkn := 151) (ppk := 11) (ppkn := 877) (ek := 7) (ekn := 727)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_36)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_151)
      (by norm_num) (by norm_num) isPrime_7 isPrime_727)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 3) h1 h2)⟩

theorem sol_13 : (0 < a 13) ∧ (a 13 = 1 → 13 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 13) (k := 1) (pk := 2) (pkn := 41) (ppk := 3) (ppkn := 179) (ek := 2) (ekn := 139)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_13)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_41)
      (by norm_num) (by norm_num) isPrime_2 isPrime_139)
  have h2 := (P_of (n := 13) (k := 11) (pk := 31) (pkn := 823) (ppk := 127) (ppkn := 6323) (ek := 97) (ekn := 5501)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_11) (by unfold pr; exact prAt_143)
      (by unfold pr; exact prAt_31) (by unfold pr; exact prAt_823)
      (by norm_num) (by norm_num) isPrime_97 isPrime_5501)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 11) h1 h2)⟩

theorem sol_14 : (0 < a 14) ∧ (a 14 = 1 → 14 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 14) (k := 1) (pk := 2) (pkn := 43) (ppk := 3) (ppkn := 191) (ek := 2) (ekn := 149)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_14)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_43)
      (by norm_num) (by norm_num) isPrime_2 isPrime_149)
  have h2 := (P_of (n := 14) (k := 3) (pk := 5) (pkn := 181) (ppk := 11) (ppkn := 1087) (ek := 7) (ekn := 907)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_42)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_181)
      (by norm_num) (by norm_num) isPrime_7 isPrime_907)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 3) h1 h2)⟩

theorem sol_15 : (0 < a 15) ∧ (a 15 = 1 → 15 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 15) (k := 4) (pk := 7) (pkn := 281) (ppk := 17) (ppkn := 1823) (ek := 11) (ekn := 1543)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_60)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_281)
      (by norm_num) (by norm_num) isPrime_11 isPrime_1543)
  have h2 := (P_of (n := 15) (k := 6) (pk := 13) (pkn := 463) (ppk := 41) (ppkn := 3299) (ek := 29) (ekn := 2837)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_6) (by unfold pr; exact prAt_90)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_463)
      (by norm_num) (by norm_num) isPrime_29 isPrime_2837)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 4 ≠ 6) h1 h2)⟩

theorem sol_16 : (0 < a 16) ∧ (a 16 = 1 → 16 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 16) (k := 3) (pk := 5) (pkn := 223) (ppk := 11) (ppkn := 1409) (ek := 7) (ekn := 1187)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_48)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_223)
      (by norm_num) (by norm_num) isPrime_7 isPrime_1187)
  have h2 := (P_of (n := 16) (k := 4) (pk := 7) (pkn := 311) (ppk := 17) (ppkn := 2063) (ek := 11) (ekn := 1753)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_64)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_311)
      (by norm_num) (by norm_num) isPrime_11 isPrime_1753)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 3 ≠ 4) h1 h2)⟩

theorem sol_17 : (0 < a 17) ∧ (a 17 = 1 → 17 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 17) (k := 2) (pk := 3) (pkn := 139) (ppk := 5) (ppkn := 797) (ek := 3) (ekn := 659)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_34)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_139)
      (by norm_num) (by norm_num) isPrime_3 isPrime_659)
  have h2 := (P_of (n := 17) (k := 4) (pk := 7) (pkn := 337) (ppk := 17) (ppkn := 2269) (ek := 11) (ekn := 1933)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_68)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_337)
      (by norm_num) (by norm_num) isPrime_11 isPrime_1933)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 4) h1 h2)⟩

theorem sol_18 : (0 < a 18) ∧ (a 18 = 1 → 18 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 18) (k := 1) (pk := 2) (pkn := 61) (ppk := 3) (ppkn := 283) (ek := 2) (ekn := 223)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_18)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_61)
      (by norm_num) (by norm_num) isPrime_2 isPrime_223)
  have h2 := (P_of (n := 18) (k := 2) (pk := 3) (pkn := 151) (ppk := 5) (ppkn := 877) (ek := 3) (ekn := 727)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_36)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_151)
      (by norm_num) (by norm_num) isPrime_3 isPrime_727)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_19 : (0 < a 19) ∧ (a 19 = 1 → 19 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have hP := (P_of (n := 19) (k := 7) (pk := 17) (pkn := 751) (ppk := 59) (ppkn := 5701) (ek := 43) (ekn := 4951)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_133)
      (by unfold pr; exact prAt_17) (by unfold pr; exact prAt_751)
      (by norm_num) (by norm_num) isPrime_43 isPrime_4951)
  refine ⟨a_pos_of_P hP, fun h => ?_⟩
  decide

theorem sol_20 : (0 < a 20) ∧ (a 20 = 1 → 20 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 20) (k := 1) (pk := 2) (pkn := 71) (ppk := 3) (ppkn := 353) (ek := 2) (ekn := 283)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_20)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_71)
      (by norm_num) (by norm_num) isPrime_2 isPrime_283)
  have h2 := (P_of (n := 20) (k := 2) (pk := 3) (pkn := 173) (ppk := 5) (ppkn := 1031) (ek := 3) (ekn := 859)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_40)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_173)
      (by norm_num) (by norm_num) isPrime_3 isPrime_859)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_21 : (0 < a 21) ∧ (a 21 = 1 → 21 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 21) (k := 2) (pk := 3) (pkn := 181) (ppk := 5) (ppkn := 1087) (ek := 3) (ekn := 907)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_42)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_181)
      (by norm_num) (by norm_num) isPrime_3 isPrime_907)
  have h2 := (P_of (n := 21) (k := 3) (pk := 5) (pkn := 307) (ppk := 11) (ppkn := 2027) (ek := 7) (ekn := 1721)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_63)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_307)
      (by norm_num) (by norm_num) isPrime_7 isPrime_1721)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 3) h1 h2)⟩

theorem sol_22 : (0 < a 22) ∧ (a 22 = 1 → 22 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 22) (k := 3) (pk := 5) (pkn := 317) (ppk := 11) (ppkn := 2099) (ek := 7) (ekn := 1783)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_66)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_317)
      (by norm_num) (by norm_num) isPrime_7 isPrime_1783)
  have h2 := (P_of (n := 22) (k := 6) (pk := 13) (pkn := 743) (ppk := 41) (ppkn := 5651) (ek := 29) (ekn := 4909)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_6) (by unfold pr; exact prAt_132)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_743)
      (by norm_num) (by norm_num) isPrime_29 isPrime_4909)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 3 ≠ 6) h1 h2)⟩

theorem sol_23 : (0 < a 23) ∧ (a 23 = 1 → 23 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 23) (k := 1) (pk := 2) (pkn := 83) (ppk := 3) (ppkn := 431) (ek := 2) (ekn := 349)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_23)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_83)
      (by norm_num) (by norm_num) isPrime_2 isPrime_349)
  have h2 := (P_of (n := 23) (k := 2) (pk := 3) (pkn := 199) (ppk := 5) (ppkn := 1217) (ek := 3) (ekn := 1019)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_46)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_199)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1019)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_24 : (0 < a 24) ∧ (a 24 = 1 → 24 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 24) (k := 1) (pk := 2) (pkn := 89) (ppk := 3) (ppkn := 461) (ek := 2) (ekn := 373)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_24)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_89)
      (by norm_num) (by norm_num) isPrime_2 isPrime_373)
  have h2 := (P_of (n := 24) (k := 2) (pk := 3) (pkn := 223) (ppk := 5) (ppkn := 1409) (ek := 3) (ekn := 1187)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_48)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_223)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1187)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_25 : (0 < a 25) ∧ (a 25 = 1 → 25 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 25) (k := 4) (pk := 7) (pkn := 541) (ppk := 17) (ppkn := 3911) (ek := 11) (ekn := 3371)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_100)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_541)
      (by norm_num) (by norm_num) isPrime_11 isPrime_3371)
  have h2 := (P_of (n := 25) (k := 11) (pk := 31) (pkn := 1777) (ppk := 127) (ppkn := 15227) (ek := 97) (ekn := 13451)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_11) (by unfold pr; exact prAt_275)
      (by unfold pr; exact prAt_31) (by unfold pr; exact prAt_1777)
      (by norm_num) (by norm_num) isPrime_97 isPrime_13451)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 4 ≠ 11) h1 h2)⟩

theorem sol_26 : (0 < a 26) ∧ (a 26 = 1 → 26 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 26) (k := 6) (pk := 13) (pkn := 911) (ppk := 41) (ppkn := 7109) (ek := 29) (ekn := 6199)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_6) (by unfold pr; exact prAt_156)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_911)
      (by norm_num) (by norm_num) isPrime_29 isPrime_6199)
  have h2 := (P_of (n := 26) (k := 20) (pk := 71) (pkn := 3727) (ppk := 353) (ppkn := 34919) (ek := 283) (ekn := 31193)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_20) (by unfold pr; exact prAt_520)
      (by unfold pr; exact prAt_71) (by unfold pr; exact prAt_3727)
      (by norm_num) (by norm_num) isPrime_283 isPrime_31193)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 6 ≠ 20) h1 h2)⟩

theorem sol_27 : (0 < a 27) ∧ (a 27 = 1 → 27 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 27) (k := 1) (pk := 2) (pkn := 103) (ppk := 3) (ppkn := 563) (ek := 2) (ekn := 461)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_27)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_103)
      (by norm_num) (by norm_num) isPrime_2 isPrime_461)
  have h2 := (P_of (n := 27) (k := 6) (pk := 13) (pkn := 953) (ppk := 41) (ppkn := 7523) (ek := 29) (ekn := 6571)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_6) (by unfold pr; exact prAt_162)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_953)
      (by norm_num) (by norm_num) isPrime_29 isPrime_6571)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 6) h1 h2)⟩

theorem sol_28 : (0 < a 28) ∧ (a 28 = 1 → 28 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 28) (k := 20) (pk := 71) (pkn := 4057) (ppk := 353) (ppkn := 38459) (ek := 283) (ekn := 34403)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_20) (by unfold pr; exact prAt_560)
      (by unfold pr; exact prAt_71) (by unfold pr; exact prAt_4057)
      (by norm_num) (by norm_num) isPrime_283 isPrime_34403)
  have h2 := (P_of (n := 28) (k := 23) (pk := 83) (pkn := 4789) (ppk := 431) (ppkn := 46307) (ek := 349) (ekn := 41519)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_23) (by unfold pr; exact prAt_644)
      (by unfold pr; exact prAt_83) (by unfold pr; exact prAt_4789)
      (by norm_num) (by norm_num) isPrime_349 isPrime_41519)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 20 ≠ 23) h1 h2)⟩

theorem sol_29 : (0 < a 29) ∧ (a 29 = 1 → 29 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 29) (k := 1) (pk := 2) (pkn := 109) (ppk := 3) (ppkn := 599) (ek := 2) (ekn := 491)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_29)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_109)
      (by norm_num) (by norm_num) isPrime_2 isPrime_491)
  have h2 := (P_of (n := 29) (k := 2) (pk := 3) (pkn := 271) (ppk := 5) (ppkn := 1741) (ek := 3) (ekn := 1471)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_58)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_271)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1471)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_30 : (0 < a 30) ∧ (a 30 = 1 → 30 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 30) (k := 2) (pk := 3) (pkn := 281) (ppk := 5) (ppkn := 1823) (ek := 3) (ekn := 1543)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_60)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_281)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1543)
  have h2 := (P_of (n := 30) (k := 3) (pk := 5) (pkn := 463) (ppk := 11) (ppkn := 3299) (ek := 7) (ekn := 2837)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_90)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_463)
      (by norm_num) (by norm_num) isPrime_7 isPrime_2837)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 3) h1 h2)⟩

theorem sol_31 : (0 < a 31) ∧ (a 31 = 1 → 31 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 31) (k := 2) (pk := 3) (pkn := 293) (ppk := 5) (ppkn := 1913) (ek := 3) (ekn := 1621)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_62)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_293)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1621)
  have h2 := (P_of (n := 31) (k := 9) (pk := 23) (pkn := 1801) (ppk := 83) (ppkn := 15413) (ek := 61) (ekn := 13613)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_9) (by unfold pr; exact prAt_279)
      (by unfold pr; exact prAt_23) (by unfold pr; exact prAt_1801)
      (by norm_num) (by norm_num) isPrime_61 isPrime_13613)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 9) h1 h2)⟩

theorem sol_32 : (0 < a 32) ∧ (a 32 = 1 → 32 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 32) (k := 2) (pk := 3) (pkn := 311) (ppk := 5) (ppkn := 2063) (ek := 3) (ekn := 1753)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_64)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_311)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1753)
  have h2 := (P_of (n := 32) (k := 4) (pk := 7) (pkn := 719) (ppk := 17) (ppkn := 5441) (ek := 11) (ekn := 4723)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_128)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_719)
      (by norm_num) (by norm_num) isPrime_11 isPrime_4723)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 4) h1 h2)⟩

theorem sol_33 : (0 < a 33) ∧ (a 33 = 1 → 33 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 33) (k := 2) (pk := 3) (pkn := 317) (ppk := 5) (ppkn := 2099) (ek := 3) (ekn := 1783)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_66)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_317)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1783)
  have h2 := (P_of (n := 33) (k := 4) (pk := 7) (pkn := 743) (ppk := 17) (ppkn := 5651) (ek := 11) (ekn := 4909)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_132)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_743)
      (by norm_num) (by norm_num) isPrime_11 isPrime_4909)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 4) h1 h2)⟩

theorem sol_34 : (0 < a 34) ∧ (a 34 = 1 → 34 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 34) (k := 1) (pk := 2) (pkn := 139) (ppk := 3) (ppkn := 797) (ek := 2) (ekn := 659)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_34)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_139)
      (by norm_num) (by norm_num) isPrime_2 isPrime_659)
  have h2 := (P_of (n := 34) (k := 2) (pk := 3) (pkn := 337) (ppk := 5) (ppkn := 2269) (ek := 3) (ekn := 1933)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_68)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_337)
      (by norm_num) (by norm_num) isPrime_3 isPrime_1933)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 2) h1 h2)⟩

theorem sol_35 : (0 < a 35) ∧ (a 35 = 1 → 35 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 35) (k := 2) (pk := 3) (pkn := 349) (ppk := 5) (ppkn := 2351) (ek := 3) (ekn := 2003)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_70)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_349)
      (by norm_num) (by norm_num) isPrime_3 isPrime_2003)
  have h2 := (P_of (n := 35) (k := 3) (pk := 5) (pkn := 571) (ppk := 11) (ppkn := 4153) (ek := 7) (ekn := 3583)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_105)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_571)
      (by norm_num) (by norm_num) isPrime_7 isPrime_3583)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 3) h1 h2)⟩

theorem sol_36 : (0 < a 36) ∧ (a 36 = 1 → 36 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 36) (k := 1) (pk := 2) (pkn := 151) (ppk := 3) (ppkn := 877) (ek := 2) (ekn := 727)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_36)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_151)
      (by norm_num) (by norm_num) isPrime_2 isPrime_727)
  have h2 := (P_of (n := 36) (k := 4) (pk := 7) (pkn := 827) (ppk := 17) (ppkn := 6353) (ek := 11) (ekn := 5527)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_144)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_827)
      (by norm_num) (by norm_num) isPrime_11 isPrime_5527)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 4) h1 h2)⟩

theorem sol_37 : (0 < a 37) ∧ (a 37 = 1 → 37 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 37) (k := 9) (pk := 23) (pkn := 2239) (ppk := 83) (ppkn := 19777) (ek := 61) (ekn := 17539)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_9) (by unfold pr; exact prAt_333)
      (by unfold pr; exact prAt_23) (by unfold pr; exact prAt_2239)
      (by norm_num) (by norm_num) isPrime_61 isPrime_17539)
  have h2 := (P_of (n := 37) (k := 13) (pk := 41) (pkn := 3433) (ppk := 179) (ppkn := 32003) (ek := 139) (ekn := 28571)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_481)
      (by unfold pr; exact prAt_41) (by unfold pr; exact prAt_3433)
      (by norm_num) (by norm_num) isPrime_139 isPrime_28571)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 9 ≠ 13) h1 h2)⟩

theorem sol_38 : (0 < a 38) ∧ (a 38 = 1 → 38 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 38) (k := 13) (pk := 41) (pkn := 3533) (ppk := 179) (ppkn := 32969) (ek := 139) (ekn := 29437)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_494)
      (by unfold pr; exact prAt_41) (by unfold pr; exact prAt_3533)
      (by norm_num) (by norm_num) isPrime_139 isPrime_29437)
  have h2 := (P_of (n := 38) (k := 14) (pk := 43) (pkn := 3833) (ppk := 191) (ppkn := 36083) (ek := 149) (ekn := 32251)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_14) (by unfold pr; exact prAt_532)
      (by unfold pr; exact prAt_43) (by unfold pr; exact prAt_3833)
      (by norm_num) (by norm_num) isPrime_149 isPrime_32251)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 13 ≠ 14) h1 h2)⟩

theorem sol_39 : (0 < a 39) ∧ (a 39 = 1 → 39 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 39) (k := 4) (pk := 7) (pkn := 911) (ppk := 17) (ppkn := 7109) (ek := 11) (ekn := 6199)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_156)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_911)
      (by norm_num) (by norm_num) isPrime_11 isPrime_6199)
  have h2 := (P_of (n := 39) (k := 7) (pk := 17) (pkn := 1753) (ppk := 59) (ppkn := 14969) (ek := 43) (ekn := 13217)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_273)
      (by unfold pr; exact prAt_17) (by unfold pr; exact prAt_1753)
      (by norm_num) (by norm_num) isPrime_43 isPrime_13217)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 4 ≠ 7) h1 h2)⟩

theorem sol_40 : (0 < a 40) ∧ (a 40 = 1 → 40 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 40) (k := 1) (pk := 2) (pkn := 173) (ppk := 3) (ppkn := 1031) (ek := 2) (ekn := 859)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_40)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_173)
      (by norm_num) (by norm_num) isPrime_2 isPrime_859)
  have h2 := (P_of (n := 40) (k := 13) (pk := 41) (pkn := 3727) (ppk := 179) (ppkn := 34919) (ek := 139) (ekn := 31193)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_520)
      (by unfold pr; exact prAt_41) (by unfold pr; exact prAt_3727)
      (by norm_num) (by norm_num) isPrime_139 isPrime_31193)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 13) h1 h2)⟩

theorem sol_41 : (0 < a 41) ∧ (a 41 = 1 → 41 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 41) (k := 4) (pk := 7) (pkn := 971) (ppk := 17) (ppkn := 7649) (ek := 11) (ekn := 6679)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_4) (by unfold pr; exact prAt_164)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_971)
      (by norm_num) (by norm_num) isPrime_11 isPrime_6679)
  have h2 := (P_of (n := 41) (k := 9) (pk := 23) (pkn := 2521) (ppk := 83) (ppkn := 22549) (ek := 61) (ekn := 20029)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_9) (by unfold pr; exact prAt_369)
      (by unfold pr; exact prAt_23) (by unfold pr; exact prAt_2521)
      (by norm_num) (by norm_num) isPrime_61 isPrime_20029)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 4 ≠ 9) h1 h2)⟩

theorem sol_42 : (0 < a 42) ∧ (a 42 = 1 → 42 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 42) (k := 1) (pk := 2) (pkn := 181) (ppk := 3) (ppkn := 1087) (ek := 2) (ekn := 907)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_42)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_181)
      (by norm_num) (by norm_num) isPrime_2 isPrime_907)
  have h2 := (P_of (n := 42) (k := 18) (pk := 61) (pkn := 5743) (ppk := 283) (ppkn := 56633) (ek := 223) (ekn := 50891)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_18) (by unfold pr; exact prAt_756)
      (by unfold pr; exact prAt_61) (by unfold pr; exact prAt_5743)
      (by norm_num) (by norm_num) isPrime_223 isPrime_50891)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 18) h1 h2)⟩

theorem sol_43 : (0 < a 43) ∧ (a 43 = 1 → 43 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 43) (k := 11) (pk := 31) (pkn := 3359) (ppk := 127) (ppkn := 31181) (ek := 97) (ekn := 27823)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_11) (by unfold pr; exact prAt_473)
      (by unfold pr; exact prAt_31) (by unfold pr; exact prAt_3359)
      (by norm_num) (by norm_num) isPrime_97 isPrime_27823)
  have h2 := (P_of (n := 43) (k := 13) (pk := 41) (pkn := 4051) (ppk := 179) (ppkn := 38377) (ek := 139) (ekn := 34327)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_559)
      (by unfold pr; exact prAt_41) (by unfold pr; exact prAt_4051)
      (by norm_num) (by norm_num) isPrime_139 isPrime_34327)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 11 ≠ 13) h1 h2)⟩

theorem sol_44 : (0 < a 44) ∧ (a 44 = 1 → 44 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 44) (k := 3) (pk := 5) (pkn := 743) (ppk := 11) (ppkn := 5651) (ek := 7) (ekn := 4909)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_132)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_743)
      (by norm_num) (by norm_num) isPrime_7 isPrime_4909)
  have h2 := (P_of (n := 44) (k := 9) (pk := 23) (pkn := 2713) (ppk := 83) (ppkn := 24439) (ek := 61) (ekn := 21727)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_9) (by unfold pr; exact prAt_396)
      (by unfold pr; exact prAt_23) (by unfold pr; exact prAt_2713)
      (by norm_num) (by norm_num) isPrime_61 isPrime_21727)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 3 ≠ 9) h1 h2)⟩

theorem sol_45 : (0 < a 45) ∧ (a 45 = 1 → 45 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 45) (k := 2) (pk := 3) (pkn := 463) (ppk := 5) (ppkn := 3299) (ek := 3) (ekn := 2837)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_90)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_463)
      (by norm_num) (by norm_num) isPrime_3 isPrime_2837)
  have h2 := (P_of (n := 45) (k := 13) (pk := 41) (pkn := 4261) (ppk := 179) (ppkn := 40693) (ek := 139) (ekn := 36433)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_13) (by unfold pr; exact prAt_585)
      (by unfold pr; exact prAt_41) (by unfold pr; exact prAt_4261)
      (by norm_num) (by norm_num) isPrime_139 isPrime_36433)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 13) h1 h2)⟩

theorem sol_46 : (0 < a 46) ∧ (a 46 = 1 → 46 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 46) (k := 1) (pk := 2) (pkn := 199) (ppk := 3) (ppkn := 1217) (ek := 2) (ekn := 1019)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_46)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_199)
      (by norm_num) (by norm_num) isPrime_2 isPrime_1019)
  have h2 := (P_of (n := 46) (k := 14) (pk := 43) (pkn := 4789) (ppk := 191) (ppkn := 46307) (ek := 149) (ekn := 41519)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_14) (by unfold pr; exact prAt_644)
      (by unfold pr; exact prAt_43) (by unfold pr; exact prAt_4789)
      (by norm_num) (by norm_num) isPrime_149 isPrime_41519)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 14) h1 h2)⟩

theorem sol_47 : (0 < a 47) ∧ (a 47 = 1 → 47 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 47) (k := 1) (pk := 2) (pkn := 211) (ppk := 3) (ppkn := 1297) (ek := 2) (ekn := 1087)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_47)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_211)
      (by norm_num) (by norm_num) isPrime_2 isPrime_1087)
  have h2 := (P_of (n := 47) (k := 3) (pk := 5) (pkn := 811) (ppk := 11) (ppkn := 6229) (ek := 7) (ekn := 5419)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_141)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_811)
      (by norm_num) (by norm_num) isPrime_7 isPrime_5419)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 3) h1 h2)⟩

theorem sol_48 : (0 < a 48) ∧ (a 48 = 1 → 48 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 48) (k := 1) (pk := 2) (pkn := 223) (ppk := 3) (ppkn := 1409) (ek := 2) (ekn := 1187)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_1) (by unfold pr; exact prAt_48)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_223)
      (by norm_num) (by norm_num) isPrime_2 isPrime_1187)
  have h2 := (P_of (n := 48) (k := 3) (pk := 5) (pkn := 827) (ppk := 11) (ppkn := 6353) (ek := 7) (ekn := 5527)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_144)
      (by unfold pr; exact prAt_5) (by unfold pr; exact prAt_827)
      (by norm_num) (by norm_num) isPrime_7 isPrime_5527)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 1 ≠ 3) h1 h2)⟩

theorem sol_49 : (0 < a 49) ∧ (a 49 = 1 → 49 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 49) (k := 7) (pk := 17) (pkn := 2309) (ppk := 59) (ppkn := 20441) (ek := 43) (ekn := 18133)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_7) (by unfold pr; exact prAt_343)
      (by unfold pr; exact prAt_17) (by unfold pr; exact prAt_2309)
      (by norm_num) (by norm_num) isPrime_43 isPrime_18133)
  have h2 := (P_of (n := 49) (k := 20) (pk := 71) (pkn := 7723) (ppk := 353) (ppkn := 78721) (ek := 283) (ekn := 70999)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_20) (by unfold pr; exact prAt_980)
      (by unfold pr; exact prAt_71) (by unfold pr; exact prAt_7723)
      (by norm_num) (by norm_num) isPrime_283 isPrime_70999)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 7 ≠ 20) h1 h2)⟩

theorem sol_50 : (0 < a 50) ∧ (a 50 = 1 → 50 ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  have h1 := (P_of (n := 50) (k := 2) (pk := 3) (pkn := 541) (ppk := 5) (ppkn := 3911) (ek := 3) (ekn := 3371)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_2) (by unfold pr; exact prAt_100)
      (by unfold pr; exact prAt_3) (by unfold pr; exact prAt_541)
      (by norm_num) (by norm_num) isPrime_3 isPrime_3371)
  have h2 := (P_of (n := 50) (k := 36) (pk := 151) (pkn := 15401) (ppk := 877) (ppkn := 168869) (ek := 727) (ekn := 153469)
      (by norm_num) (by norm_num)
      (by unfold pr; exact prAt_36) (by unfold pr; exact prAt_1800)
      (by unfold pr; exact prAt_151) (by unfold pr; exact prAt_15401)
      (by norm_num) (by norm_num) isPrime_727 isPrime_153469)
  refine ⟨a_pos_of_P h1, fun h => absurd h (a_ne_one_of_two (by norm_num : 2 ≠ 36) h1 h2)⟩

end A238878W

theorem OMA.solution : OMA.R_oeis_a238878_R1.H1 := by
  intro n hn0 hn50
  have wrap {m : ℕ}
      (h : 0 < OMA.S_oeis_a238878.a m ∧
        (OMA.S_oeis_a238878.a m = 1 → m ∈ ({1, 4, 5, 19, 77} : Finset ℕ))) :
      (0 < m → 0 < OMA.S_oeis_a238878.a m) ∧
        (OMA.S_oeis_a238878.a m = 1 → m ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) :=
    ⟨fun _ => h.1, h.2⟩
  interval_cases n
  · exact wrap A238878W.sol_1
  · exact wrap A238878W.sol_2
  · exact wrap A238878W.sol_3
  · exact wrap A238878W.sol_4
  · exact wrap A238878W.sol_5
  · exact wrap A238878W.sol_6
  · exact wrap A238878W.sol_7
  · exact wrap A238878W.sol_8
  · exact wrap A238878W.sol_9
  · exact wrap A238878W.sol_10
  · exact wrap A238878W.sol_11
  · exact wrap A238878W.sol_12
  · exact wrap A238878W.sol_13
  · exact wrap A238878W.sol_14
  · exact wrap A238878W.sol_15
  · exact wrap A238878W.sol_16
  · exact wrap A238878W.sol_17
  · exact wrap A238878W.sol_18
  · exact wrap A238878W.sol_19
  · exact wrap A238878W.sol_20
  · exact wrap A238878W.sol_21
  · exact wrap A238878W.sol_22
  · exact wrap A238878W.sol_23
  · exact wrap A238878W.sol_24
  · exact wrap A238878W.sol_25
  · exact wrap A238878W.sol_26
  · exact wrap A238878W.sol_27
  · exact wrap A238878W.sol_28
  · exact wrap A238878W.sol_29
  · exact wrap A238878W.sol_30
  · exact wrap A238878W.sol_31
  · exact wrap A238878W.sol_32
  · exact wrap A238878W.sol_33
  · exact wrap A238878W.sol_34
  · exact wrap A238878W.sol_35
  · exact wrap A238878W.sol_36
  · exact wrap A238878W.sol_37
  · exact wrap A238878W.sol_38
  · exact wrap A238878W.sol_39
  · exact wrap A238878W.sol_40
  · exact wrap A238878W.sol_41
  · exact wrap A238878W.sol_42
  · exact wrap A238878W.sol_43
  · exact wrap A238878W.sol_44
  · exact wrap A238878W.sol_45
  · exact wrap A238878W.sol_46
  · exact wrap A238878W.sol_47
  · exact wrap A238878W.sol_48
  · exact wrap A238878W.sol_49
  · exact wrap A238878W.sol_50
