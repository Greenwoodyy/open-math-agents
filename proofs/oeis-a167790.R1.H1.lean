import OMAReductions.R_oeis_a167790_R1

/-!
# A167790: every one of the first 500 primes divides a longer prefix sum of the primes

Finite check of step `oeis-a167790.R1.H1`. A scan over `m < 145269` keeps the number of primes
below `m` and their sum. Primality is decided by trial division (proved correct below).
At each listed witness `m = q + 1` (`q` the `k`-th prime) the scan checks that the target
prime `p` divides the prefix sum `2 + 3 + ... + q` and is smaller than it. The scan runs in
kernel-checked chunks; `scan_sound` links its counters to `Nat.count` and `Nat.nth`.
-/
open Finset

namespace A167790W

/-- Trial division: no divisor `m` with `d ≤ m` and `m * m ≤ n` (given enough fuel). -/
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

def LIM : ℕ := 161604

def isPr (n : ℕ) : Bool :=
  or (Nat.beq n 2) (and (Nat.ble 3 n) (and (Nat.beq (Nat.mod n 2) 1) (tdiv2 n 200 3)))

theorem isPr_iff {n : ℕ} (h : n < LIM) : isPr n = true ↔ n.Prime := by
  unfold isPr
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.beq_eq]
  constructor
  · rintro (rfl | ⟨h3, hodd0, ht⟩)
    · exact Nat.prime_two
    · have hodd : n % 2 = 1 := hodd0
      rw [tdiv2_iff n hodd 200 3 (by norm_num) (by unfold LIM at h; omega)] at ht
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
      rw [tdiv2_iff n hodd 200 3 (by norm_num) (by unfold LIM at h; omega)]
      intro m hm hmm hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with he | he
      · omega
      · subst he
        have : m * m ≤ m := hmm
        have : m * 3 ≤ m * m := Nat.mul_le_mul_left m hm
        omega

/-- Sum of the first `k` primes. -/
noncomputable def PS (k : ℕ) : ℕ := ∑ i ∈ range k, Nat.nth Nat.Prime i

/-- `p` divides some nonempty prefix sum of the primes and is smaller than it. -/
def Good (p : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ p ∣ PS k ∧ p < PS k

/-- Check (and drop) the targets `(a, p)` with `a = m`. -/
def popT (m s : ℕ) : List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [] => some []
  | e :: t =>
    cond (Nat.beq e.1 m)
      (cond (and (Nat.beq (Nat.mod s e.2) 0) (Nat.blt e.2 s)) (popT m s t) none)
      (some (e :: t))

def scan : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ × ℕ × List (ℕ × ℕ))
  | 0, m, c, s, T => some (m, c, s, T)
  | Nat.succ f, m, c, s, T =>
    match popT m s T with
    | none => none
    | some T' => cond (isPr m) (scan f (Nat.succ m) (Nat.succ c) (Nat.add s m) T') (scan f (Nat.succ m) c s T')

theorem good_of {c s p : ℕ} (hs : s = PS c) (h0 : s % p = 0) (hlt : p < s) : Good p := by
  refine ⟨c, ?_, hs ▸ Nat.dvd_of_mod_eq_zero h0, hs ▸ hlt⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [PS] at hs; omega
  · exact hc

theorem popT_sound {m s c : ℕ} (hs : s = PS c) :
    ∀ (T T' : List (ℕ × ℕ)), popT m s T = some T' → ∀ x ∈ T, x ∈ T' ∨ Good x.2
  | [], T', h => by simp
  | e :: t, T', h => by
    unfold popT at h
    cases he : Nat.beq e.1 m
    · rw [he, cond_false] at h
      intro x hx
      left
      simp only [Option.some.injEq] at h
      rw [← h]; exact hx
    · rw [he, cond_true] at h
      cases hc : (and (Nat.beq (Nat.mod s e.2) 0) (Nat.blt e.2 s))
      · rw [hc, cond_false] at h; exact absurd h (by simp)
      · rw [hc, cond_true] at h
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · right; exact good_of hs hc.1 hc.2
        · exact popT_sound hs t T' h x hx

theorem PS_succ_of_prime {m : ℕ} (hm : m.Prime) :
    PS (Nat.count Nat.Prime m + 1) = PS (Nat.count Nat.Prime m) + m := by
  unfold PS
  rw [Finset.sum_range_succ, Nat.nth_count hm]

theorem scan_sound : ∀ (f m c s : ℕ) (T : List (ℕ × ℕ)) (r : ℕ × ℕ × ℕ × List (ℕ × ℕ)),
    scan f m c s T = some r → m + f ≤ LIM → c = Nat.count Nat.Prime m → s = PS c →
    r.1 = m + f ∧ r.2.1 = Nat.count Nat.Prime (m + f) ∧ r.2.2.1 = PS r.2.1 ∧
      ∀ x ∈ T, x ∈ r.2.2.2 ∨ Good x.2
  | 0, m, c, s, T, r, h, _, hc, hs => by
    simp only [scan, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc, hs, fun x hx => Or.inl hx⟩
  | Nat.succ f, m, c, s, T, r, h, hlim, hc, hs => by
    simp only [scan] at h
    cases hp : popT m s T with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some T' =>
      rw [hp] at h
      dsimp only at h
      have hpop := popT_sound hs T T' hp
      have hmL : m < LIM := by omega
      cases hq : isPr m
      · rw [hq, cond_false] at h
        have hnp : ¬ m.Prime := fun hpr => by rw [(isPr_iff hmL).mpr hpr] at hq; exact absurd hq (by simp)
        have hc' : c = Nat.count Nat.Prime (Nat.succ m) := by
          rw [Nat.count_succ, if_neg hnp, hc]; rfl
        obtain ⟨h1, h2, h3, h4⟩ := scan_sound f (Nat.succ m) c s T' r h (by omega) hc' hs
        refine ⟨by rw [h1]; omega, by rw [h2]; congr 1; omega, h3, ?_⟩
        intro x hx
        rcases hpop x hx with hx' | hg
        · exact h4 x hx'
        · exact Or.inr hg
      · rw [hq, cond_true] at h
        have hpr : m.Prime := (isPr_iff hmL).mp hq
        have hc' : Nat.succ c = Nat.count Nat.Prime (Nat.succ m) := by
          rw [Nat.count_succ, if_pos hpr, hc]
        have hs' : Nat.add s m = PS (Nat.succ c) := by
          rw [hs, hc]; exact (PS_succ_of_prime hpr).symm
        obtain ⟨h1, h2, h3, h4⟩ := scan_sound f (Nat.succ m) (Nat.succ c) (Nat.add s m) T' r h (by omega) hc' hs'
        refine ⟨by rw [h1]; omega, by rw [h2]; congr 1; omega, h3, ?_⟩
        intro x hx
        rcases hpop x hx with hx' | hg
        · exact h4 x hx'
        · exact Or.inr hg

end A167790W

namespace A167790W
def CL : List (ℕ × ℕ) := [(6, 2), (6, 5), (12, 7), (18, 29), (20, 11), (30, 3), (30, 43), (42, 17), (48, 41), (54, 127), (62, 167), (68, 71), (74, 89), (80, 113), (84, 19), (84, 23), (90, 107), (98, 53), (104, 79), (108, 457), (110, 37), (114, 59), (132, 617), (140, 709), (150, 569), (152, 809), (164, 67), (168, 31), (168, 47), (182, 383), (194, 1277), (200, 1409), (212, 317), (228, 13), (252, 2027), (258, 3169), (270, 229), (272, 193), (284, 307), (294, 331), (308, 613), (332, 379), (348, 479), (350, 191), (354, 281), (360, 1657), (384, 397), (398, 1543), (432, 499), (440, 421), (444, 823), (462, 373), (464, 277), (492, 109), (500, 673), (510, 1879), (524, 983), (572, 449), (588, 1171), (600, 1831), (642, 269), (644, 659), (660, 2131), (692, 3301), (702, 443), (728, 3539), (758, 173), (798, 73), (810, 151), (810, 337), (822, 1811), (824, 149), (824, 179), (828, 2851), (830, 257), (878, 61), (942, 751), (948, 2887), (972, 811), (984, 1901), (992, 683), (998, 283), (1010, 1607), (1020, 1237), (1032, 131), (1034, 83), (1034, 991), (1040, 631), (1052, 593), (1070, 2531), (1088, 1019), (1098, 271), (1110, 2719), (1118, 1783), (1130, 2593), (1182, 241), (1182, 433), (1188, 1759), (1194, 313), (1218, 541), (1224, 839), (1230, 641), (1232, 1933), (1238, 739), (1260, 409), (1280, 3343), (1290, 439), (1292, 223), (1292, 557), (1302, 733), (1304, 157), (1362, 1061), (1382, 233), (1448, 227), (1454, 139), (1482, 2671), (1490, 211), (1500, 2063), (1512, 103), (1598, 2963), (1602, 3251), (1628, 461), (1638, 1229), (1658, 2003), (1668, 521), (1694, 359), (1694, 571), (1700, 587), (1710, 1439), (1722, 523), (1742, 239), (1748, 773), (1754, 2297), (1790, 1627), (1812, 1523), (1874, 97), (1880, 2153), (1890, 2267), (1908, 1087), (1914, 727), (1934, 197), (1994, 2677), (2000, 1847), (2028, 1033), (2054, 181), (2054, 1609), (2070, 2441), (2090, 1129), (2130, 1553), (2138, 2659), (2142, 1069), (2154, 1481), (2180, 2371), (2268, 1291), (2340, 821), (2384, 1049), (2400, 367), (2544, 2833), (2550, 787), (2580, 2689), (2658, 1619), (2664, 1709), (2684, 827), (2754, 1231), (2768, 3109), (2798, 1063), (2820, 1123), (2918, 101), (2940, 1093), (3000, 1511), (3002, 1223), (3122, 599), (3168, 1301), (3188, 3167), (3210, 311), (3218, 293), (3300, 953), (3314, 619), (3348, 863), (3360, 2053), (3362, 3547), (3450, 2273), (3542, 2309), (3548, 1109), (3572, 719), (3582, 1433), (3614, 3121), (3644, 2879), (3660, 1801), (3710, 349), (3710, 2551), (3720, 1367), (3734, 941), (3798, 1259), (3908, 251), (3930, 2311), (3990, 199), (3990, 463), (4020, 2953), (4028, 3449), (4052, 859), (4094, 1201), (4202, 1823), (4298, 347), (4350, 3469), (4508, 1423), (4520, 1381), (4664, 353), (4722, 1163), (4722, 1193), (4814, 1429), (4862, 601), (4862, 607), (4904, 3187), (4952, 1973), (4958, 1097), (4988, 677), (5022, 881), (5190, 1279), (5232, 1427), (5348, 1741), (5408, 2221), (5438, 263), (5652, 1031), (5738, 1471), (5744, 2243), (5802, 691), (5882, 1051), (5982, 491), (6068, 1787), (6092, 2341), (6144, 2111), (6198, 947), (6218, 797), (6258, 2711), (6318, 2729), (6380, 1531), (6522, 1693), (6552, 1621), (6600, 853), (6680, 137), (6692, 877), (6842, 401), (6884, 431), (6984, 3433), (7014, 163), (7128, 1871), (7370, 3499), (7412, 1493), (7482, 487), (7640, 467), (7704, 1153), (7790, 1013), (7790, 3527), (7794, 1303), (7878, 2777), (7902, 1979), (7938, 929), (8082, 1151), (8148, 2473), (8222, 1361), (8234, 1307), (8292, 701), (8312, 2549), (8364, 1117), (8388, 547), (8444, 757), (8528, 2161), (8564, 2011), (8748, 389), (9014, 2293), (9068, 2819), (9152, 907), (9312, 419), (9342, 3011), (9372, 653), (9392, 1103), (9404, 1579), (9420, 3271), (9614, 1637), (9740, 1283), (9818, 1319), (9834, 2713), (10070, 3217), (10142, 1949), (10260, 661), (10260, 3041), (10338, 503), (10502, 2467), (10568, 1613), (10614, 3541), (10668, 563), (10772, 1453), (10800, 2143), (11058, 2971), (11070, 769), (11252, 1321), (11384, 1669), (11412, 2687), (11550, 1951), (11780, 2539), (11904, 1483), (11924, 2753), (11940, 967), (12044, 1181), (12302, 1297), (12348, 509), (12348, 1667), (12410, 743), (12422, 2357), (12434, 1447), (12504, 1451), (12504, 3001), (12548, 829), (12548, 883), (12672, 3347), (12698, 3511), (12714, 3557), (12810, 3467), (12968, 1499), (12968, 2081), (13034, 977), (13050, 1877), (13164, 577), (13314, 2141), (13670, 2129), (14010, 1867), (14244, 3299), (14304, 887), (14732, 2789), (15078, 1549), (15332, 857), (15512, 3191), (15602, 919), (15648, 1777), (15650, 1699), (16140, 2179), (16362, 2791), (16448, 1889), (16448, 2591), (16452, 2801), (16562, 1289), (16650, 3067), (16662, 1187), (16832, 3061), (16938, 1327), (17108, 2939), (17240, 2269), (17240, 3529), (17468, 2647), (17490, 2917), (17714, 2287), (17714, 2459), (17808, 1697), (17940, 2383), (18044, 1039), (18128, 1861), (18458, 1091), (18618, 3019), (18900, 2609), (18914, 3359), (19088, 2897), (19214, 1721), (19302, 1987), (19404, 2239), (19610, 1997), (19854, 3559), (20270, 1249), (20270, 2903), (20354, 1601), (20358, 1733), (20394, 3253), (20550, 2393), (20682, 1993), (20720, 3457), (20750, 2423), (21012, 2749), (21024, 997), (21032, 2069), (21180, 3137), (21284, 2633), (21564, 2969), (21768, 3083), (21800, 2399), (21962, 2347), (22112, 2521), (22134, 761), (22640, 643), (22752, 2087), (23030, 3209), (23118, 911), (23132, 971), (23168, 2237), (23228, 2683), (23228, 3517), (23670, 3037), (23912, 1999), (24330, 2663), (24414, 2767), (24470, 2731), (24684, 1487), (25118, 1559), (25154, 1571), (25448, 2029), (25454, 2843), (25602, 3323), (25658, 1753), (26042, 2909), (26108, 1931), (26450, 1489), (26634, 3371), (26778, 2039), (26988, 2617), (27240, 2503), (27408, 1583), (27794, 1789), (28028, 2927), (28182, 1597), (28230, 937), (28412, 647), (28440, 2693), (28808, 2017), (29148, 2281), (29210, 1907), (29222, 2207), (29474, 3181), (29684, 2083), (30048, 2203), (30854, 3313), (31152, 2543), (31268, 3331), (31568, 2707), (31602, 2837), (32084, 2099), (32354, 2741), (32370, 1213), (32604, 2477), (32790, 2113), (33462, 1373), (33470, 2861), (33564, 2411), (33614, 2579), (33740, 1663), (34314, 1217), (35870, 3163), (35924, 2957), (36008, 3023), (36900, 2137), (36900, 2447), (37202, 2437), (37508, 3491), (39192, 3221), (39410, 3373), (40094, 1009), (40824, 2621), (41078, 2381), (41162, 2657), (41342, 2251), (41912, 3391), (42188, 2377), (42408, 1747), (42644, 3361), (43892, 2389), (43992, 3463), (44270, 1399), (44520, 1873), (45128, 2339), (45344, 3119), (45434, 2999), (45590, 2089), (48464, 2417), (49958, 3407), (51204, 2213), (51680, 1913), (51972, 2333), (52104, 3229), (52182, 1567), (52238, 1723), (52904, 3079), (54288, 2699), (56822, 3307), (57204, 1021), (60344, 2857), (61934, 2797), (63720, 3461), (68210, 3571), (68814, 3089), (71318, 3203), (73310, 1459), (77238, 2803), (79140, 2351), (81084, 3389), (86162, 3319), (88212, 3049), (100748, 2557), (114218, 3413), (122744, 3533), (129582, 3257), (138518, 3329), (145268, 3259)]

def Inv (m c s d : ℕ) : Prop :=
  c = Nat.count Nat.Prime m ∧ s = PS c ∧ ∀ x ∈ CL, x ∈ CL.drop d ∨ Good x.2

theorem inv0 : Inv 0 0 0 0 := by
  refine ⟨by simp, by simp [PS], fun x hx => Or.inl (by simpa using hx)⟩

theorem step {m c s d m' c' s' d' f : ℕ}
    (hch : scan f m c s (CL.drop d) = some (m', c', s', CL.drop d'))
    (hf : m + f = m') (hlim : m' ≤ LIM) (hI : Inv m c s d) : Inv m' c' s' d' := by
  obtain ⟨hc, hs, hx⟩ := hI
  obtain ⟨h1, h2, h3, h4⟩ := scan_sound f m c s (CL.drop d) _ hch (by omega) hc hs
  simp only at h1 h2 h3 h4
  refine ⟨by rw [h2, hf], h3, fun x hxm => ?_⟩
  rcases hx x hxm with hx' | hg
  · exact h4 x hx'
  · exact Or.inr hg

theorem small_listed : (List.range 3572).all (fun p => or (not (isPr p)) ((CL.map Prod.snd).contains p)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch0 : scan 3571 0 0 0 (CL.drop 0) = some (3571, 499, 821122, CL.drop 184) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch1 : scan 2500 3571 499 821122 (CL.drop 184) = some (6071, 791, 2223028, CL.drop 230) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch2 : scan 2500 6071 791 2223028 (CL.drop 230) = some (8571, 1067, 4235166, CL.drop 269) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch3 : scan 2500 8571 1067 4235166 (CL.drop 269) = some (11071, 1341, 6914848, CL.drop 296) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch4 : scan 2500 11071 1341 6914848 (CL.drop 296) = some (13571, 1605, 10166882, CL.drop 325) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch5 : scan 2500 13571 1605 10166882 (CL.drop 325) = some (16071, 1870, 14097863, CL.drop 336) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch6 : scan 2500 16071 1870 14097863 (CL.drop 336) = some (18571, 2125, 18522660, CL.drop 358) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch7 : scan 2500 18571 2125 18522660 (CL.drop 358) = some (21071, 2370, 23389093, CL.drop 379) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch8 : scan 2500 21071 2370 23389093 (CL.drop 379) = some (23571, 2622, 29010777, CL.drop 395) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch9 : scan 2500 23571 2622 29010777 (CL.drop 395) = some (26071, 2866, 35062049, CL.drop 408) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch10 : scan 2500 26071 2866 35062049 (CL.drop 408) = some (28571, 3107, 41641990, CL.drop 421) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch11 : scan 2500 28571 3107 41641990 (CL.drop 421) = some (31071, 3347, 48790280, CL.drop 429) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch12 : scan 2500 31071 3347 48790280 (CL.drop 429) = some (33571, 3593, 56742700, CL.drop 441) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch13 : scan 2500 33571 3593 56742700 (CL.drop 441) = some (36071, 3831, 65023280, CL.drop 447) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch14 : scan 2500 36071 3831 65023280 (CL.drop 447) = some (38571, 4064, 73711245, CL.drop 451) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch15 : scan 2500 38571 4064 73711245 (CL.drop 451) = some (41071, 4298, 83022489, CL.drop 455) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch16 : scan 2500 41071 4298 83022489 (CL.drop 455) = some (43571, 4537, 93122784, CL.drop 462) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch17 : scan 2500 43571 4537 93122784 (CL.drop 462) = some (46071, 4766, 103377289, CL.drop 470) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch18 : scan 2500 46071 4766 103377289 (CL.drop 470) = some (48571, 4996, 114260895, CL.drop 471) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch19 : scan 2500 48571 4996 114260895 (CL.drop 471) = some (51071, 5228, 125812627, CL.drop 472) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch20 : scan 2500 51071 5228 125812627 (CL.drop 472) = some (53571, 5458, 137840301, CL.drop 479) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch21 : scan 2500 53571 5458 137840301 (CL.drop 479) = some (56071, 5688, 150447529, CL.drop 480) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch22 : scan 2500 56071 5688 150447529 (CL.drop 480) = some (58571, 5927, 164143152, CL.drop 482) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch23 : scan 2500 58571 5927 164143152 (CL.drop 482) = some (61071, 6152, 177599713, CL.drop 483) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch24 : scan 2500 61071 6152 177599713 (CL.drop 483) = some (63571, 6370, 191189831, CL.drop 484) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch25 : scan 2500 63571 6370 191189831 (CL.drop 484) = some (66071, 6596, 205839883, CL.drop 485) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch26 : scan 2500 66071 6596 205839883 (CL.drop 485) = some (68571, 6818, 220786079, CL.drop 486) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch27 : scan 2500 68571 6818 220786079 (CL.drop 486) = some (71071, 7038, 236154631, CL.drop 487) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch28 : scan 2500 71071 7038 236154631 (CL.drop 487) = some (73571, 7263, 252417812, CL.drop 489) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch29 : scan 2500 73571 7263 252417812 (CL.drop 489) = some (76071, 7488, 269249135, CL.drop 489) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch30 : scan 2500 76071 7488 269249135 (CL.drop 489) = some (78571, 7709, 286336322, CL.drop 490) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch31 : scan 2500 78571 7709 286336322 (CL.drop 490) = some (81071, 7935, 304383812, CL.drop 491) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch32 : scan 2500 81071 7935 304383812 (CL.drop 491) = some (83571, 8156, 322573687, CL.drop 492) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch33 : scan 2500 83571 8156 322573687 (CL.drop 492) = some (86071, 8367, 340467912, CL.drop 492) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch34 : scan 2500 86071 8367 340467912 (CL.drop 492) = some (88571, 8580, 359052335, CL.drop 494) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch35 : scan 2500 88571 8580 359052335 (CL.drop 494) = some (91071, 8805, 379252158, CL.drop 494) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch36 : scan 2500 91071 8805 379252158 (CL.drop 494) = some (93571, 9037, 400674468, CL.drop 494) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch37 : scan 2500 93571 9037 400674468 (CL.drop 494) = some (96071, 9258, 421640357, CL.drop 494) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch38 : scan 2500 96071 9258 421640357 (CL.drop 494) = some (98571, 9465, 441787566, CL.drop 494) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch39 : scan 2500 98571 9465 441787566 (CL.drop 494) = some (101071, 9678, 463042509, CL.drop 495) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch40 : scan 2500 101071 9678 463042509 (CL.drop 495) = some (103571, 9896, 485331609, CL.drop 495) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch41 : scan 2500 103571 9896 485331609 (CL.drop 495) = some (106071, 10110, 507758285, CL.drop 495) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch42 : scan 2500 106071 10110 507758285 (CL.drop 495) = some (108571, 10326, 530935241, CL.drop 495) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch43 : scan 2500 108571 10326 530935241 (CL.drop 495) = some (111071, 10541, 554545300, CL.drop 495) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch44 : scan 2500 111071 10541 554545300 (CL.drop 495) = some (113571, 10756, 578697681, CL.drop 495) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch45 : scan 2500 113571 10756 578697681 (CL.drop 495) = some (116071, 10968, 603049735, CL.drop 496) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch46 : scan 2500 116071 10968 603049735 (CL.drop 496) = some (118571, 11177, 627568676, CL.drop 496) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch47 : scan 2500 118571 11177 627568676 (CL.drop 496) = some (121071, 11398, 654056877, CL.drop 496) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch48 : scan 2500 121071 11398 654056877 (CL.drop 496) = some (123571, 11612, 680234549, CL.drop 497) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch49 : scan 2500 123571 11612 680234549 (CL.drop 497) = some (126071, 11828, 707197945, CL.drop 497) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch50 : scan 2500 126071 11828 707197945 (CL.drop 497) = some (128571, 12038, 733944833, CL.drop 497) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch51 : scan 2500 128571 12038 733944833 (CL.drop 497) = some (131071, 12250, 761462621, CL.drop 498) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch52 : scan 2500 131071 12250 761462621 (CL.drop 498) = some (133571, 12462, 789518153, CL.drop 498) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch53 : scan 2500 133571 12462 789518153 (CL.drop 498) = some (136071, 12672, 817835879, CL.drop 498) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch54 : scan 2500 136071 12672 817835879 (CL.drop 498) = some (138571, 12891, 847904582, CL.drop 499) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch55 : scan 2500 138571 12891 847904582 (CL.drop 499) = some (141071, 13101, 877271576, CL.drop 499) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch56 : scan 2500 141071 13101 877271576 (CL.drop 499) = some (143571, 13309, 906867968, CL.drop 499) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ch57 : scan 1698 143571 13309 906867968 (CL.drop 499) = some (145269, 13443, 926220836, CL.drop 500) := by
  decide +kernel

theorem all_inv : Inv 3571 499 821122 184 ∧ Inv 145269 13443 926220836 500 := by
  have i0 := inv0
  have i1 := step ch0 (by norm_num) (by unfold LIM; norm_num) i0
  have i2 := step ch1 (by norm_num) (by unfold LIM; norm_num) i1
  have i3 := step ch2 (by norm_num) (by unfold LIM; norm_num) i2
  have i4 := step ch3 (by norm_num) (by unfold LIM; norm_num) i3
  have i5 := step ch4 (by norm_num) (by unfold LIM; norm_num) i4
  have i6 := step ch5 (by norm_num) (by unfold LIM; norm_num) i5
  have i7 := step ch6 (by norm_num) (by unfold LIM; norm_num) i6
  have i8 := step ch7 (by norm_num) (by unfold LIM; norm_num) i7
  have i9 := step ch8 (by norm_num) (by unfold LIM; norm_num) i8
  have i10 := step ch9 (by norm_num) (by unfold LIM; norm_num) i9
  have i11 := step ch10 (by norm_num) (by unfold LIM; norm_num) i10
  have i12 := step ch11 (by norm_num) (by unfold LIM; norm_num) i11
  have i13 := step ch12 (by norm_num) (by unfold LIM; norm_num) i12
  have i14 := step ch13 (by norm_num) (by unfold LIM; norm_num) i13
  have i15 := step ch14 (by norm_num) (by unfold LIM; norm_num) i14
  have i16 := step ch15 (by norm_num) (by unfold LIM; norm_num) i15
  have i17 := step ch16 (by norm_num) (by unfold LIM; norm_num) i16
  have i18 := step ch17 (by norm_num) (by unfold LIM; norm_num) i17
  have i19 := step ch18 (by norm_num) (by unfold LIM; norm_num) i18
  have i20 := step ch19 (by norm_num) (by unfold LIM; norm_num) i19
  have i21 := step ch20 (by norm_num) (by unfold LIM; norm_num) i20
  have i22 := step ch21 (by norm_num) (by unfold LIM; norm_num) i21
  have i23 := step ch22 (by norm_num) (by unfold LIM; norm_num) i22
  have i24 := step ch23 (by norm_num) (by unfold LIM; norm_num) i23
  have i25 := step ch24 (by norm_num) (by unfold LIM; norm_num) i24
  have i26 := step ch25 (by norm_num) (by unfold LIM; norm_num) i25
  have i27 := step ch26 (by norm_num) (by unfold LIM; norm_num) i26
  have i28 := step ch27 (by norm_num) (by unfold LIM; norm_num) i27
  have i29 := step ch28 (by norm_num) (by unfold LIM; norm_num) i28
  have i30 := step ch29 (by norm_num) (by unfold LIM; norm_num) i29
  have i31 := step ch30 (by norm_num) (by unfold LIM; norm_num) i30
  have i32 := step ch31 (by norm_num) (by unfold LIM; norm_num) i31
  have i33 := step ch32 (by norm_num) (by unfold LIM; norm_num) i32
  have i34 := step ch33 (by norm_num) (by unfold LIM; norm_num) i33
  have i35 := step ch34 (by norm_num) (by unfold LIM; norm_num) i34
  have i36 := step ch35 (by norm_num) (by unfold LIM; norm_num) i35
  have i37 := step ch36 (by norm_num) (by unfold LIM; norm_num) i36
  have i38 := step ch37 (by norm_num) (by unfold LIM; norm_num) i37
  have i39 := step ch38 (by norm_num) (by unfold LIM; norm_num) i38
  have i40 := step ch39 (by norm_num) (by unfold LIM; norm_num) i39
  have i41 := step ch40 (by norm_num) (by unfold LIM; norm_num) i40
  have i42 := step ch41 (by norm_num) (by unfold LIM; norm_num) i41
  have i43 := step ch42 (by norm_num) (by unfold LIM; norm_num) i42
  have i44 := step ch43 (by norm_num) (by unfold LIM; norm_num) i43
  have i45 := step ch44 (by norm_num) (by unfold LIM; norm_num) i44
  have i46 := step ch45 (by norm_num) (by unfold LIM; norm_num) i45
  have i47 := step ch46 (by norm_num) (by unfold LIM; norm_num) i46
  have i48 := step ch47 (by norm_num) (by unfold LIM; norm_num) i47
  have i49 := step ch48 (by norm_num) (by unfold LIM; norm_num) i48
  have i50 := step ch49 (by norm_num) (by unfold LIM; norm_num) i49
  have i51 := step ch50 (by norm_num) (by unfold LIM; norm_num) i50
  have i52 := step ch51 (by norm_num) (by unfold LIM; norm_num) i51
  have i53 := step ch52 (by norm_num) (by unfold LIM; norm_num) i52
  have i54 := step ch53 (by norm_num) (by unfold LIM; norm_num) i53
  have i55 := step ch54 (by norm_num) (by unfold LIM; norm_num) i54
  have i56 := step ch55 (by norm_num) (by unfold LIM; norm_num) i55
  have i57 := step ch56 (by norm_num) (by unfold LIM; norm_num) i56
  have i58 := step ch57 (by norm_num) (by unfold LIM; norm_num) i57
  exact ⟨i1, i58⟩

theorem main_good (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 500) : Good (Nat.nth Nat.Prime (n - 1)) := by
  obtain ⟨⟨hc, -, -⟩, ⟨-, -, hfin⟩⟩ := all_inv
  have h3571 : Nat.nth Nat.Prime 499 = 3571 := by
    rw [hc]; exact Nat.nth_count (by norm_num)
  have hle : Nat.nth Nat.Prime (n - 1) ≤ 3571 :=
    h3571 ▸ Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime _
  have hisP : isPr (Nat.nth Nat.Prime (n - 1)) = true := (isPr_iff (by unfold LIM; omega)).mpr hp
  have hall := small_listed
  rw [List.all_eq_true] at hall
  have hmem := hall (Nat.nth Nat.Prime (n - 1)) (List.mem_range.mpr (by omega))
  rw [hisP] at hmem
  simp only [Bool.not_true, Bool.false_or, List.contains_iff_mem] at hmem
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
  rcases hfin x hx with hx' | hg
  · have : CL.drop 500 = [] := by decide +kernel
    rw [this] at hx'
    exact absurd hx' (List.not_mem_nil)
  · rw [hxe] at hg; exact hg

end A167790W

open OMA.S_oeis_a167790 in
theorem OMA.solution : OMA.R_oeis_a167790_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk, hd, hl⟩ := A167790W.main_good n h1 h2
  have hpk : primePrefixSum k = A167790W.PS k := by
    unfold primePrefixSum A167790W.PS prime
    simp
  have hpn : prime n = Nat.nth Nat.Prime (n - 1) := rfl
  exact ⟨k, hk, by rw [hpk, hpn]; exact hd, by rw [hpk, hpn]; exact hl⟩
