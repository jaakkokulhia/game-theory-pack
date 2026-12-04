import KuhnLean.KNGaps.NewmanPeriod

/-!
# Newman's poker: Theorem `thm:period` for `b = 2, 3, 4` (kernel computation)

For `b = 2, 3, 4`, `L_b = 41, 517, 173` (`Lb_two`, `Lb_three`, `Lb_four`), and over one period
`κ_b(n) < 0` for `n ≢ 0, 1 (mod L_b)` and `κ_b(n) = κ_b(n')` whenever `n + n' ≡ 1 (mod L_b)`
(`thm_period_small`).  `κ_b` is that of `NewmanPeriod` (upper-value form of Theorem 1).

The least value of `W_{n,b}` is certified at a whole number `m` by `W(m) ≤ W(m ± 1)`: `W_{n,b}` is
convex and affine between consecutive whole numbers, since its hinges are whole numbers
(`Wn_affine`, `Wn_int_min`).  `60 W_{n,b}(m)` is computed in `ℤ` in closed form (`Wf`, `Wf_cast`; each hinge sum
`∑_{k<n} (m - (2k+1)q)⁺` is `t m - q t²` with `t` the number of its positive terms), and the tables
`tab2`, `tab3`, `tab4` list, for `n = 2, …, L_b - 1`, the point `m` and `60 L_b κ_b(n)`; the
kernel checks them (`check_two`, `check_three`, `check_four`, `decide +kernel`).
-/

namespace KNGaps.NewmanPeriodCheck

open Finset Newman KNGaps.NewmanPeriod

/-! ### The least value of `W` at a whole number -/

lemma hp_int (x : ℕ × ℕ) : ∃ t : ℤ, hp x = t := by
  unfold hp
  split_ifs with h
  · exact ⟨2 * x.1, by push_cast; ring⟩
  · unfold qH
    split_ifs with h1
    · exact ⟨3 * (2 * x.1 + 1), by push_cast; ring⟩
    · have hev : 2 ∣ (x.2 + 1) * (x.2 + 2) := (Nat.even_mul_succ_self (x.2 + 1)).two_dvd
      have hq : (((x.2 + 1) * (x.2 + 2) / 2 : ℕ) : ℚ) = ((x.2 : ℚ) + 1) * ((x.2 : ℚ) + 2) / 2 := by
        rw [Nat.cast_div hev (by norm_num)]; push_cast; ring
      refine ⟨(((2 * x.1 + 1) * ((x.2 + 1) * (x.2 + 2) / 2) : ℕ) : ℤ), ?_⟩
      rw [Int.cast_natCast, Nat.cast_mul, hq]
      push_cast; ring

/-- `W_{n,b}` is affine between consecutive whole numbers. -/
lemma Wn_affine (n b : ℕ) (z : ℤ) {y : ℚ} (h1 : (z : ℚ) ≤ y) (h2 : y ≤ z + 1) :
    Wn n b y = (z + 1 - y) * Wn n b z + (y - z) * Wn n b (z + 1) := by
  rw [Wn_eq_hinge, Wn_eq_hinge, Wn_eq_hinge, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨t, ht⟩ := hp_int x
  have hpz : hp x ≤ z ∨ (z : ℚ) + 1 ≤ hp x := by
    rw [ht]
    rcases le_or_gt t z with h | h
    · left; exact_mod_cast h
    · right; have : z + 1 ≤ t := h; exact_mod_cast this
  have := hinge_affine (s := he x) h1 h2 hpz
  linear_combination hw x * this

/-- A whole number `m` with `W(m) ≤ W(m - 1)` and `W(m) ≤ W(m + 1)` minimises `W_{n,b}`. -/
lemma Wn_int_min {n b : ℕ} {m : ℤ} (hl : Wn n b m ≤ Wn n b ((m : ℚ) - 1))
    (hr : Wn n b m ≤ Wn n b ((m : ℚ) + 1)) (y : ℚ) : Wn n b m ≤ Wn n b y := by
  have hcv := thm1_convex n b
  have hZ : ∀ z : ℤ, Wn n b m ≤ Wn n b z := by
    intro z
    rcases lt_trichotomy z (m - 1) with h | h | h
    · have hz : (z : ℚ) < m - 1 := by exact_mod_cast h
      have := cvx_mid hcv hz (show (m : ℚ) - 1 < m by linarith)
      have : Wn n b ((m : ℚ) - 1) ≤ Wn n b z := by nlinarith
      linarith
    · rw [h]; push_cast; exact hl
    · rcases lt_trichotomy z (m + 1) with h' | h' | h'
      · have : z = m := by omega
        rw [this]
      · rw [h']; push_cast; exact hr
      · have hz : (m : ℚ) + 1 < z := by exact_mod_cast h'
        have := cvx_mid hcv (show (m : ℚ) < m + 1 by linarith) hz
        have : Wn n b ((m : ℚ) + 1) ≤ Wn n b z := by nlinarith
        linarith
  set z := ⌊y⌋
  have h1 : (z : ℚ) ≤ y := Int.floor_le y
  have h2 : y < z + 1 := Int.lt_floor_add_one y
  rw [Wn_affine n b z h1 h2.le]
  have e := hZ (z + 1)
  push_cast at e
  nlinarith [hZ z]

lemma Tval_eq_of_local {n b : ℕ} {m : ℤ} (h0 : 0 ≤ m) (h3 : (m : ℚ) ≤ 3 * n)
    (hl : Wn n b m ≤ Wn n b ((m : ℚ) - 1)) (hr : Wn n b m ≤ Wn n b ((m : ℚ) + 1)) :
    Tval n b = Wn n b m := by
  refine le_antisymm (Tval_le (by exact_mod_cast h0) h3) ?_
  obtain ⟨y, -, hy⟩ := (Tval_isLeast n b).1
  rw [← hy]; exact Wn_int_min hl hr y

/-! ### Closed forms of the hinge sums, and `60 W_{n,b}(m)` in `ℤ` for `b ≤ 4` -/

lemma sum_max_low (f : ℕ → ℚ) {t n : ℕ} (ht : t ≤ n) (hpos : ∀ k < t, 0 ≤ f k)
    (hneg : ∀ k, t ≤ k → k < n → f k ≤ 0) :
    ∑ k ∈ range n, max (f k) 0 = ∑ k ∈ range t, f k := by
  rw [← sum_range_add_sum_Ico _ ht]
  have : ∑ k ∈ Ico t n, max (f k) 0 = 0 :=
    sum_eq_zero fun k hk => max_eq_right (hneg k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2)
  rw [this, add_zero]
  exact sum_congr rfl fun k hk => max_eq_left (hpos k (mem_range.1 hk))

lemma sum_max_high (f : ℕ → ℚ) {t n : ℕ} (ht : t ≤ n) (hneg : ∀ k < t, f k ≤ 0)
    (hpos : ∀ k, t ≤ k → k < n → 0 ≤ f k) :
    ∑ k ∈ range n, max (f k) 0 = ∑ k ∈ Ico t n, f k := by
  rw [← sum_range_add_sum_Ico _ ht]
  have : ∑ k ∈ range t, max (f k) 0 = 0 :=
    sum_eq_zero fun k hk => max_eq_right (hneg k (mem_range.1 hk))
  rw [this, zero_add]
  exact sum_congr rfl fun k hk => max_eq_left (hpos k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2)

/-- The number of `k ≥ 0` with `(2k+1)q < m`. -/
def cntH (q m : ℕ) : ℕ := if m ≤ q then 0 else (m - q - 1) / (2 * q) + 1

lemma lt_cntH_iff {q m k : ℕ} (hq : 0 < q) : k < cntH q m ↔ (2 * k + 1) * q < m := by
  unfold cntH
  split_ifs with h
  · constructor
    · intro h'; omega
    · intro h'; nlinarith
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + q + 1 := ⟨m - q - 1, by omega⟩
    rw [show d + q + 1 - q - 1 = d by omega]
    constructor <;> intro h' <;> nlinarith

/-- `∑_{k<n} (m - (2k+1)q)⁺` in closed form: `t m - q t²` with `t = min(n, cntH q m)`. -/
def Hz (q m n : ℕ) : ℤ :=
  ((min n (cntH q m) : ℕ) : ℤ) * m - q * ((min n (cntH q m) : ℕ) : ℤ) ^ 2

lemma Hz_cast {q m n : ℕ} (hq : 0 < q) : (Hz q m n : ℚ) = Hsum q n m := by
  unfold Hsum
  set t := min n (cntH q m) with ht
  rw [sum_max_low (fun k => (m : ℚ) - (2 * k + 1) * q) (min_le_left n _)]
  · have e : ∀ k ∈ range t, (m : ℚ) - (2 * k + 1) * q = m - q * (2 * k + 1) := fun _ _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_odd, sum_const, card_range]
    unfold Hz; rw [← ht]; push_cast; simp only [nsmul_eq_mul]
  · intro k hk
    have h1 := (lt_cntH_iff hq).1 (lt_of_lt_of_le hk (min_le_right _ _))
    have : ((2 * k + 1) * q : ℕ) < (m : ℚ) := by exact_mod_cast h1
    push_cast at this; linarith
  · intro k hk hkn
    have hc : cntH q m ≤ k := by
      by_contra h
      push Not at h
      have : t = n := by omega
      omega
    have h1 : ¬ (2 * k + 1) * q < m := fun h => absurd ((lt_cntH_iff hq).2 h) (by omega)
    have : (m : ℚ) ≤ ((2 * k + 1) * q : ℕ) := by exact_mod_cast not_lt.1 h1
    push_cast at this; linarith

/-- `∑_{k<n} (2k - m)⁺` in closed form, with `t = min(n, ⌊m/2⌋ + 1)`. -/
def Bz (m n : ℕ) : ℤ :=
  ((n - min n (m / 2 + 1) : ℕ) : ℤ) * (2 * ((min n (m / 2 + 1) : ℕ) : ℤ) - m) +
    ((n - min n (m / 2 + 1) : ℕ) : ℤ) * (((n - min n (m / 2 + 1) : ℕ) : ℤ) - 1)

lemma Bz_cast (m n : ℕ) : (Bz m n : ℚ) = Bsum n m := by
  unfold Bsum
  set t := min n (m / 2 + 1) with ht
  rw [sum_max_high (fun k => 2 * (k : ℚ) - m) (min_le_left n _)]
  · rw [sum_Ico_eq_sum_range]
    have e : ∀ i ∈ range (n - t), 2 * ((t + i : ℕ) : ℚ) - m = (2 * t - m) + 2 * (i : ℚ) :=
      fun _ _ => by push_cast; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_const, card_range, sum_even]
    unfold Bz; rw [← ht]; push_cast; simp only [nsmul_eq_mul]
  · intro k hk
    have : 2 * k ≤ m := by omega
    have : (2 * k : ℕ) ≤ (m : ℚ) := by exact_mod_cast this
    push_cast at this; linarith
  · intro k hk hkn
    have : m ≤ 2 * k := by omega
    have : (m : ℚ) ≤ (2 * k : ℕ) := by exact_mod_cast this
    push_cast at this; linarith

/-- `60 ∑_{s=1}^{j} c_s ∑_{k<n} (m - (2k+1)q_s)⁺`, with `60c_s = 120/((s+1)(s+2))` and
`q_s = (s+1)(s+2)/2`. -/
def hf (m n : ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => hf m n j + ((120 / ((j + 2) * (j + 3)) : ℕ) : ℤ) * Hz ((j + 2) * (j + 3) / 2) m n

/-- `60 W_{n,b}(m)`. -/
def Wf (b m n : ℕ) : ℤ := 60 * Bz m n + hf m n b

lemma coef_eq {j : ℕ} (hj : j < 4) :
    (((120 / ((j + 2) * (j + 3)) : ℕ) : ℤ) : ℚ) = 60 * cH (j + 1) ∧
      ((((j + 2) * (j + 3) / 2 : ℕ)) : ℚ) = qH (j + 1) ∧ 0 < (j + 2) * (j + 3) / 2 := by
  interval_cases j <;> norm_num [cH, qH]

lemma hf_cast (m n : ℕ) {j : ℕ} (hj : j ≤ 4) :
    (hf m n j : ℚ) = 60 * ∑ s ∈ Icc 1 j, cH s * Hsum (qH s) n m := by
  induction j with
  | zero => simp [hf]
  | succ j ih =>
    obtain ⟨c1, c2, c3⟩ := coef_eq (j := j) (by omega)
    rw [hf, Icc_succ, sum_insert (by simp)]
    push_cast
    rw [ih (by omega), Hz_cast c3, c2]
    push_cast at c1
    rw [c1]
    ring

lemma Wf_cast {b : ℕ} (hb : b ≤ 4) (m n : ℕ) : (Wf b m n : ℚ) = 60 * Wn n b m := by
  rw [Wf, Wn_split]
  push_cast
  rw [Bz_cast, hf_cast m n hb]
  ring

/-! ### The tables and the check -/

/-- The conditions for the deck size `n`, with the table entry `e = (m, 60 L_b κ_b(n))`, where
`V_b = num/den`. -/
def okN (b : ℕ) (num den : ℤ) (n : ℕ) (e : ℕ × ℤ) : Bool :=
  decide (1 ≤ e.1) && decide (e.1 ≤ 3 * n) && decide (Wf b e.1 n ≤ Wf b (e.1 - 1) n) &&
    decide (Wf b e.1 n ≤ Wf b (e.1 + 1) n) &&
    decide (den * Wf b e.1 n - 60 * num * n * (n - 1) = e.2) && decide (e.2 < 0)

/-- Every deck size `2 ≤ n ≤ L - 1` passes `okN`, and the table is symmetric under
`n ↦ L + 1 - n`. -/
def check (b L : ℕ) (num den : ℤ) (tab : List (ℕ × ℤ)) : Bool :=
  (List.range' 2 (L - 2)).all (fun n => okN b num den n (tab.getD (n - 2) (0, 0))) &&
    (List.range' 2 (L - 2)).all (fun n =>
      decide ((tab.getD (n - 2) (0, 0)).2 = (tab.getD (L - 1 - n) (0, 0)).2))

/-- The table for `b = 2`: `(m, 60 L_b κ_b(n))` for `n = 2, …, L_b - 1`. -/
def tab2 : List (ℕ × ℤ) :=
  [(2, -600), (4, -980), (6, -1140), (8, -1080), (10, -800), (12, -300), (14, -400), (15, -690),
  (16, -760), (18, -1020), (20, -1060), (22, -880), (24, -480), (26, -680), (27, -660), (28,
  -420), (30, -780), (32, -920), (34, -840), (36, -540), (38, -840), (40, -920), (42, -780), (43,
  -420), (44, -660), (46, -680), (48, -480), (50, -880), (52, -1060), (54, -1020), (56, -760),
  (57, -690), (58, -400), (60, -300), (62, -800), (64, -1080), (66, -1140), (68, -980), (69,
  -600)]

/-- The table for `b = 3`: `(m, 60 L_b κ_b(n))` for `n = 2, …, L_b - 1`. -/
def tab3 : List (ℕ × ℤ) :=
  [(2, -8040), (4, -13780), (6, -17220), (8, -18360), (10, -17200), (12, -7536), (14, -5912), (15,
  -10260), (16, -12308), (18, -14124), (20, -13640), (22, -10856), (24, -5772), (26, -8728), (27,
  -12486), (28, -13944), (30, -20340), (32, -18232), (34, -13824), (36, -7116), (38, -8448), (39,
  -8514), (40, -6280), (42, -11052), (44, -13524), (46, -13696), (48, -11568), (50, -17480), (52,
  -14888), (54, -9996), (54, -11076), (56, -11924), (58, -10472), (60, -6720), (62, -11008), (64,
  -12996), (66, -12684), (68, -10072), (69, -14466), (70, -16560), (72, -11184), (74, -13848),
  (76, -14212), (78, -12276), (80, -8040), (81, -8742), (82, -7144), (84, -6348), (86, -13592),
  (88, -18536), (90, -21180), (92, -15320), (93, -12330), (94, -7040), (96, -4620), (98, -10240),
  (100, -13560), (102, -14580), (104, -13300), (105, -9720), (107, -3840), (108, -6000), (110,
  -16200), (112, -17896), (114, -17292), (116, -14388), (118, -9184), (120, -1680), (122, -2216),
  (123, -8724), (124, -12932), (126, -16908), (128, -18584), (130, -17960), (132, -8832), (134,
  -7744), (135, -10560), (136, -11076), (138, -13428), (140, -13480), (142, -11232), (144, -6684),
  (146, -10176), (147, -12402), (148, -12328), (150, -19260), (152, -17688), (154, -13816), (156,
  -7644), (158, -9512), (160, -9080), (162, -6348), (162, -9588), (164, -12596), (166, -13304),
  (168, -11712), (170, -18160), (172, -16104), (174, -11748), (174, -9228), (176, -10612), (178,
  -9696), (180, -6480), (182, -11304), (184, -13828), (186, -14052), (188, -11976), (189, -14838),
  (190, -15400), (192, -10560), (194, -13760), (196, -14660), (198, -13260), (200, -9560), (201,
  -8730), (202, -5600), (204, -5340), (206, -13120), (208, -18600), (210, -21780), (212, -16456),
  (213, -11934), (214, -5112), (216, -3228), (218, -9384), (220, -13240), (222, -14796), (224,
  -14052), (226, -11008), (228, -5664), (230, -8360), (230, -14960), (232, -17192), (234, -17124),
  (236, -14756), (238, -10088), (240, -3120), (242, -4192), (243, -9168), (244, -11844), (246,
  -16356), (248, -18568), (250, -18480), (252, -9888), (254, -9336), (255, -10620), (256, -9604),
  (258, -12492), (260, -13080), (262, -11368), (264, -7356), (266, -11384), (268, -13112), (270,
  -12540), (270, -17940), (272, -16904), (274, -13568), (276, -7932), (278, -10336), (280,
  -10440), (282, -8244), (282, -7884), (284, -11428), (286, -12672), (288, -11616), (290, -18600),
  (292, -17080), (294, -13260), (295, -7140), (296, -9060), (298, -8680), (300, -6000), (302,
  -11360), (304, -14420), (306, -15180), (308, -13640), (309, -14970), (310, -14000), (312,
  -9696), (314, -13432), (316, -14868), (318, -14004), (320, -10840), (321, -8478), (322, -3816),
  (324, -4092), (326, -12408), (328, -18424), (330, -22140), (332, -17352), (333, -11298), (334,
  -2944), (336, -1596), (338, -8288), (340, -12680), (342, -14772), (344, -14564), (346, -12056),
  (348, -7248), (350, -10480), (351, -14514), (352, -16248), (354, -16716), (356, -14884), (358,
  -10752), (360, -4320), (362, -5928), (363, -9372), (364, -10516), (366, -15564), (368, -18312),
  (370, -18760), (372, -10704), (374, -10688), (375, -10440), (376, -7892), (378, -11316), (380,
  -12440), (382, -11264), (384, -7788), (386, -12352), (388, -14616), (390, -14580), (390,
  -16380), (392, -15880), (394, -13080), (396, -7980), (398, -10920), (400, -11560), (402, -9900),
  (402, -5940), (404, -10020), (406, -11800), (408, -11280), (410, -18800), (412, -17816), (414,
  -14532), (416, -8948), (417, -9336), (418, -7424), (420, -5280), (422, -11176), (424, -14772),
  (426, -16068), (428, -15064), (429, -14862), (430, -12360), (432, -8592), (434, -12864), (436,
  -14836), (438, -14508), (440, -11880), (441, -7986), (442, -1792), (444, -2604), (446, -11456),
  (448, -18008), (450, -22260), (452, -18008), (454, -11456), (456, -2604), (458, -1792), (459,
  -7986), (460, -11880), (462, -14508), (464, -14836), (466, -12864), (468, -8592), (470, -12360),
  (471, -14862), (472, -15064), (474, -16068), (476, -14772), (478, -11176), (480, -5280), (482,
  -7424), (483, -9336), (484, -8948), (486, -14532), (488, -17816), (490, -18800), (492, -11280),
  (494, -11800), (495, -10020), (497, -5940), (498, -9900), (500, -11560), (502, -10920), (504,
  -7980), (506, -13080), (508, -15880), (510, -16380), (510, -14580), (512, -14616), (514,
  -12352), (516, -7788), (518, -11264), (520, -12440), (522, -11316), (524, -7892), (525, -10440),
  (526, -10688), (528, -10704), (530, -18760), (532, -18312), (534, -15564), (536, -10516), (537,
  -9372), (538, -5928), (540, -4320), (542, -10752), (544, -14884), (546, -16716), (548, -16248),
  (549, -14514), (550, -10480), (552, -7248), (554, -12056), (556, -14564), (558, -14772), (560,
  -12680), (562, -8288), (564, -1596), (566, -2944), (567, -11298), (568, -17352), (570, -22140),
  (572, -18424), (574, -12408), (576, -4092), (578, -3816), (579, -8478), (580, -10840), (582,
  -14004), (584, -14868), (586, -13432), (588, -9696), (590, -14000), (591, -14970), (592,
  -13640), (594, -15180), (596, -14420), (598, -11360), (600, -6000), (602, -8680), (603, -9060),
  (604, -7140), (606, -13260), (608, -17080), (610, -18600), (612, -11616), (614, -12672), (616,
  -11428), (618, -7884), (618, -8244), (620, -10440), (622, -10336), (624, -7932), (626, -13568),
  (628, -16904), (630, -17940), (630, -12540), (632, -13112), (634, -11384), (636, -7356), (638,
  -11368), (640, -13080), (642, -12492), (644, -9604), (645, -10620), (646, -9336), (648, -9888),
  (650, -18480), (652, -18568), (654, -16356), (656, -11844), (657, -9168), (658, -4192), (660,
  -3120), (662, -10088), (664, -14756), (666, -17124), (668, -17192), (670, -14960), (670, -8360),
  (672, -5664), (674, -11008), (676, -14052), (678, -14796), (680, -13240), (682, -9384), (684,
  -3228), (686, -5112), (687, -11934), (688, -16456), (690, -21780), (692, -18600), (694, -13120),
  (696, -5340), (698, -5600), (699, -8730), (700, -9560), (702, -13260), (704, -14660), (706,
  -13760), (708, -10560), (710, -15400), (711, -14838), (712, -11976), (714, -14052), (716,
  -13828), (718, -11304), (720, -6480), (722, -9696), (724, -10612), (726, -9228), (726, -11748),
  (728, -16104), (730, -18160), (732, -11712), (734, -13304), (736, -12596), (738, -9588), (738,
  -6348), (740, -9080), (742, -9512), (744, -7644), (746, -13816), (748, -17688), (750, -19260),
  (752, -12328), (753, -12402), (754, -10176), (756, -6684), (758, -11232), (760, -13480), (762,
  -13428), (764, -11076), (765, -10560), (766, -7744), (768, -8832), (770, -17960), (772, -18584),
  (774, -16908), (776, -12932), (777, -8724), (778, -2216), (780, -1680), (782, -9184), (784,
  -14388), (786, -17292), (788, -17896), (790, -16200), (791, -6000), (792, -3840), (794, -9720),
  (796, -13300), (798, -14580), (800, -13560), (802, -10240), (804, -4620), (806, -7040), (807,
  -12330), (808, -15320), (810, -21180), (812, -18536), (814, -13592), (816, -6348), (818, -7144),
  (819, -8742), (820, -8040), (822, -12276), (824, -14212), (826, -13848), (828, -11184), (830,
  -16560), (831, -14466), (832, -10072), (834, -12684), (836, -12996), (838, -11008), (840,
  -6720), (842, -10472), (844, -11924), (846, -11076), (846, -9996), (848, -14888), (850, -17480),
  (852, -11568), (854, -13696), (856, -13524), (858, -11052), (860, -6280), (861, -8514), (862,
  -8448), (864, -7116), (866, -13824), (868, -18232), (870, -20340), (872, -13944), (873, -12486),
  (874, -8728), (876, -5772), (878, -10856), (880, -13640), (882, -14124), (884, -12308), (885,
  -10260), (886, -5912), (888, -7536), (890, -17200), (892, -18360), (894, -17220), (896, -13780),
  (897, -8040)]

/-- The table for `b = 4`: `(m, 60 L_b κ_b(n))` for `n = 2, …, L_b - 1`. -/
def tab4 : List (ℕ × ℤ) :=
  [(2, -2760), (4, -4820), (6, -6180), (8, -6840), (10, -6800), (12, -3984), (14, -3928), (15,
  -5940), (16, -6560), (18, -6480), (20, -5700), (22, -4220), (24, -2040), (26, -2620), (27,
  -4230), (28, -5140), (30, -7080), (32, -6244), (34, -4708), (36, -2472), (38, -2996), (39,
  -3858), (40, -4020), (42, -5904), (44, -7088), (46, -6880), (48, -5280), (50, -6440), (51,
  -5862), (52, -4584), (54, -5028), (56, -4772), (58, -3816), (60, -2160), (62, -3264), (64,
  -3668), (66, -3372), (66, -4452), (68, -6216), (70, -7280), (72, -5568), (74, -6616), (76,
  -6272), (78, -4536), (78, -4176), (80, -4500), (82, -4124), (84, -3048), (86, -4732), (88,
  -5716), (90, -6000), (90, -4200), (92, -4468), (94, -4036), (96, -2904), (98, -4532), (100,
  -5460), (102, -5688), (104, -5216), (105, -6120), (106, -5632), (108, -5136), (110, -7400),
  (112, -6888), (114, -5676), (116, -3764), (117, -3228), (118, -1992), (120, -1440), (122,
  -3648), (124, -5156), (126, -5964), (128, -6072), (129, -5826), (130, -4880), (132, -4272),
  (134, -6424), (136, -7184), (138, -6552), (140, -5220), (141, -3534), (142, -1148), (144,
  -1176), (146, -3964), (148, -6052), (150, -7440), (152, -6052), (154, -3964), (156, -1176),
  (158, -1148), (159, -3534), (160, -5220), (162, -6552), (164, -7184), (166, -6424), (168,
  -4272), (170, -4880), (171, -5826), (172, -6072), (174, -5964), (176, -5156), (178, -3648),
  (180, -1440), (182, -1992), (183, -3228), (184, -3764), (186, -5676), (188, -6888), (190,
  -7400), (192, -5136), (194, -5632), (195, -6120), (196, -5216), (198, -5688), (200, -5460),
  (202, -4532), (204, -2904), (206, -4036), (208, -4468), (210, -4200), (210, -6000), (212,
  -5716), (214, -4732), (216, -3048), (218, -4124), (220, -4500), (222, -4176), (222, -4536),
  (224, -6272), (226, -6616), (228, -5568), (230, -7280), (232, -6216), (234, -4452), (234,
  -3372), (236, -3668), (238, -3264), (240, -2160), (242, -3816), (244, -4772), (246, -5028),
  (248, -4584), (249, -5862), (250, -6440), (252, -5280), (254, -6880), (256, -7088), (258,
  -5904), (260, -4020), (261, -3858), (262, -2996), (264, -2472), (266, -4708), (268, -6244),
  (270, -7080), (272, -5140), (273, -4230), (274, -2620), (276, -2040), (278, -4220), (280,
  -5700), (282, -6480), (284, -6560), (285, -5940), (286, -3928), (288, -3984), (290, -6800),
  (292, -6840), (294, -6180), (296, -4820), (297, -2760)]

/-! ### The kernel computations -/

set_option maxRecDepth 100000 in
theorem check_two : check 2 41 5 41 tab2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_three : check 3 517 67 517 tab3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_four : check 4 173 23 173 tab4 = true := by decide +kernel

theorem Lb_two : Lb 2 = 41 := by decide +kernel

theorem Lb_three : Lb 3 = 517 := by decide +kernel

theorem Lb_four : Lb 4 = 173 := by decide +kernel

lemma aC_two : aC 2 = 5 / 41 := by decide +kernel

lemma aC_three : aC 3 = 67 / 517 := by decide +kernel

lemma aC_four : aC 4 = 23 / 173 := by decide +kernel

/-! ### From the check to `κ_b` -/

lemma of_check {b L : ℕ} {num den : ℤ} {tab : List (ℕ × ℤ)} (hb4 : b ≤ 4) (hden : 0 < den)
    (ha : aC b = num / den) (hc : check b L num den tab = true) {n : ℕ} (h2 : 2 ≤ n)
    (hn : n + 1 ≤ L) :
    kappa b n = (tab.getD (n - 2) (0, 0)).2 / (60 * den) ∧ (tab.getD (n - 2) (0, 0)).2 < 0 := by
  unfold check at hc
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hc
  have hmem : n ∈ List.range' 2 (L - 2) := by rw [List.mem_range'_1]; omega
  have h := hc.1 n hmem
  set e := tab.getD (n - 2) (0, 0)
  simp only [okN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h3⟩, hl⟩, hr⟩, hk⟩, hneg⟩ := h
  have hc1 : ((e.1 - 1 : ℕ) : ℚ) = (e.1 : ℚ) - 1 := by rw [Nat.cast_sub h0]; simp
  have hl' : Wn n b ((e.1 : ℤ) : ℚ) ≤ Wn n b (((e.1 : ℤ) : ℚ) - 1) := by
    have : ((Wf b e.1 n : ℤ) : ℚ) ≤ (Wf b (e.1 - 1) n : ℚ) := by exact_mod_cast hl
    rw [Wf_cast hb4, Wf_cast hb4, hc1] at this; push_cast; linarith
  have hr' : Wn n b ((e.1 : ℤ) : ℚ) ≤ Wn n b (((e.1 : ℤ) : ℚ) + 1) := by
    have : ((Wf b e.1 n : ℤ) : ℚ) ≤ (Wf b (e.1 + 1) n : ℚ) := by exact_mod_cast hr
    rw [Wf_cast hb4, Wf_cast hb4] at this; push_cast at this ⊢; linarith
  have h3' : (((e.1 : ℤ) : ℚ)) ≤ 3 * n := by push_cast; exact_mod_cast h3
  have hT := Tval_eq_of_local (by positivity) h3' hl' hr'
  push_cast at hT
  refine ⟨?_, hneg⟩
  unfold kappa
  rw [hT, ha]
  have hk' : (den : ℚ) * (60 * Wn n b e.1) - 60 * num * n * (n - 1) = e.2 := by
    rw [← Wf_cast hb4]; exact_mod_cast hk
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  field_simp
  linear_combination hk'

lemma sym_of_check {b L : ℕ} {num den : ℤ} {tab : List (ℕ × ℤ)}
    (hc : check b L num den tab = true) {n : ℕ} (h2 : 2 ≤ n) (hn : n + 1 ≤ L) :
    (tab.getD (n - 2) (0, 0)).2 = (tab.getD (L - 1 - n) (0, 0)).2 := by
  unfold check at hc
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hc
  have hmem : n ∈ List.range' 2 (L - 2) := by rw [List.mem_range'_1]; omega
  simpa using hc.2 n hmem

/-- The sign and symmetry statements of Theorem `thm:period`, from a passed check. -/
theorem small_of_check {b : ℕ} (hb2 : 2 ≤ b) (hb4 : b ≤ 4) {num den : ℤ} {tab : List (ℕ × ℤ)}
    (hden : 0 < den) (ha : aC b = num / den) (hc : check b (Lb b) num den tab = true) :
    (∀ n, 2 ≤ n → n % Lb b ≠ 0 → n % Lb b ≠ 1 → kappa b n < 0) ∧
      (∀ n n', 2 ≤ n → 2 ≤ n' → (n + n') % Lb b = 1 → kappa b n = kappa b n') := by
  have hL := Lb_pos b
  have zero := (thm_period_general hb2).2
  have hd60 : (0 : ℚ) < 60 * den := by
    have : (0 : ℚ) < den := by exact_mod_cast hden
    linarith
  constructor
  · intro n hn h0 h1
    rw [kappa_mod hb2]
    have hlt := Nat.mod_lt n hL
    obtain ⟨hk, hneg⟩ := of_check hb4 hden ha hc (n := n % Lb b) (by omega) (by omega)
    rw [hk]
    exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) hd60
  · intro n n' hn hn' hsum
    have hlt := Nat.mod_lt n hL
    have hlt' := Nat.mod_lt n' hL
    have hs : (n % Lb b + n' % Lb b) % Lb b = 1 := by rw [← Nat.add_mod]; exact hsum
    by_cases hr : n % Lb b = 0 ∨ n % Lb b = 1
    · have hr' : n' % Lb b = 0 ∨ n' % Lb b = 1 := by
        rcases hr with hr | hr <;> rw [hr] at hs
        · right; rw [zero_add, Nat.mod_eq_of_lt hlt'] at hs; exact hs
        · left
          by_contra hne
          rcases Nat.lt_or_ge (1 + n' % Lb b) (Lb b) with h | h
          · rw [Nat.mod_eq_of_lt h] at hs; omega
          · have : 1 + n' % Lb b = Lb b := by omega
            rw [this, Nat.mod_self] at hs; omega
      rw [zero n hn hr, zero n' hn' hr']
    · push Not at hr
      have hr' : n' % Lb b ≠ 0 ∧ n' % Lb b ≠ 1 := by
        constructor <;> intro h <;> rw [h] at hs
        · rw [add_zero, Nat.mod_eq_of_lt hlt] at hs; exact hr.2 hs
        · rcases Nat.lt_or_ge (n % Lb b + 1) (Lb b) with h' | h'
          · rw [Nat.mod_eq_of_lt h'] at hs; omega
          · have : n % Lb b + 1 = Lb b := by omega
            rw [this, Nat.mod_self] at hs; omega
      have hsum' : n % Lb b + n' % Lb b = Lb b + 1 := by
        have h4 : 4 ≤ n % Lb b + n' % Lb b := by omega
        have h5 : n % Lb b + n' % Lb b < 2 * Lb b := by omega
        rcases Nat.lt_or_ge (n % Lb b + n' % Lb b) (Lb b) with h | h
        · rw [Nat.mod_eq_of_lt h] at hs; omega
        · have := Nat.mod_eq_sub_mod h
          rw [this, Nat.mod_eq_of_lt (by omega)] at hs; omega
      rw [kappa_mod hb2 n, kappa_mod hb2 n']
      obtain ⟨hk, -⟩ := of_check hb4 hden ha hc (n := n % Lb b) (by omega) (by omega)
      obtain ⟨hk', -⟩ := of_check hb4 hden ha hc (n := n' % Lb b) (by omega) (by omega)
      rw [hk, hk', sym_of_check hc (n := n % Lb b) (by omega) (by omega)]
      congr 4
      omega

/-- **Theorem `thm:period`** for `b = 2, 3, 4` (upper-value form): `L_b = 41, 517, 173`, and
`κ_b(n) < 0` for every `n ≥ 2` with `n ≢ 0, 1 (mod L_b)`, and `κ_b(n) = κ_b(n')` whenever
`n, n' ≥ 2` and `n + n' ≡ 1 (mod L_b)`. -/
theorem thm_period_small :
    Lb 2 = 41 ∧ Lb 3 = 517 ∧ Lb 4 = 173 ∧
    ∀ b, (b = 2 ∨ b = 3 ∨ b = 4) →
      (∀ n, 2 ≤ n → n % Lb b ≠ 0 → n % Lb b ≠ 1 → kappa b n < 0) ∧
      (∀ n n', 2 ≤ n → 2 ≤ n' → (n + n') % Lb b = 1 → kappa b n = kappa b n') := by
  refine ⟨Lb_two, Lb_three, Lb_four, fun b hb => ?_⟩
  rcases hb with rfl | rfl | rfl
  · refine small_of_check (num := 5) (den := 41) le_rfl (by norm_num) (by norm_num) ?_ (tab := tab2) ?_
    · rw [aC_two]; norm_num
    · rw [Lb_two]; exact check_two
  · refine small_of_check (num := 67) (den := 517) (by norm_num) (by norm_num) (by norm_num) ?_
      (tab := tab3) ?_
    · rw [aC_three]; norm_num
    · rw [Lb_three]; exact check_three
  · refine small_of_check (num := 23) (den := 173) (by norm_num) le_rfl (by norm_num) ?_ (tab := tab4) ?_
    · rw [aC_four]; norm_num
    · rw [Lb_four]; exact check_four

end KNGaps.NewmanPeriodCheck
