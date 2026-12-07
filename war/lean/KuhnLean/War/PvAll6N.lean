import KuhnLean.War.PvAll

/-!
# Private values on a grid: kernel evaluations for Remark `rem:pvcomp` (x = 6, rule N)

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*.

The counts `cntP` of `War.PvAll`, evaluated by the kernel (`decide +kernel`): with the test `allP`
the number of pure equilibria with nondecreasing bidding functions, and with the test `badP c`
(`c = 0` under rule R, `c = 2` under rule N) the number of those in which neither bidder concedes.
Larger cases are split into blocks of consecutive lists of `outer x y` (`cntP_take_drop`,
`cntP_drop_split`), so that each kernel evaluation stays small; the block boundaries and the
numbers in the statements were written by a script, and the kernel checks every one of them.
Elaboration is sequential (`Elab.async false`), so that only one evaluation runs at a time.
-/

set_option Elab.async false

namespace War.PvAll6N

open War.PvModel War.PvAll

theorem N66all_0 : cntP .N 6 allP (outer 6 6) =
    209 + cntP .N 6 allP ((outer 6 6).drop 49) := by
  rw [cntP_take_drop .N 6 allP (outer 6 6) 49,
    show cntP .N 6 allP ((outer 6 6).take 49) = 209 by decide +kernel]

theorem N66all_1 : cntP .N 6 allP ((outer 6 6).drop 49) =
    0 + cntP .N 6 allP ((outer 6 6).drop 349) := by
  rw [cntP_drop_split .N 6 allP (outer 6 6) (show 49 ≤ 349 by norm_num),
    show cntP .N 6 allP (((outer 6 6).drop 49).take (349 - 49)) = 0 by
      decide +kernel]

theorem N66all_2 : cntP .N 6 allP ((outer 6 6).drop 349) =
    73 + cntP .N 6 allP ((outer 6 6).drop 924) := by
  rw [cntP_drop_split .N 6 allP (outer 6 6) (show 349 ≤ 924 by norm_num),
    show cntP .N 6 allP (((outer 6 6).drop 349).take (924 - 349)) = 73 by
      decide +kernel]

theorem N66all_3 : cntP .N 6 allP ((outer 6 6).drop 924) =
    65 + cntP .N 6 allP ((outer 6 6).drop 1560) := by
  rw [cntP_drop_split .N 6 allP (outer 6 6) (show 924 ≤ 1560 by norm_num),
    show cntP .N 6 allP (((outer 6 6).drop 924).take (1560 - 924)) = 65 by
      decide +kernel]

theorem N66all_4 : cntP .N 6 allP ((outer 6 6).drop 1560) =
    71 + cntP .N 6 allP ((outer 6 6).drop 1716) := by
  rw [cntP_drop_split .N 6 allP (outer 6 6) (show 1560 ≤ 1716 by norm_num),
    show cntP .N 6 allP (((outer 6 6).drop 1560).take (1716 - 1560)) = 71 by
      decide +kernel]

theorem N66all_5 : cntP .N 6 allP ((outer 6 6).drop 1716) = 0 := by
  decide +kernel

/-- Rule N, x = 6, y = 6: the number of monotone pure equilibria. -/
theorem N66all : cntP .N 6 allP (outer 6 6) = 418 := by
  rw [N66all_0, N66all_1, N66all_2, N66all_3, N66all_4, N66all_5]

theorem N66bad_0 : cntP .N 6 (badP 2) (outer 6 6) =
    0 + cntP .N 6 (badP 2) ((outer 6 6).drop 49) := by
  rw [cntP_take_drop .N 6 (badP 2) (outer 6 6) 49,
    show cntP .N 6 (badP 2) ((outer 6 6).take 49) = 0 by decide +kernel]

theorem N66bad_1 : cntP .N 6 (badP 2) ((outer 6 6).drop 49) =
    0 + cntP .N 6 (badP 2) ((outer 6 6).drop 349) := by
  rw [cntP_drop_split .N 6 (badP 2) (outer 6 6) (show 49 ≤ 349 by norm_num),
    show cntP .N 6 (badP 2) (((outer 6 6).drop 49).take (349 - 49)) = 0 by
      decide +kernel]

theorem N66bad_2 : cntP .N 6 (badP 2) ((outer 6 6).drop 349) =
    0 + cntP .N 6 (badP 2) ((outer 6 6).drop 924) := by
  rw [cntP_drop_split .N 6 (badP 2) (outer 6 6) (show 349 ≤ 924 by norm_num),
    show cntP .N 6 (badP 2) (((outer 6 6).drop 349).take (924 - 349)) = 0 by
      decide +kernel]

theorem N66bad_3 : cntP .N 6 (badP 2) ((outer 6 6).drop 924) =
    0 + cntP .N 6 (badP 2) ((outer 6 6).drop 1560) := by
  rw [cntP_drop_split .N 6 (badP 2) (outer 6 6) (show 924 ≤ 1560 by norm_num),
    show cntP .N 6 (badP 2) (((outer 6 6).drop 924).take (1560 - 924)) = 0 by
      decide +kernel]

theorem N66bad_4 : cntP .N 6 (badP 2) ((outer 6 6).drop 1560) =
    0 + cntP .N 6 (badP 2) ((outer 6 6).drop 1716) := by
  rw [cntP_drop_split .N 6 (badP 2) (outer 6 6) (show 1560 ≤ 1716 by norm_num),
    show cntP .N 6 (badP 2) (((outer 6 6).drop 1560).take (1716 - 1560)) = 0 by
      decide +kernel]

theorem N66bad_5 : cntP .N 6 (badP 2) ((outer 6 6).drop 1716) = 0 := by
  decide +kernel

/-- Rule N, x = 6, y = 6: the number of monotone pure equilibria without a conceding bidder. -/
theorem N66bad : cntP .N 6 (badP 2) (outer 6 6) = 0 := by
  rw [N66bad_0, N66bad_1, N66bad_2, N66bad_3, N66bad_4, N66bad_5]

theorem N67bad_0 : cntP .N 7 (badP 2) (outer 6 7) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 1) := by
  rw [cntP_take_drop .N 7 (badP 2) (outer 6 7) 1,
    show cntP .N 7 (badP 2) ((outer 6 7).take 1) = 0 by decide +kernel]

theorem N67bad_1 : cntP .N 7 (badP 2) ((outer 6 7).drop 1) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 37) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 1 ≤ 37 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 1).take (37 - 1)) = 0 by
      decide +kernel]

theorem N67bad_2 : cntP .N 7 (badP 2) ((outer 6 7).drop 37) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 128) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 37 ≤ 128 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 37).take (128 - 37)) = 0 by
      decide +kernel]

theorem N67bad_3 : cntP .N 7 (badP 2) ((outer 6 7).drop 128) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 332) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 128 ≤ 332 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 128).take (332 - 128)) = 0 by
      decide +kernel]

theorem N67bad_4 : cntP .N 7 (badP 2) ((outer 6 7).drop 332) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 561) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 332 ≤ 561 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 332).take (561 - 332)) = 0 by
      decide +kernel]

theorem N67bad_5 : cntP .N 7 (badP 2) ((outer 6 7).drop 561) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 876) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 561 ≤ 876 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 561).take (876 - 561)) = 0 by
      decide +kernel]

theorem N67bad_6 : cntP .N 7 (badP 2) ((outer 6 7).drop 876) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 1326) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 876 ≤ 1326 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 876).take (1326 - 876)) = 0 by
      decide +kernel]

theorem N67bad_7 : cntP .N 7 (badP 2) ((outer 6 7).drop 1326) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 1755) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 1326 ≤ 1755 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 1326).take (1755 - 1326)) = 0 by
      decide +kernel]

theorem N67bad_8 : cntP .N 7 (badP 2) ((outer 6 7).drop 1755) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 2216) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 1755 ≤ 2216 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 1755).take (2216 - 1755)) = 0 by
      decide +kernel]

theorem N67bad_9 : cntP .N 7 (badP 2) ((outer 6 7).drop 2216) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 2988) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 2216 ≤ 2988 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 2216).take (2988 - 2216)) = 0 by
      decide +kernel]

theorem N67bad_10 : cntP .N 7 (badP 2) ((outer 6 7).drop 2988) =
    0 + cntP .N 7 (badP 2) ((outer 6 7).drop 3432) := by
  rw [cntP_drop_split .N 7 (badP 2) (outer 6 7) (show 2988 ≤ 3432 by norm_num),
    show cntP .N 7 (badP 2) (((outer 6 7).drop 2988).take (3432 - 2988)) = 0 by
      decide +kernel]

theorem N67bad_11 : cntP .N 7 (badP 2) ((outer 6 7).drop 3432) = 0 := by
  decide +kernel

/-- Rule N, x = 6, y = 7: the number of monotone pure equilibria without a conceding bidder. -/
theorem N67bad : cntP .N 7 (badP 2) (outer 6 7) = 0 := by
  rw [N67bad_0, N67bad_1, N67bad_2, N67bad_3, N67bad_4, N67bad_5, N67bad_6, N67bad_7, N67bad_8,
    N67bad_9, N67bad_10, N67bad_11]

end War.PvAll6N
