import KuhnLean.War.PvAll

/-!
# Private values on a grid: kernel evaluations for Remark `rem:pvcomp` (x = 6, rule R)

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

namespace War.PvAll6R

open War.PvModel War.PvAll

theorem R66all_0 : cntP .R 6 allP (outer 6 6) =
    97 + cntP .R 6 allP ((outer 6 6).drop 50) := by
  rw [cntP_take_drop .R 6 allP (outer 6 6) 50,
    show cntP .R 6 allP ((outer 6 6).take 50) = 97 by decide +kernel]

theorem R66all_1 : cntP .R 6 allP ((outer 6 6).drop 50) =
    0 + cntP .R 6 allP ((outer 6 6).drop 449) := by
  rw [cntP_drop_split .R 6 allP (outer 6 6) (show 50 ≤ 449 by norm_num),
    show cntP .R 6 allP (((outer 6 6).drop 50).take (449 - 50)) = 0 by
      decide +kernel]

theorem R66all_2 : cntP .R 6 allP ((outer 6 6).drop 449) =
    26 + cntP .R 6 allP ((outer 6 6).drop 953) := by
  rw [cntP_drop_split .R 6 allP (outer 6 6) (show 449 ≤ 953 by norm_num),
    show cntP .R 6 allP (((outer 6 6).drop 449).take (953 - 449)) = 26 by
      decide +kernel]

theorem R66all_3 : cntP .R 6 allP ((outer 6 6).drop 953) =
    71 + cntP .R 6 allP ((outer 6 6).drop 1716) := by
  rw [cntP_drop_split .R 6 allP (outer 6 6) (show 953 ≤ 1716 by norm_num),
    show cntP .R 6 allP (((outer 6 6).drop 953).take (1716 - 953)) = 71 by
      decide +kernel]

theorem R66all_4 : cntP .R 6 allP ((outer 6 6).drop 1716) = 0 := by
  decide +kernel

/-- Rule R, x = 6, y = 6: the number of monotone pure equilibria. -/
theorem R66all : cntP .R 6 allP (outer 6 6) = 194 := by
  rw [R66all_0, R66all_1, R66all_2, R66all_3, R66all_4]

theorem R66bad_0 : cntP .R 6 (badP 0) (outer 6 6) =
    0 + cntP .R 6 (badP 0) ((outer 6 6).drop 50) := by
  rw [cntP_take_drop .R 6 (badP 0) (outer 6 6) 50,
    show cntP .R 6 (badP 0) ((outer 6 6).take 50) = 0 by decide +kernel]

theorem R66bad_1 : cntP .R 6 (badP 0) ((outer 6 6).drop 50) =
    0 + cntP .R 6 (badP 0) ((outer 6 6).drop 449) := by
  rw [cntP_drop_split .R 6 (badP 0) (outer 6 6) (show 50 ≤ 449 by norm_num),
    show cntP .R 6 (badP 0) (((outer 6 6).drop 50).take (449 - 50)) = 0 by
      decide +kernel]

theorem R66bad_2 : cntP .R 6 (badP 0) ((outer 6 6).drop 449) =
    0 + cntP .R 6 (badP 0) ((outer 6 6).drop 953) := by
  rw [cntP_drop_split .R 6 (badP 0) (outer 6 6) (show 449 ≤ 953 by norm_num),
    show cntP .R 6 (badP 0) (((outer 6 6).drop 449).take (953 - 449)) = 0 by
      decide +kernel]

theorem R66bad_3 : cntP .R 6 (badP 0) ((outer 6 6).drop 953) =
    0 + cntP .R 6 (badP 0) ((outer 6 6).drop 1716) := by
  rw [cntP_drop_split .R 6 (badP 0) (outer 6 6) (show 953 ≤ 1716 by norm_num),
    show cntP .R 6 (badP 0) (((outer 6 6).drop 953).take (1716 - 953)) = 0 by
      decide +kernel]

theorem R66bad_4 : cntP .R 6 (badP 0) ((outer 6 6).drop 1716) = 0 := by
  decide +kernel

/-- Rule R, x = 6, y = 6: the number of monotone pure equilibria without a conceding bidder. -/
theorem R66bad : cntP .R 6 (badP 0) (outer 6 6) = 0 := by
  rw [R66bad_0, R66bad_1, R66bad_2, R66bad_3, R66bad_4]

theorem R67bad_0 : cntP .R 7 (badP 0) (outer 6 7) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 1) := by
  rw [cntP_take_drop .R 7 (badP 0) (outer 6 7) 1,
    show cntP .R 7 (badP 0) ((outer 6 7).take 1) = 0 by decide +kernel]

theorem R67bad_1 : cntP .R 7 (badP 0) ((outer 6 7).drop 1) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 37) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 1 ≤ 37 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 1).take (37 - 1)) = 0 by
      decide +kernel]

theorem R67bad_2 : cntP .R 7 (badP 0) ((outer 6 7).drop 37) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 138) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 37 ≤ 138 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 37).take (138 - 37)) = 0 by
      decide +kernel]

theorem R67bad_3 : cntP .R 7 (badP 0) ((outer 6 7).drop 138) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 343) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 138 ≤ 343 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 138).take (343 - 138)) = 0 by
      decide +kernel]

theorem R67bad_4 : cntP .R 7 (badP 0) ((outer 6 7).drop 343) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 752) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 343 ≤ 752 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 343).take (752 - 343)) = 0 by
      decide +kernel]

theorem R67bad_5 : cntP .R 7 (badP 0) ((outer 6 7).drop 752) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 1005) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 752 ≤ 1005 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 752).take (1005 - 752)) = 0 by
      decide +kernel]

theorem R67bad_6 : cntP .R 7 (badP 0) ((outer 6 7).drop 1005) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 1716) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 1005 ≤ 1716 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 1005).take (1716 - 1005)) = 0 by
      decide +kernel]

theorem R67bad_7 : cntP .R 7 (badP 0) ((outer 6 7).drop 1716) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 1926) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 1716 ≤ 1926 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 1716).take (1926 - 1716)) = 0 by
      decide +kernel]

theorem R67bad_8 : cntP .R 7 (badP 0) ((outer 6 7).drop 1926) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 2541) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 1926 ≤ 2541 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 1926).take (2541 - 1926)) = 0 by
      decide +kernel]

theorem R67bad_9 : cntP .R 7 (badP 0) ((outer 6 7).drop 2541) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 3430) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 2541 ≤ 3430 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 2541).take (3430 - 2541)) = 0 by
      decide +kernel]

theorem R67bad_10 : cntP .R 7 (badP 0) ((outer 6 7).drop 3430) =
    0 + cntP .R 7 (badP 0) ((outer 6 7).drop 3432) := by
  rw [cntP_drop_split .R 7 (badP 0) (outer 6 7) (show 3430 ≤ 3432 by norm_num),
    show cntP .R 7 (badP 0) (((outer 6 7).drop 3430).take (3432 - 3430)) = 0 by
      decide +kernel]

theorem R67bad_11 : cntP .R 7 (badP 0) ((outer 6 7).drop 3432) = 0 := by
  decide +kernel

/-- Rule R, x = 6, y = 7: the number of monotone pure equilibria without a conceding bidder. -/
theorem R67bad : cntP .R 7 (badP 0) (outer 6 7) = 0 := by
  rw [R67bad_0, R67bad_1, R67bad_2, R67bad_3, R67bad_4, R67bad_5, R67bad_6, R67bad_7, R67bad_8,
    R67bad_9, R67bad_10, R67bad_11]

end War.PvAll6R
