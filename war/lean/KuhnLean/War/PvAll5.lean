import KuhnLean.War.PvAll

/-!
# Private values on a grid: kernel evaluations for Remark `rem:pvcomp` (x = 5)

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

namespace War.PvAll5

open War.PvModel War.PvAll

/-- Rule R, x = 5, y = 5: the number of monotone pure equilibria. -/
theorem R55all : cntP .R 5 allP (outer 5 5) = 76 := by
  decide +kernel

/-- Rule R, x = 5, y = 5: the number of monotone pure equilibria without a conceding bidder. -/
theorem R55bad : cntP .R 5 (badP 0) (outer 5 5) = 0 := by
  decide +kernel

theorem R56bad_0 : cntP .R 6 (badP 0) (outer 5 6) =
    0 + cntP .R 6 (badP 0) ((outer 5 6).drop 210) := by
  rw [cntP_take_drop .R 6 (badP 0) (outer 5 6) 210,
    show cntP .R 6 (badP 0) ((outer 5 6).take 210) = 0 by decide +kernel]

theorem R56bad_1 : cntP .R 6 (badP 0) ((outer 5 6).drop 210) =
    0 + cntP .R 6 (badP 0) ((outer 5 6).drop 867) := by
  rw [cntP_drop_split .R 6 (badP 0) (outer 5 6) (show 210 ≤ 867 by norm_num),
    show cntP .R 6 (badP 0) (((outer 5 6).drop 210).take (867 - 210)) = 0 by
      decide +kernel]

theorem R56bad_2 : cntP .R 6 (badP 0) ((outer 5 6).drop 867) =
    0 + cntP .R 6 (badP 0) ((outer 5 6).drop 924) := by
  rw [cntP_drop_split .R 6 (badP 0) (outer 5 6) (show 867 ≤ 924 by norm_num),
    show cntP .R 6 (badP 0) (((outer 5 6).drop 867).take (924 - 867)) = 0 by
      decide +kernel]

theorem R56bad_3 : cntP .R 6 (badP 0) ((outer 5 6).drop 924) = 0 := by
  decide +kernel

/-- Rule R, x = 5, y = 6: the number of monotone pure equilibria without a conceding bidder. -/
theorem R56bad : cntP .R 6 (badP 0) (outer 5 6) = 0 := by
  rw [R56bad_0, R56bad_1, R56bad_2, R56bad_3]

/-- Rule N, x = 5, y = 5: the number of monotone pure equilibria. -/
theorem N55all : cntP .N 5 allP (outer 5 5) = 160 := by
  decide +kernel

/-- Rule N, x = 5, y = 5: the number of monotone pure equilibria without a conceding bidder. -/
theorem N55bad : cntP .N 5 (badP 2) (outer 5 5) = 0 := by
  decide +kernel

theorem N56bad_0 : cntP .N 6 (badP 2) (outer 5 6) =
    0 + cntP .N 6 (badP 2) ((outer 5 6).drop 140) := by
  rw [cntP_take_drop .N 6 (badP 2) (outer 5 6) 140,
    show cntP .N 6 (badP 2) ((outer 5 6).take 140) = 0 by decide +kernel]

theorem N56bad_1 : cntP .N 6 (badP 2) ((outer 5 6).drop 140) =
    0 + cntP .N 6 (badP 2) ((outer 5 6).drop 712) := by
  rw [cntP_drop_split .N 6 (badP 2) (outer 5 6) (show 140 ≤ 712 by norm_num),
    show cntP .N 6 (badP 2) (((outer 5 6).drop 140).take (712 - 140)) = 0 by
      decide +kernel]

theorem N56bad_2 : cntP .N 6 (badP 2) ((outer 5 6).drop 712) =
    0 + cntP .N 6 (badP 2) ((outer 5 6).drop 924) := by
  rw [cntP_drop_split .N 6 (badP 2) (outer 5 6) (show 712 ≤ 924 by norm_num),
    show cntP .N 6 (badP 2) (((outer 5 6).drop 712).take (924 - 712)) = 0 by
      decide +kernel]

theorem N56bad_3 : cntP .N 6 (badP 2) ((outer 5 6).drop 924) = 0 := by
  decide +kernel

/-- Rule N, x = 5, y = 6: the number of monotone pure equilibria without a conceding bidder. -/
theorem N56bad : cntP .N 6 (badP 2) (outer 5 6) = 0 := by
  rw [N56bad_0, N56bad_1, N56bad_2, N56bad_3]

end War.PvAll5
