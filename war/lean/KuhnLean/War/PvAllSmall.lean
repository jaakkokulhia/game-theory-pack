import KuhnLean.War.PvAll

/-!
# Private values on a grid: kernel evaluations for Remark `rem:pvcomp` (x ≤ 4)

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

namespace War.PvAllSmall

open War.PvModel War.PvAll

/-- Rule R, x = 1, y = 1: the number of monotone pure equilibria. -/
theorem R11all : cntP .R 1 allP (outer 1 1) = 5 := by
  decide +kernel

/-- Rule R, x = 2, y = 2: the number of monotone pure equilibria. -/
theorem R22all : cntP .R 2 allP (outer 2 2) = 9 := by
  decide +kernel

/-- Rule R, x = 3, y = 3: the number of monotone pure equilibria. -/
theorem R33all : cntP .R 3 allP (outer 3 3) = 17 := by
  decide +kernel

/-- Rule R, x = 4, y = 4: the number of monotone pure equilibria. -/
theorem R44all : cntP .R 4 allP (outer 4 4) = 34 := by
  decide +kernel

/-- Rule R, x = 4, y = 4: the number of monotone pure equilibria without a conceding bidder. -/
theorem R44bad : cntP .R 4 (badP 0) (outer 4 4) = 0 := by
  decide +kernel

/-- Rule R, x = 4, y = 5: the number of monotone pure equilibria without a conceding bidder. -/
theorem R45bad : cntP .R 5 (badP 0) (outer 4 5) = 0 := by
  decide +kernel

/-- Rule N, x = 1, y = 1: the number of monotone pure equilibria. -/
theorem N11all : cntP .N 1 allP (outer 1 1) = 5 := by
  decide +kernel

/-- Rule N, x = 2, y = 2: the number of monotone pure equilibria. -/
theorem N22all : cntP .N 2 allP (outer 2 2) = 10 := by
  decide +kernel

/-- Rule N, x = 2, y = 2: the number of monotone pure equilibria without a conceding bidder. -/
theorem N22bad : cntP .N 2 (badP 2) (outer 2 2) = 0 := by
  decide +kernel

/-- Rule N, x = 2, y = 3: the number of monotone pure equilibria without a conceding bidder. -/
theorem N23bad : cntP .N 3 (badP 2) (outer 2 3) = 0 := by
  decide +kernel

/-- Rule N, x = 3, y = 3: the number of monotone pure equilibria. -/
theorem N33all : cntP .N 3 allP (outer 3 3) = 24 := by
  decide +kernel

/-- Rule N, x = 3, y = 3: the number of monotone pure equilibria without a conceding bidder. -/
theorem N33bad : cntP .N 3 (badP 2) (outer 3 3) = 0 := by
  decide +kernel

/-- Rule N, x = 3, y = 4: the number of monotone pure equilibria without a conceding bidder. -/
theorem N34bad : cntP .N 4 (badP 2) (outer 3 4) = 0 := by
  decide +kernel

/-- Rule N, x = 4, y = 4: the number of monotone pure equilibria. -/
theorem N44all : cntP .N 4 allP (outer 4 4) = 60 := by
  decide +kernel

/-- Rule N, x = 4, y = 4: the number of monotone pure equilibria without a conceding bidder. -/
theorem N44bad : cntP .N 4 (badP 2) (outer 4 4) = 0 := by
  decide +kernel

/-- Rule N, x = 4, y = 5: the number of monotone pure equilibria without a conceding bidder. -/
theorem N45bad : cntP .N 5 (badP 2) (outer 4 5) = 0 := by
  decide +kernel

end War.PvAllSmall
