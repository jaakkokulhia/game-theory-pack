import KuhnLean.Kuhn.Bet1
open Kuhn Finset

def ind (a b c : ℕ) : ℚ := if a < c ∧ c ≤ b then 1 else 0
def blk (n p q s : ℕ) : First ℚ :=
  ⟨fun c => ind 0 p c + ind (p+q+s) n c, ind (p+q) (p+q+s), ind p (p+q)⟩

-- y_n best reply to x, and x best reply to y_n
def brY (n : ℕ) (x : First ℚ) : Bool :=
  (List.range n).all fun i => let d := i+1; let y := yn n (1:ℚ)
    (decide (0 < y.call d) → decide (zz n 1 x d ≤ 0)) && (decide (y.call d < 1) → decide (0 ≤ zz n 1 x d)) &&
    (decide (0 < y.bet d) → decide (ww n 1 x d ≤ 0)) && (decide (y.bet d < 1) → decide (0 ≤ ww n 1 x d))
def brX (n : ℕ) (x : First ℚ) : Bool :=
  (List.range n).all fun i => let c := i+1; let y := yn n (1:ℚ)
    (decide (0 < x.bet c) → decide (Mx n 1 y c ≤ WB n 1 y c)) && (decide (0 < x.call c) → decide (Mx n 1 y c ≤ WK n 1 y c)) &&
    (decide (0 < x.fold c) → decide (Mx n 1 y c ≤ WF n 1 y c))

def blocks (n : ℕ) : ℕ × ℕ × ℕ :=
  let l := n / 18
  if n % 18 = 1 then (2*l, 4*l+1, 6*l) else if n % 18 = 11 then (2*l+1, 4*l+3, 6*l+4) else (2*l+1, 4*l+4, 6*l+5)

#eval [19, 37, 55, 11, 29, 47, 13, 31, 49].map fun n =>
  let (p,q,s) := blocks n; (n, brX n (blk n p q s), brY n (blk n p q s))
-- x_n facts for r = 11, 15 with P = 2l+1
#eval [11, 29, 47, 15, 33, 51].map fun n => let P := 2*(n/18)+1; let x := xn n (1:ℚ)
  (n, x.bet P, x.fold (P+1), (List.range P).all fun i => decide (0 < zz n 1 x (i+1)) && decide (ww n 1 x (i+1) < 0))
