import KFull.Reduction

/-! Integer checks for the endpoints of the log series and rational evaluation
of the integrated pivot. The series remainder inequality is in the paper. -/
namespace KFull.Rates
open Reduction

def scale : Nat := 10000000000000

/-- At scale 10^13, take floors of the 13 positive terms individually. -/
def partialSum (a b : Nat) : Nat :=
  ((List.range 13).map fun i =>
    (2*scale*a^(2*i+1)) / ((2*i+1)*b^(2*i+1))).sum

/-- If y=a/b the geometric remainder bound is 2y^27 / (27(1-y²)). -/
def tail (a b : Nat) : Nat := (2*scale*a^27) / (27*b^25*(b*b-a*a)) + 1

def enclosure (num den : Nat) : Nat × Nat :=
  let a := num-den
  let b := num+den
  let s := partialSum a b
  (s, s + 13 + tail a b)

/-- Log(num / den), removing e copies of log 2 before expansion. -/
def check (num den e floor : Nat) : Bool :=
  let l := den * 2^e
  let x := enclosure num l
  let y := enclosure 2 1
  decide (0 < l ∧ l ≤ num ∧ num ≤ 2*l ∧
    floor*100000 < x.1 + e*y.1 ∧ x.2 + e*y.2 < (floor+1)*100000)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem log_endpoints :
    check 2 1 0 69314718 ∧ check 3 1 1 109861228 ∧ check 5 1 2 160943791 ∧
    check 11 1 3 239789527 ∧ check 17 1 4 283321334 ∧ check 19 1 4 294443897 ∧
    check 100 1 6 460517018 ∧ check 15707963 2500000 2 183787704 ∧
    check 49682369541 10000000000 2 160306503 ∧ check 2087 1000 1 73572762 := by decide

def short : Rat := (2*69314719-109861228)/400000000
def long : Rat := (2*69314719+109861229)/400000000

/-- Location of the breakpoints, squared log argument and directed rounding. -/
def row (c d w a b u s g : Rat) : Prop :=
  0 < w ∧ 4*w ≤ 3*d ∧ d ≤ c ∧ 2*c-d ≤ 4*w ∧
  (d*(2*c-d))^2*b = 24*w^4*a ∧
  mass*g < w*(u/200000000-s)+2*w-17*c/36

/-- Each row couples the rational breakpoint identity with the integer
log enclosure used in its gain inequality. -/
def certified (c d w : Rat) (a b e u : Nat) (s : Rat) (g : Nat) : Prop :=
  check a b e u ∧ row c d w a b u s (g/100000000 : Rat)

theorem gain_table :
    certified 1 1 (436/1000) 488281250 423474483 0 14239831 short 31262342 ∧
    certified 1 1 (331/1000) 125000000000 36010838163 1 124449378 long 14878602 ∧
    certified 3 2 (1233/1000) 8000000000000 6933835930563 0 14302835 short 82082528 ∧
    certified 3 2 1 8 3 1 98082925 long 35414709 ∧
    certified 5 4 (2135/1000) 38400000000 33243864241 0 14418724 short 149420226 ∧
    certified 5 4 (1622/1000) 1500000000000 432596913841 1 124341400 long 69156625 ∧
    certified 6 5 (2578/1000) 9570312500000 8281956100323 0 14458667 short 181849129 ∧
    certified 6 5 (1959/1000) 153125000000000 44183386373283 1 124290573 long 84921635 ∧
    certified 7 6 (3020/1000) 600000000 519885601 0 14332086 short 213938527 ∧
    certified 7 6 (2294/1000) 6000000000000 1730827040881 1 124316011 long 100428661 ∧
    certified (7/2) (5/2) (1462/1000) 329589843750 285541678321 0 14346098 short 99465213 ∧
    certified (9/2) (7/2) (1453/1000) 46320312500000 13371610325043 1 124244675 long 61121364 ∧
    certified 2 1 (3/4) 32 27 0 16989903 long 12001123 := by
  unfold certified
  unfold row short long mass
  repeat' first | decide | constructor | grind

theorem real_root :
    8 * 1000^6 < (2087^3 - 3*2087*1000^2)^2 ∧ 3*2087*1000^2 < 2087^3 := by decide

theorem cubic_bounds :
    173205^2 < 3*100000^2 ∧ 3*1000000^2 < 1732051^2 ∧
    3732051*100000^3 < 155114^3*1000000 ∧ 26795*100000^3 < 64470^3*100000 ∧
    3*155114*250061*100000+4*100000^3 < 250061^3 ∧
    3*64470*198681*100000+4*100000^3 < 198681^3 ∧
    250061*198681 = 49682369541 := by decide

end KFull.Rates
