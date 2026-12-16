import KFull.Fee
namespace KFull
open Reduction

inductive Base where
  | Z | G | E
  deriving DecidableEq

def debt (k : Rat) : Rat :=
  if k < 6 then 3030790/100000000
  else if k < 7 then 2517312/100000000 else 2153207/100000000

def D : Rat := step-1/12
def slope (k : Rat) := D*k-debt k
def rate (k : Rat) := step-debt k/k

theorem data :
    step ≤ (31262342+14878602)/400000000 ∧
    5*step-debt 5 ≤ (149420226+69156625)/400000000 ∧
    6*step-debt 6 ≤ (181849129+84921635)/400000000 ∧
    7*step-debt 7 ≤ (213938527+100428661)/400000000 ∧
    D = 1921/60000 := by
  unfold D step debt
  grind

theorem debt_order (k l : Rat) (h : k ≤ l) :
    0 < debt l ∧ debt l ≤ debt k ∧ debt k < D := by
  unfold debt D step
  grind

theorem slope_pos {k : Rat} (h : 5 ≤ k) :
    0 < slope k ∧ D*(k-1) < slope k := by
  have := debt_order k k (by grind)
  unfold slope D step at *
  grind

theorem rate_spec (k : Rat) (h : 5 ≤ k) :
    1/12 < rate k ∧ rate k < step ∧ k*rate k = k*step-debt k ∧
    k*(rate k-1/12) = slope k := by
  have a := (slope_pos h).1
  have b := (debt_order k k (by grind)).1
  have c := Rat.div_mul_cancel (a := debt k) (show k ≠ 0 by grind)
  have f := (Rat.div_lt_iff (show 0 < k by grind)).2
    (show debt k < D*k by unfold slope at a; grind)
  have g : 0 < debt k/k := (Rat.lt_div_iff (by grind)).2 (by grind)
  unfold slope rate D at *
  grind

theorem good (k m gain : Rat) (hk : 5 ≤ k) (hm : k ≤ m)
    (hg : k*step-debt k+(m-k)*step ≤ gain) :
    m*rate k ≤ gain := by
  obtain ⟨_, a, b, _⟩ := rate_spec k hk
  have := Rat.mul_le_mul_of_nonneg_left (show rate k ≤ step by grind)
    (show 0 ≤ m-k by grind)
  grind

theorem slope_order (k l : Rat) (hk : 5 ≤ k) (hl : k < l) :
    l*slope k < k*slope l := by
  obtain ⟨a, b, _⟩ := debt_order k l (by grind)
  have := Rat.mul_pos (show 0 < l-k by grind) a
  have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ l by grind)
  unfold slope
  grind

def arch : Base → Rat
  | .Z => 36786382/100000000
  | _ => 40076626/100000000
def dyadic : Base → Rat → Rat
  | .G, k => if k < 6 then 77/184 else 59/184
  | _, _ => 7/92
def ternary : Base → Rat
  | .E => 7/23
  | _ => 5/46

def budget (r : Base) (k : Rat) :=
  arch r + fee + (1/4 + ternary r)*logThree + dyadic r k*logTwo

def cap (r : Base) (k : Rat) := budget r k*k/slope k

theorem budget_order (r : Base) (k l : Rat) (h : k ≤ l) :
    0 < budget r l ∧ budget r l ≤ budget r k := by
  cases r <;> simp only [budget, arch, fee, ternary, dyadic, logThree, logTwo] <;> grind

theorem cap_strict (r : Base) (k l : Rat) (hk : 5 ≤ k) (hl : k < l) :
    cap r l < cap r k := by
  have sl := (slope_pos (show 5 ≤ l by grind)).1
  have sk := (slope_pos hk).1
  obtain ⟨pos, le⟩ := budget_order r k l (by grind)
  have a := Rat.mul_lt_mul_of_pos_left (slope_order k l hk hl) pos
  have b := Rat.mul_le_mul_of_nonneg_left le
    (show 0 ≤ k*slope l from Rat.mul_nonneg (by grind) (by grind))
  have c := Rat.div_mul_cancel (a := budget r k*k) (show slope k ≠ 0 by grind)
  unfold cap
  apply (Rat.div_lt_iff sl).2
  apply Classical.byContradiction; intro hn
  have d := Rat.mul_le_mul_of_nonneg_left
    (show budget r k*k/slope k * slope l ≤ budget r l*l by grind) (show 0 ≤ slope k by grind)
  have e := congrArg (fun x => x * slope l) c
  grind

/-- Elimination of the mean height of the marks and the finite corrections. -/
theorem master {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (h p correction total loss target archBound t f : R)
    (hp : 12*(p+correction) ≤ h+3*t+12*archBound)
    (hg : total < p+f)
    (hl : target ≤ total+correction+loss) :
    12*target-h < 12*(archBound+f+loss)+3*t := by grind

theorem collect (r : Base) (k q a t u : Rat) (h : 5 ≤ k)
    (ha : a ≤ arch r) (ht : t ≤ dyadic r k * logTwo)
    (hu : u ≤ ternary r * logThree)
    (hm : (rate k-1/12)*q < a + fee + logThree/4 + t + u) :
    q < cap r k := by
  have c := (rate_spec k h).2.2.2
  have b : (rate k-1/12)*q < budget r k := by
    unfold budget logThree at *
    grind
  have := Rat.mul_lt_mul_of_pos_left b (show 0 < k by grind)
  have := congrArg (fun x => x*q) c
  exact (Rat.lt_div_iff (slope_pos h).1).2 (by grind)

def beta : Base → Rat
  | .Z => 69/100 | .G => 345/1000 | .E => 549/1000
def cutoff : Base → Rat
  | .Z => 22 | .G => 68 | .E => 42
def constant : Base → Rat
  | .Z => 330 | .G => 1594 | .E => 955

theorem tail_data (r : Base) :
    0 < beta r ∧ 0 < constant r ∧ 0 < D ∧
    budget r 5 < D * beta r * cutoff r ∧ budget r 5 * cutoff r < constant r * D ∧
    beta r ≤ (match r with
      | .Z => logLower | .G => logLower/2 | .E => 109861228/200000000) := by
  cases r <;> simp only [budget, arch, fee, ternary, dyadic, logThree, logTwo,
    constant, D, step, cutoff, beta, logLower] <;> grind

theorem tail_lemma (k q b t d c u : Rat) (h : 5 ≤ k)
    (bp : 0 < b) (dp : 0 < d) (p : 0 < u)
    (h₁ : u < d*b*t) (h₂ : u*t < c*d) (w : q*(d*(k-1)) < u*k)
    (hk : k ≤ t ∨ t+1 ≤ k) (hq : b*k ≤ q) :
    q*(k-1) < c := by
  rcases hk with hk | hk
  · have := Rat.mul_le_mul_of_nonneg_left hk (show 0 ≤ u by grind)
    apply Classical.byContradiction; intro hn
    have := Rat.mul_le_mul_of_nonneg_left (show c ≤ q*(k-1) by grind)
      (show 0 ≤ d by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (show t ≤ k-1 by grind)
      (show 0 ≤ d*b from Rat.mul_nonneg (by grind) (by grind))
    have i : u < d*b*(k-1) := by grind
    have := Rat.mul_lt_mul_of_pos_left i (show 0 < k by grind)
    have := Rat.mul_le_mul_of_nonneg_right hq
      (show 0 ≤ d*(k-1) from Rat.mul_nonneg (by grind) (by grind))
    grind

theorem effective (r : Base) (k q : Rat) (h : 5 ≤ k)
    (hc : q < cap r k) (hd : q = 0 ∨ (k ≤ cutoff r ∨ cutoff r+1 ≤ k) ∧ beta r*k ≤ q) :
    q < constant r/(k-1) := by
  obtain ⟨bp, cp, dp, h₁, h₂, _⟩ := tail_data r
  apply (Rat.lt_div_iff (show 0 < k-1 by grind)).2
  rcases hd with hz | ⟨hk, hq⟩
  · rw [hz]; grind
  obtain ⟨sp, sl⟩ := slope_pos h
  have ⟨p, m⟩ := budget_order r 5 k h
  have x := (Rat.lt_div_iff sp).1 hc
  have y := Rat.mul_le_mul_of_nonneg_right m (show 0 ≤ k by grind)
  have z := Rat.mul_lt_mul_of_pos_left sl
    (show 0 < q by have := Rat.mul_pos bp (show 0 < k by grind); grind)
  have w : q*(D*(k-1)) < budget r 5*k := by grind
  exact tail_lemma k q _ _ _ _ _ h bp dp (by grind) h₁ h₂ w hk hq

def tight (r : Base) (k h b : Rat) : Prop :=
  (h-1)*slope k ≤ budget r k*k*100000 ∧ budget r k*k*100000 < h*slope k ∧
  (b-1)*logTwo*slope k ≤ budget r k*k ∧ h < 100000*b*logLower

theorem thresholds :
    tight .Z 5 1849853 27 ∧ tight .Z 6 1725777 25 ∧ tight .Z 7 1659019 24 ∧
    tight .G 5 2890997 42 ∧ tight .G 6 2453360 36 ∧ tight .G 7 2358457 35 ∧
    tight .E 5 2804765 41 ∧ tight .E 6 2616640 38 ∧ tight .E 7 2515420 37 := by
  simp only [tight, budget, arch, fee, ternary, dyadic, logThree, logTwo, slope,
    debt, D, step, logLower]
  repeat' first | constructor | grind

end KFull

namespace KFull
open Reduction

/-- Cross-multiplied part of the five integrals. The two middle rational
contributions are w-d*t and 2*c*t-c/2, where (2*c-d)*t=w. -/
theorem integrated (c d t w s a b x y u : Rat)
    (ht : (2*c-d)*t = w)
    (hu : u = a + 2*x - 2*y - b) :
    w*a/2 + w*x + (w-d*t) + (2*c*t-c/2-w*y) +
      (c*(1/4-2/9)-w*b/2) - w*s =
    w*(u/2-s)+2*w-17*c/36 := by grind

theorem flag_endpoints (l2 l3 : Rat)
    (h₂ : l2 ≤ logTwo) (h₃ : l3 ≤ logThree) (hl : 109861228/100000000 ≤ l3) :
    l2/2-l3/4 ≤ Rates.short ∧ l2/2+l3/4 ≤ Rates.long := by
  unfold logTwo logThree Rates.short Rates.long at *
  grind

/-- For an integral threshold the half-step dyadic grid has no missing case. -/
theorem gaussian_grid (k m : Nat) (hk : k ≥ 5) (hm : k ≤ m) :
    (k = 5 ∧ m = 5) ∨ m = 6 ∨ 7 ≤ m := by omega

theorem exact_rates :
    rate 5 = 10928842/100000000 ∧ rate 6 = 11115448/100000000 ∧
    rate 7 = 11227399/100000000 := by
  unfold rate step debt
  grind

def searchBits : Base → Rat
  | .Z => 80 | .G => 42 | .E => 41

/-- All the k-dependent bounds are inside the corresponding fixed search. -/
theorem covered (r : Base) (k : Rat) (h : 5 ≤ k) :
    cap r k < searchBits r * logLower := by
  have a : cap r 5 < searchBits r * logLower := by
    unfold cap
    apply (Rat.div_lt_iff (slope_pos (show (5:Rat) ≤ 5 by grind)).1).2
    cases r <;> simp only [budget, arch, fee, ternary, dyadic, logThree, logTwo, slope,
      debt, D, step, searchBits, logLower] <;> grind
  by_cases e : k = 5
  · rw [e]; exact a
  · have := cap_strict r 5 k (by grind) (by grind)
    grind

end KFull
