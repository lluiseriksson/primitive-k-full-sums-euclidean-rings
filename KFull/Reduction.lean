import Init

namespace KFull
namespace Reduction
/-! Polynomial identities, and rational certificates for the local estimates.
Here the analytic estimates are inputs. -/

/-- The unscaled hexagonal norm on rational flag rows. -/
def hex (x y : Int) := x^2 + x*y + y^2

theorem flag_norms : hex 0 1 = 1 ∧ hex 1 (-1) = 1 ∧ hex 1 0 = 1 ∧
    hex 2 (-1) = 3 ∧ hex 1 1 = 3 ∧ hex 1 (-2) = 3 := by decide

/-- Twice the Gram pairing of the first row with the conjugate of
the second is zero modulo z²+z+1. -/
theorem gram_cross {R : Type} [Lean.Grind.CommRing R] (z : R) :
    2 + z + z + 2*z*z = 2*(z^2+z+1) := by grind

section Cover
variable {R : Type} [Lean.Grind.CommRing R]

theorem determinant (z u w : R) :
    (1-u)*(z-z^2*w) - (z-z^2*u)*(1-w) = (z-z^2)*(w-u) := by grind

def form (a b c d : R) := 2*a*c + a*d + b*c + 2*b*d

/-- Write m', l' for the conjugate variables. -/
theorem metric (z m l m' l' : R) (hz : z^2+z+1=0) :
    form (m-l) (z*m-z^2*l) (m'-l') (z^2*m'-z*l') = 3*(m*m'+l*l') := by
  unfold form
  grind

theorem ternary_chart (r x : R) (hr : r^2 = -3) :
    (1+r*x)^3-1 = r^3*(x^3-r*x^2-x) := by grind

theorem near_i (i e z : R) (hi : i^2 = -1) (he : e^2 = 1) :
    (i*(1+e*i*(1+2*z))+e*(1-e*i*(1+2*z)))*(1+2*z*(1+z)) =
      -2*z*(i*(1+z)-e*z)*(1-e*i*(1+2*z)) := by grind

end Cover

theorem dyadic_substitution {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0]
    (t z w : R) (h : t^2 = 1 + 2*z) (hw : (t-1)*w = 2) :
    t^4 - 1 = 4*(z^2 + z) ∧ z*w^2 = 2*(1+w) := by
  constructor
  · grind
  · have hh : (t^2-1)*w^2 = ((t-1)*w)^2 + 2*((t-1)*w)*w := by grind
    rw [hw,h] at hh
    grind

theorem dyadic_high {R : Type} [Lean.Grind.CommRing R] (z : R) :
    (1+2*z)^4-1 = 8*(z+3*z^2+4*z^3+2*z^4) := by grind

theorem ramification {R : Type} [Lean.Grind.CommRing R] (z : R)
    (h : z^2+z+1 = 0) :
    (z-1)^2+3*(z-1)+3 = 0 ∧ -z^2*(1-z)^2 = 3 ∧ (z-z^2)^2 = -3 ∧
    (2*(z-1)+3)^2 = -3 ∧ z^3 = 1 := by grind

theorem dyadic_polys {R : Type} [Lean.Grind.CommRing R] (z : R) :

    (z-1)^2+2*(z-1)+2 = z^2+1 := by grind

theorem fourth_distance {R : Type} [Lean.Grind.CommRing R] (t i : R)
    (hi : i^2 = -1) :
    (t-1)*(t+1)*(t-i)*(t+i) = t^4-1 ∧
    (1+t)+(1-t) = 2 ∧ (1+t)-(1-t) = 2*t := by grind

theorem charts {R : Type} [Lean.Grind.CommRing R] (t w u z : R)
    (hw : (t-1)*w = 2) :
    -(1+w)*(1-t) = 1+t ∧
    (1-u)*(-z^2)+(z-z^2*u) = z-z^2 ∧
    (z-z^2*u)-(1-u) = (z-1)*(1-(z+1)*u) := by grind

/-- Rational arithmetic for the profile 1,2,1. -/
def mass : Rat := 23/18
def step : Rat := 11535/100000
def single (c x : Rat) := min (x/2) (c-x/2)
def double (c d x : Rat) := min x (min d (2*c-x))

theorem increment (c d x a b y : Rat) :
    double c d x + double a b y ≤ double (c+a) (d+b) (x+y) ∧
    single c x + single a y ≤ single (c+a) (x+y) := by
  unfold double single
  grind

theorem isolated (x d c : Rat) :
    min x c - x/2 = single c x ∧
    (x ≤ c → x + min x d - x = double c d x) ∧
    (c ≤ x → c + min c (d+x-c) - x = double c d x) := by
  unfold single double
  grind

/-- A lower singleton, followed by two layers. a is v(s-s^p). -/
theorem one_two (a l : Rat) :
    min 1 a + min 0 (max 0 (1-a) - l) = min (min 1 a) (1-l) := by grind

theorem two_one (p l : Rat) (hp : p = 2 ∨ p = 3) :
    -p*l + min 1 (p*l) = min 0 (1-p*l) := by
  rcases hp with rfl | rfl <;> grind

theorem two_two (l : Rat) :
    -l + (1 + min (2*l-1) (1-l))/2 = min 0 ((2-3*l)/2) := by grind

theorem chain (l L a : Rat) (ha : 1/2 ≤ a) (h : 0 ≤ l) (he : l ≤ L)
    (hL : 1 ≤ L) :
    1-L+1/2 ≤ min (min 1 a) (1-l) + min 1 (2*l)/2 := by grind

theorem weak_chain (a l : Rat) (ha : 0 ≤ a) (hu : l ≤ 2/3) :
    0 ≤ min (min 1 a) (1-l) ∧ 0 ≤ min 0 ((2-3*l)/2) := by grind

theorem slots :
    mass = (1-3/4)+2*(3/4-1/4)+(1/4-2/9) ∧
    (1/2:Rat)-3/8 = 1/8 ∧ 3/8-1/4 = 1/8 ∧ 1/4-2/9 = 1/36 ∧
    1/3-1/4 = 1/12 ∧ 1/2-1/12-3/36 = 1/3 := by
  unfold mass
  grind

def dy (l : Rat) := (l/2-29/72)/mass
def weak (l : Rat) := (l/2-3/8)/mass

theorem integrate_two (l : Rat) (h : 1 ≤ l) :
    ((1-l)/8 + 1/36 + min 0 (2-3*l)/8)/mass = -dy l ∧
    ((1-l)/8 + min 0 (2-3*l)/8)/mass = -weak l := by
  unfold dy weak mass
  grind

theorem integrate_three (l : Rat) (h : l = 1 ∨ l = 1/2) :
    (min (1/2) (1-l)/12 + min 0 (1-3*l)/36 - l/3)/mass =
      if l = 1 then -7/23 else -5/46 := by
  unfold mass
  rcases h with rfl | rfl <;> grind

/-- The extra contribution of the last singleton must be combined with
the middle pair before replacing the true derivative loss by its cap. -/
theorem linked_pivots (l a L first second last : Rat)
    (h : 0 ≤ l) (ha : 1/2 ≤ a) (he : l ≤ L) (hL : 1 ≤ L)
    (hf : min 1 a ≤ first) (hs : min 0 (max 0 (1-a)-l) ≤ second)
    (ht : min 1 (2*l) ≤ last) :
    (1-L)/2+1/4 ≤ (first+second)/2+last/4 := by
  have aux := chain l L a ha h he hL
  rw [← one_two a l] at aux
  grind

theorem dyadic_mass (L m121 m12 m22 : Rat) (hL : 1 ≤ L)
    (h1 : (1-L)/2+1/4 ≤ m121) (h2 : (1-L)/2 ≤ m12)
    (h3 : min 0 ((2-3*L)/2) ≤ m22) :
    -dy L ≤ (m121/9+5*m12/36+m22/4)/mass := by
  unfold dy mass
  grind

theorem ternary_mass (L m12 m21 m2 : Rat) (hL : L = 1 ∨ L = 1/2)
    (h1 : min (1/2) (1-L)/3 ≤ m12) (h2 : min 0 (1-3*L)/3 ≤ m21)
    (h3 : -L ≤ m2) :
    (if L = 1 then -7/23 else -5/46) ≤ (m12/4+m21/12+m2/3)/mass := by
  rw [← integrate_three L hL]
  unfold mass
  grind

theorem dyadic_chart (b l : Rat) (h : 0 ≤ b) (hu : 0 ≤ l) :
    min (-1) (1+(b/4-2-l)) = -max 1 (1+l-b/4) ∧
    (b ≥ 3 → min 1 (b-2) = 1) ∧ 0 ≤ b+l := by grind

theorem tame_zero (m : Rat) (h : 4 ≤ m) :
    0 ≤ m/4-1 ∧ 0 ≤ m/3-1 := by grind

theorem three_chart (m : Rat) :
    (4 ≤ m → m/4-1 ≥ 0 ∧ m/3-2+1/2 ≥ -1/2) ∧
    (2 ≤ m → m/4-1 ≥ -1/2 ∧ m/3-2+1/2 ≥ -1) ∧
    (m-1)+1/2-1/2-1/2 = m-3/2 ∧ (m-1)+1/2 = m-3/2+1 := by grind

theorem small_depth (s l : Rat) (hs : 0 ≤ s) (hu : s < 1) (hl : 1 ≤ l) :
    let w := (1-s)/2
    0 < w ∧ 1-s < 1+w ∧ 1-w = (1+s)/2 ∧
    min 0 (1-s-l) - (1-s) ≥ -l := by grind

theorem ramified_low (b : Rat) (h : b = 5/2) :
    b*step + weak (3/2) - 1/6 < 77/184 := by
  unfold step weak mass
  grind

theorem ramified_off (b l : Rat)
    (h : (b = 5/2 ∧ l = 3/2) ∨ (b = 3 ∧ l = 1) ∨ (7/2 ≤ b ∧ l = 3/2)) :
    dy (max 1 (1+l-b/4)) ≤ 77/184 ∧
    (3 ≤ b → dy (max 1 (1+l-b/4)) ≤ 59/184) := by
  unfold dy mass
  grind

theorem ramified_high (b : Rat) :
    (b = 3 → b*step - 1/4 + weak 1 / 2 < 59/184) ∧
    (7/2 ≤ b → b*step - 1/4 + weak (3/2) / 2 - (b-7/2)*step < 59/184) := by
  unfold step weak mass
  grind

theorem unramified_off (b l : Rat) (h : (b = 0 ∧ l = 0) ∨ (5 ≤ b ∧ l = 1)) :
    dy (max 1 (1+l-b/4)) = 7/92 := by
  unfold dy mass
  grind

theorem unramified_two (b : Rat) (h : 5 ≤ b) :
    1-(b-3)/3 ≤ 2/3 ∧
    b*step - 1/4 - (82082528+35414709)/400000000 - (b-5)*step < 7/92 := by
  unfold step
  grind

theorem unramified_three (b : Rat) :
    b*step + 5/92 - 1/8 - (99465213+61121364)/400000000 - (b-5)*step < 5/46 := by
  unfold step
  grind

theorem ramified_three (b : Rat) :
    b*step + 7/46 - 1/8 - 12001123/400000000 - (b-5/2)*step < 7/23 := by
  unfold step
  grind

theorem off_target (b g : Rat) (hb : 0 ≤ b) (hg : g ≤ step) : b*g ≤ b*step := by
  have := Lean.Grind.OrderedRing.mul_nonneg hb (show 0 ≤ step-g by grind)
  grind

end Reduction
end KFull
