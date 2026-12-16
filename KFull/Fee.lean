import KFull.Rates
namespace KFull
def logTwo : Rat := 69314719/100000000
def logThree : Rat := 109861229/100000000
def logLower : Rat := 69314718/100000000
def fee : Rat := -33454/100000

/-- Directed at scale 10^12. The even index terms have positive sign. -/
def atanHalf (q n parity : Nat) : Nat :=
  ((List.range n).map fun i =>
    let e := 4*i+2*parity+1
    1000000000000 / (e*q^e)).sum

def harmonic : Nat :=
  ((List.range 100).map fun i => 1000000000000 / (i+1)).sum

theorem constants : harmonic = 5187377517604 ∧
    3141592600000 + 16*(atanHalf 5 4 1 + 4) + 4*(atanHalf 239 3 0 + 3) <
      16*atanHalf 5 4 0 + 4*atanHalf 239 2 1 := by decide

open Reduction

def formFee (b t f e s n gamma : Rat) :=
  (100*b + 626*t - 160*f - 88*e + 34*s - 38*n - 164*gamma)/368

theorem scalar :
    (2*(1/2-3/8)+4*(3/8-1/4)+2*(1/4-2/9):Rat) = 29/36 ∧
    (2*(1/3-1/4)+2*(1/4-2/9):Rat) = 2/9 ∧
    (1/4-2/9:Rat) = 1/36 := by grind

/-- The nonzero coefficients after multiplication by 144. The argument of
F is the reciprocal-frequency endpoint times 36. -/
def archSum (f : Nat → Rat) : Rat :=
  2*f 1-2*f 8-4*f 9+f 16+2*f 17-f 18-2*f 19+4*f 27-2*f 28-
  2*f 35-2*f 44-2*f 45+f 54+2*f 63+f 72

def diag (f : Nat → Rat) (l h : Nat) (w : Rat) :=
  2*w*w*(f h-f l-f (h-l)) + w*w*(f (h+h)-2*f (l+h)+f (l+l))
def cross (f : Nat → Rat) (l h s t : Nat) (w : Rat) :=
  2*w*(-(f (t-l)-f (s-l)-f (t-h)+f (s-h))+f (h+t)-f (h+s)-f (l+t)+f (l+s))

theorem endpoints (f : Nat → Rat) (h : f 0 = 0) :
    diag f 8 9 1 + diag f 9 27 2 + diag f 27 36 1 +
    cross f 8 9 9 27 2 + cross f 8 9 27 36 1 + cross f 9 27 27 36 2 =
    archSum f := by
  unfold diag cross archSum
  grind

/-- b,t,f,d,e,s,n denote log 2,3,5,7,11,17,19. -/
def logRow (b t f d e s n : Rat) (j : Nat) : Rat :=
  let v := match j with
    | 1 => 0 | 8 => 3*b | 9 => 2*t | 16 => 4*b | 17 => s | 18 => b+2*t
    | 19 => n | 27 => 3*t | 28 => 2*b+d | 35 => f+d | 44 => 2*b+e
    | 45 => 2*t+f | 54 => b+3*t | 63 => 2*t+d | 72 => 3*b+2*t | _ => 0
  j*(v-2*b-2*t)

theorem fee_identity (b t f d e s n gamma : Rat) :
    (archSum (logRow b t f d e s n) - 2*(1+4*18+9)*gamma +
     144*((29/36+1/36)*b+2/9*t)) / (144*2*mass) = formFee b t f e s n gamma := by
  simp only [archSum, logRow, formFee, mass]
  grind

theorem fee_bound :
    let gamma := (5187377517604/1000000000000 : Rat) - 460517019/100000000 - 1/200
    formFee logTwo logThree (160943791/100000000) (239789527/100000000)
      (283321335/100000000) (294443897/100000000) (gamma+183787704/100000000) < fee := by
  unfold formFee logTwo logThree fee
  grind

theorem rounding :
    (160306504/100000000 : Rat)/4 = 40076626/100000000 ∧
    (73572763/100000000 : Rat)/2 < 36786382/100000000 ∧
    logThree < 2*logLower ∧ (27/2:Rat) < 4^2 := by
  unfold logThree logLower
  grind

end KFull
