import Init
namespace KFull.Orders

def normE (a b : Int) := a^2-a*b+b^2

theorem norm_identity (a b c d : Int) :
    4*normE a b = (2*a-b)^2+3*b^2 ∧
    normE (a*c-b*d) (a*d+b*c-b*d) = normE a b * normE c d := by
  unfold normE
  grind

theorem units (a b : Int) (h : normE a b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    have := Int.sq_nonneg (2*b-a)
    have := Int.sq_nonneg (a+1)
    have := Int.sq_nonneg (a-1)
    unfold normE at *
    grind
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    have := Int.sq_nonneg (2*a-b)
    have := Int.sq_nonneg (b+1)
    have := Int.sq_nonneg (b-1)
    unfold normE at *
    grind
  unfold normE at *
  grind

theorem example_eis : normE (-1) (-1) = 1 ∧ normE 0 1 = 1 ∧ normE 1 0 = 1 ∧
    (-1:Int)+0+1 = 0 ∧ (-1:Int)+1+0 = 0 := by decide

theorem residue : (List.range 2).all (fun x => (x*x+x+1)%2 != 0) ∧
    (List.range 3).filter (fun x => (x*x+x+1)%3 == 0) = [1] ∧
    (List.range 3).filter (fun x => (x*x+1)%3 == 0) = [] ∧
    (List.range 5).all (fun x => (x*x+x+1)%5 != 0) := by decide

def normG (a b : Int) := a^2+b^2

theorem gaussian_identity (a b c d : Int) :
    normG (a*c-b*d) (a*d+b*c) = normG a b * normG c d := by
  unfold normG
  grind

theorem gaussian_units (a b : Int) (h : normG a b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have ha := Int.sq_nonneg a
  have hb := Int.sq_nonneg b
  have h₁ := Int.sq_nonneg (a+1)
  have h₂ := Int.sq_nonneg (a-1)
  have h₃ := Int.sq_nonneg (b+1)
  have h₄ := Int.sq_nonneg (b-1)
  unfold normG at h
  grind

abbrev Pair := Int × Int
def gaussian : List Pair := [(1,0),(-1,0),(0,1),(0,-1)]
def eisenstein : List Pair := gaussian ++ [(1,1),(-1,-1)]
def product (e : Int) (x y : Pair) : Pair :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1-e*x.2*y.2)
def bar (e : Int) (x : Pair) : Pair := (x.1-e*x.2,-x.2)
def N (e : Int) (x : Pair) := x.1^2-e*x.1*x.2+x.2^2

theorem conjugate_product (e : Int) (x : Pair) :
    product e x (bar e x) = (N e x,0) := by
  simp only [product, bar, N, Prod.mk.injEq]
  grind

theorem minor_identity (a b c d e : Int) :
    (-b)*(c-e*d)-(a-e*b)*(-d) = a*d-b*c ∧
    (-b)*d-(a-e*b)*c = -(a*(c-e*d)+b*d) - e*(a*d-b*c) := by
  grind

def divBy (e : Int) (x z : Pair) : Bool :=
  let v := product e x (bar e z)
  v.1 % N e z == 0 && v.2 % N e z == 0

def pow (e : Int) (z : Pair) : Nat → Pair
  | 0 => (1,0)
  | n+1 => product e (pow e z n) z

theorem ramified_powers :
    pow 0 (1,1) 2 = (0,2) ∧ pow 1 (1,-1) 2 = (0,-3) ∧
    N 0 (pow 0 (1,1) 5) = 32 ∧ N 1 (pow 1 (1,-1) 5) = 243 ∧
    N 1 (pow 1 (2,0) 5) = 1024 ∧
    N 0 (pow 0 (1,1) 6) = 64 ∧ N 1 (pow 1 (1,-1) 6) = 729 := by decide

/-- Split certificates use two distinct ideals of prime index. -/
def splitCheck (e : Int) (p : Nat) (x : Pair) : Bool :=
  1 < p && (List.range (p-2)).all (fun i => p % (i+2) != 0) &&
  N e x == p && N e (bar e x) == p && !(divBy e x (bar e x))

theorem split_primes :
    splitCheck 0 5 (2,1) ∧ splitCheck 0 13 (3,2) ∧ splitCheck 0 17 (4,1) ∧
    splitCheck 0 29 (5,2) ∧ splitCheck 1 7 (3,1) ∧ splitCheck 1 13 (4,1) ∧
    splitCheck 1 19 (5,2) ∧ splitCheck 1 31 (6,1) := by decide

def pairCheck (e : Int) (xs : List Pair) : Bool :=
  xs.all fun x => xs.all fun y =>
    let z := (-x.1-y.1,-x.2-y.2)
    N e z ≤ 4 && (N e z != 1 || (e == 1 &&
      (y == product e x (0,1) || y == product e x (-1,-1))))

theorem two_units : pairCheck 0 gaussian ∧ pairCheck 1 eisenstein ∧
    4 < 2^5 ∧ 4 < 2^6 ∧ N 1 (1,0) = 1 ∧ N 1 (0,1) = 1 ∧ N 1 (-1,-1) = 1 := by decide

/-- Count acceptable associates of each residue vector. -/
def localTest (e : Int) (m : Nat) (xs : List Pair)
    (eligible chosen : Pair → Bool) : Bool :=
  (List.range m).all fun a => (List.range m).all fun b =>
    let v : Pair := (a,b)
    !(eligible v) || ((xs.filter fun u => chosen (product e v u)).length == 1)

theorem residue_units :
    localTest 0 4 gaussian (fun x => (x.1+x.2)%2 != 0)
      (fun x => x.1%2 == 1 && x.2%2 == 0 && (x.1-1-x.2)%4 == 0) ∧
    localTest 1 3 eisenstein (fun x => (x.1+x.2)%3 != 0)
      (fun x => x.1%3 == 1 && x.2%3 == 0) ∧
    localTest 1 6 eisenstein (fun x => (x.1+x.2)%3 != 0 && (x.1%2 != 0 || x.2%2 != 0))
      (fun x => x.1%2 == 1 && x.2%2 == 0 && (x.1+x.2)%3 == 1) := by decide

theorem prime_cutoffs :
    65536^5 = 2^80 ∧ 65536^5 < 65537^5 ∧
    114104^5 ≤ 2^84 ∧ 2^84 < 114105^5 ∧
    86475^5 ≤ 2^82 ∧ 2^82 < 86476^5 ∧ 4096^5 = 2^60 := by decide

theorem collinear (n k : Nat) : k ≤ 2*n ↔ (k+1)/2 ≤ n := by omega

theorem packing (a b : Int) (ha : -2^46 < a) (hb : a < 2^46)
    (h : a+2^46*b = 0) : a = 0 ∧ b = 0 := by omega

end KFull.Orders
