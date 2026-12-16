"""Directed rational endpoints and full offline replay."""
import ast
from tempfile import TemporaryDirectory
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path

from search import Order, compile_join, require, search

ROOT = Path(__file__).parent
T = 10**8
STEP = Q(11535, 100000)
D = STEP-Q(1, 12)
FEE = -Q(33454, 100000)
MASS = Q(23, 18)
PROFILE = [(Q(1), Q(4, 3), 1), (Q(4, 3), Q(4), 2), (Q(4), Q(9, 2), 1)]
LOGS = {2: 69314718, 3: 109861228, 5: 160943791, 11: 239789527,
        17: 283321334, 19: 294443897, Q(49682369541, 10**10): 160306503,
        Q(2087, 1000): 73572762, 100: 460517018, Q(15707963, 2500000): 183787704}
BOUNDS = {"Z": [(1849853, 27), (1725777, 25), (1659019, 24)],
          "G": [(2890997, 42), (2453360, 36), (2358457, 35)],
          "E": [(2804765, 41), (2616640, 38), (2515420, 37)]}
TAIL = {"Z": (Q(69, 100), 22, 330), "G": (Q(345, 1000), 68, 1594),
        "E": (Q(549, 1000), 42, 955)}
ARCH = {"Z": Q(36786382, T), "G": Q(40076626, T), "E": Q(40076626, T)}
DEBT = [Q(t, T) for t in (3030790, 2517312, 2153207)]
EIS = [((-1, -1), (0, 1), (1, 0))]
ROWS = [(1, 1, 436, 0, 31262342), (1, 1, 331, 1, 14878602),
        (3, 2, 1233, 0, 82082528), (3, 2, 1000, 1, 35414709),
        (5, 4, 2135, 0, 149420226), (5, 4, 1622, 1, 69156625),
        (6, 5, 2578, 0, 181849129), (6, 5, 1959, 1, 84921635),
        (7, 6, 3020, 0, 213938527), (7, 6, 2294, 1, 100428661),
        (Q(7, 2), Q(5, 2), 1462, 0, 99465213),
        (Q(9, 2), Q(7, 2), 1453, 1, 61121364), (2, 1, 750, 1, 12001123)]


def series(t):
    require(1 <= t <= 2, "log range")
    y = Q(t - 1, t + 1)
    lo = 2 * sum(Q(y**j, j) for j in range(1, 26, 2))
    return lo, lo + Q(2 * y**27, 27 * (1 - y * y))


@cache
def log_bounds(t):
    require(t >= 1, "log domain")
    e = 0
    while t > 2:
        t = Q(t, 2)
        e += 1
    return tuple(x + e * y for x, y in zip(series(t), series(2), strict=True))


def low(p):
    return Q(LOGS[p], 10**8)


def high(p):
    return Q(LOGS[p] + 1, 10**8)


def constants():
    for p in LOGS:
        left, right = log_bounds(p)
        require(low(p) < left <= right < high(p), ("log enclosure", p))

    # Machin's identity, alternating series. Trapezoids for x -> 1/x.
    def atan(q, n):
        return sum(Q((-1)**j, (2 * j + 1) * q**(2 * j + 1)) for j in range(n))

    pi_lo = 16 * atan(5, 8) - 4 * atan(239, 5)
    gamma_lo = sum(Q(1, j) for j in range(1, 101)) - log_bounds(100)[1] - Q(1, 200)
    big_gamma_lo = gamma_lo + log_bounds(2 * pi_lo)[0]
    require(2*low(2) > high(3), "short flag positive")
    # Reconstruct the fee as a signed linear combination of logs.
    intervals = [(Q(1, h), Q(1, l), w) for l, h, w in PROFILE]
    require(sum((h-l)*w for l, h, w in intervals) == MASS, "mass")
    fee = Q(0)

    def form(x, coeff):
        if x == 0:
            return 0
        if x < 1:
            return -coeff*x*log_bounds(Q(1, x))[int(coeff < 0)]
        return coeff*x*log_bounds(x)[int(coeff > 0)]

    for l, h, w in intervals:
        c = Q(w*w, 2)
        fee += form(h, c)+form(l, -c)+form(h-l, -c)-c*(h-l)*big_gamma_lo
        for s, t, v in intervals:
            if h <= s:
                c = Q(w*v, 2)
                fee += form(t-l, -c)+form(s-l, c)+form(t-h, c)+form(s-h, -c)
            c = Q(w*v, 4)
            fee += form(h+t, c)+form(h+s, -c)+form(l+t, -c)+form(l+s, c)
    for p, q, exact in ((2, 2, Q(29, 36)), (2, 4, Q(1, 36)), (3, 3, Q(2, 9))):
        contact = sum(w*v*max(0, min(h, Q(t, q))-max(l, Q(s, q)))
                      for l, h, w in intervals for s, t, v in intervals)
        require(contact == exact, ("scalar", p, q))
        fee += contact*high(p)
    require(fee < 2*MASS*FEE, "fee")
    require(173205**2 < 3*10**10 and 3*10**12 < 1732051**2, "sqrt 3")
    for x, y, z in ((3732051, 155114, 250061), (267950, 64470, 198681)):
        require(Q(y, 10**5)**3 > Q(x, 10**6), "cube")
        require(z**3 > 3*y*z*10**5+4*10**15, "positive root")
    require(high(Q(250061*198681, 10**10)) <= 4*ARCH["E"] == 4*ARCH["G"], "complex")
    r = Q(2087, 1000)
    require(r**3 > 3*r and (r**3-3*r)**2 > 8 and high(r) < 2*ARCH["Z"], "real")
    require(pi_lo > Q(31415926, 10**7), "Machin")
    require(100*high(2)+626*high(3)-160*low(5)-88*low(11)+34*high(17)-38*low(19)
            -164*big_gamma_lo < 368*FEE, "reduced fee")


def gain(c, d, w, j):
    integral = Q(0)
    for left, right, order in PROFILE:
        lines = ((w, 0), (0, d), (-w, 2*c)) if order == 2 else ((Q(w, 2), 0), (-Q(w, 2), c))
        cuts = {left, right}
        for (a, b), (e, f) in product(lines, repeat=2):
            if a != e:
                x = Q(f-b, a-e)
                if left < x < right:
                    cuts.add(x)
        pts = sorted(cuts)
        for l, h in zip(pts, pts[1:]):
            a, b = min(lines, key=lambda pair: pair[0]*(l+h)+2*pair[1])
            integral += a*log_bounds(Q(h, l))[int(a < 0)] + b*(Q(1, l)-Q(1, h))
    s = Q(high(2), 2)+(Q(high(3), 4) if j else -Q(low(3), 4))
    return Q(integral-w*s, MASS)


def slots(p):
    # Rebuild all nonempty words in frequency order and their base masses.
    cuts = {Q(1), Q(p)}
    for _, right, _ in PROFILE:
        while right >= p:
            right = Q(right, p)
        cuts.add(right)
    pts = sorted(cuts)
    result = {}
    for l, h in zip(pts, pts[1:]):
        z = l
        word = ""
        while z < PROFILE[-1][1]:
            word += str(next(b for a, t, b in PROFILE if a <= z < t))
            z *= p
        result[word] = result.get(word, 0)+Q(1, l)-Q(1, h)
    return result


def rates():
    for c, d, w0, j, floor in ROWS:
        w = Q(w0, 1000)
        require(4*w <= 3*d <= 3*c and 2*c-d <= 4*w, "breakpoints")
        argument = Q((d*(2*c-d))**2, 24*w**4)
        l, h = log_bounds(argument)
        u = int(T*l)
        s = Q(high(2), 2)+(Q(high(3), 4) if j else -Q(low(3), 4))
        formula = Q(w*(Q(u, 2*T)-s)+2*w-Q(17*c, 36), MASS)
        require(T*h < u+1 and Q(floor, T) < formula <= gain(c, d, w, j), ("gain", c, j))
    require(D == Q(1921, 60000) and D > DEBT[0] > DEBT[1] > DEBT[2] > 0, "direction")
    require(Q(ROWS[0][-1]+ROWS[1][-1], 4*T) >= STEP, "increment")
    for k in range(5, 8):
        value = sum(Q(g, 4*T) for c, _, _, _, g in ROWS if c == k)
        require(k*STEP-DEBT[k-5] <= value, ("good", k))

    require(slots(2) == {"121": Q(1, 9), "12": Q(5, 36), "22": Q(1, 4)}, "dyadic")
    require(slots(3) == {"12": Q(1, 4), "21": Q(1, 12), "2": Q(1, 3)}, "ternary")
    for l, value in ((1, Q(7, 23)), (Q(1, 2), Q(5, 46))):
        signed = min(Q(1, 2), 1-l)*Q(1, 12)+min(0, 1-3*l)*Q(1, 36)-Q(l, 3)
        require(-signed == value*MASS, "3 zero")
    require(5*STEP+Q(5, 92)-Q(1, 8)-Q(99465213+61121364, 4*T) < Q(5, 46), "3 ordinary")
    require(Q(5, 2)*STEP+Q(7, 46)-Q(1, 8)-Q(12001123, 4*T) < Q(7, 23), "3 ramified")

    def off(l, strong=False):
        benefit = Q(1, 36) if strong else 0
        return -Q((1-l)*Q(1, 8)+benefit+(2-3*l)*Q(1, 8), MASS)

    for depth, cost in ((1, Q(7, 92)), (Q(15, 8), Q(77, 184)), (Q(13, 8), Q(59, 184))):
        require(off(depth, True) == cost, ("off", depth))
    require(5*STEP-Q(1, 4)-Q(82082528+35414709, 4*T) < Q(7, 92), "2 ordinary")
    require(Q(5, 2)*STEP+off(Q(3, 2))-Q(1, 6) < Q(77, 184), "2 low")
    require(3*STEP-Q(1, 4)+Q(off(1), 2) < Q(59, 184), "2 integral")
    require(Q(7, 2)*STEP-Q(1, 4)+Q(off(Q(3, 2)), 2) < Q(59, 184), "2 high")


def budget(r, k):
    l2 = Q(77 if k == 5 else 59, 184) if r == "G" else Q(7, 92)
    l3 = Q(7, 23) if r == "E" else Q(5, 46)
    return ARCH[r]+FEE+high(2)*l2+high(3)*(Q(1, 4)+l3)


def heights():
    for r in BOUNDS:
        beta, n, c = TAIL[r]
        first = budget(r, 5)
        require(beta < {"Z": low(2), "G": low(2)*Q(1, 2), "E": low(3)*Q(1, 2)}[r], "minimum")
        require(first < D*beta*n and first*n < D*c, "tail")
        for k, (h, b) in enumerate(BOUNDS[r], 5):
            B = budget(r, k)
            gap = D-Q(DEBT[k-5], k)
            cap = Q(B, gap)
            require(0 < B <= first and h-1 <= cap*10**5 < h, ("log height", r, k))
            require((b-1)*high(2) <= cap < Q(h, 10**5) < b*low(2), ("bits", r, k))
            yield f"{r} k={k} G={gap+Q(1, 12)} B={B} H<{cap}<{h}*10^-5 M<2^{b}"
        yield f"{r} H<{c}/(k-1) for k>=5"


def ast_counts():
    nodes = [node for path in sorted(ROOT.rglob("*.py"))
             for node in ast.walk(ast.parse(path.read_text(encoding="utf-8")))]
    return (sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in nodes),
            sum(isinstance(n, ast.Div) for n in nodes),
            sum(isinstance(n, ast.Call) and getattr(n.func, "id", None) in
                {"float", "complex", "eval", "exec"} for n in nodes))


def units():
    for name in BOUNDS:
        r = Order(name)
        triples = set()
        for a, b in product(r.units, repeat=2):
            c = (-a[0]-b[0], -a[1]-b[1])
            require(r.norm(c) <= 4, "unit triangle")
            if r.norm(c) == 1:
                triples.add(r.canonical([a, b, c]))
        require(sorted(triples) == (EIS if name == "E" else []), ("units", name))


def main():
    counts = ast_counts()
    require(counts == (0, 0, 0), counts)
    print("AST=(0,0,0)")
    constants()
    rates()
    units()
    print("Verified fee, 13 gain rows, local costs, tail constants and two-unit classes.")
    for row in heights():
        print(row)
    with TemporaryDirectory() as d:
        exe = compile_join(d)
        for r, bits, relaxed in [("Z", 80, 0), ("G", 42, 0), ("E", 41, 0),
                                 ("Z", 60, 2), ("Z", 60, 3)]:
            if not relaxed:
                require(bits >= BOUNDS[r][0][1], "coverage")
            _, hits = search(exe, r, bits, relaxed=relaxed)
            require(hits == (EIS if r == "E" else []), ("classification", r, hits))
            print("  primitive", hits)
    print("Both exact joins agree. All checks passed.")


if __name__ == "__main__":
    main()
