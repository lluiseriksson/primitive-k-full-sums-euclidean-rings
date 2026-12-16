"""Exact ideal enumeration and residue-class joins in three principal rings."""
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache
from math import gcd, isqrt
from pathlib import Path
from subprocess import run

import numpy as np

ROOT = Path(__file__).parent
RADIX = 1 << 46
ONE = (1, 0)
UNITS = {"Z": [ONE, (-1, 0)], "G": [ONE, (-1, 0), (0, 1), (0, -1)],
         "E": [ONE, (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]}


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def root(n, k):
    l, h = 0, 1 << ((n.bit_length()+k-1)//k)
    while l+1 < h:
        m = (l+h)//2
        if m**k <= n:
            l = m
        else:
            h = m
    return l


@cache
def primes(n):
    s = bytearray([1])*(n+1)
    for p in range(2, isqrt(n)+1):
        if s[p]:
            s[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if s[p]]


def neg(x):
    return -x[0], -x[1]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def pack(x):
    return x[0]+RADIX*x[1]


class Order:
    def __init__(self, r):
        self.r = r
        self.units = UNITS[r]
        self.e = int(r == "E")

    def norm(self, x):
        a, b = x
        if self.r == "Z":
            return abs(a)
        return a*a + b*b - self.e*a*b

    def bar(self, x):
        a, b = x
        return a-self.e*b, -b

    def mul(self, x, y):
        a, b = x
        c, d = y
        return a*c-b*d, a*d+b*c-self.e*b*d

    def power(self, x, j):
        r = ONE
        for _ in range(j):
            r = self.mul(r, x)
        return r

    def associates(self, x):
        for u in self.units:
            yield self.mul(x, u)

    def canonical(self, t):
        return min(tuple(sorted(self.mul(x, u) for x in t)) for u in self.units)

    def coprime(self, x, y):
        # Maximal minors of the two multiplication matrices.
        a, b = x
        c, d = y
        return gcd(self.norm(x), self.norm(y), a*d-b*c, a*(c-self.e*d)+b*d) == 1

    def residue(self, x, pi):
        # The coefficients of x * conjugate(pi), modulo N(pi).
        n = self.norm(pi)
        if self.r == "Z":
            return x[0] % n, 0
        a, b = self.mul(x, self.bar(pi))
        return a % n, b % n

    def generators(self, top):
        if self.r == "Z":
            return [(p, (p, 0)) for p in primes(top)]
        by_norm = {}
        # A representative in a sector between the real axis and its bisector.
        for a in range(1, isqrt(4*top//3)+1):
            for b in range(1, a//(1+self.e)+1):
                q = self.norm((a, b))
                if q <= top:
                    by_norm[q] = (a, b)
        result = []
        ram = 3 if self.e else 2
        for p in primes(top):
            if p == ram:
                result.append((p, (1, -1) if self.e else (1, 1)))
            elif p % (4-self.e) == 1:
                x = by_norm[p]
                require(self.norm(x) == p and self.coprime(x, self.bar(x)), ("split", p))
                result.extend([(p, x), (p, self.bar(x))])
            elif p*p <= top:
                result.append((p*p, (p, 0)))
        return sorted(result)

    def full(self, bits, k, relaxed=0):
        """Generate one representative per ideal, ordered by prime index in products."""
        limit = 1 << (bits if self.r == "Z" else 2*bits)
        top = root(limit, k)
        if relaxed:
            require(self.r == "Z" and relaxed in (2, 3), "relaxation")
            top = max(top, relaxed)
        generators = self.generators(top)
        blocks = sorted((p**((k+1)//2 if p == relaxed else k), p, x)
                        for p, x in generators)

        def visit(j, bound, val):
            yield val
            for i in range(j, len(blocks)):
                q, p, x = blocks[i]
                if q > bound:
                    break
                y = self.mul(val, self.power(x, (k+1)//2 if p == relaxed else k))
                while q <= bound:
                    yield from visit(i+1, bound//q, y)
                    y = self.mul(y, x)
                    q *= p

        out = list(visit(0, limit, ONE))
        require(Counter(map(self.norm, out)) == euler(self.r, top, k, limit, relaxed), "Euler")
        if self.r != "Z":
            require(all(max(map(abs, x))*6 < RADIX for x in out), "packing")
        return out, len(generators)


def euler(r, top, k, limit, relaxed):
    """Independent coefficient count. Sieve rational primes by trial division."""
    base = []
    counts = {1: 1}
    bins = [[] for _ in range(limit.bit_length()+1)]
    bins[1].append(1)
    for p in range(2, top+1):
        if any(p % d == 0 for d in base if d*d <= p):
            continue
        if p*p <= top:
            base.append(p)
        if r == "Z" or (p, r) in [(2, "G"), (3, "E")]:
            norms = [p]
        elif p % (3 if r == "E" else 4) == 1:
            norms = [p, p]
        else:
            norms = [p*p]
        for q in norms:
            a = q**((k+1)//2 if q == relaxed else k)
            if a > limit:
                continue
            # Multiply by 1 + X(q^k) + X(q^(k+1)) + ... with Dirichlet
            # convolution. Descending size bins prevent any self-feeding.
            for j in range((limit//a).bit_length(), 0, -1):
                for n in bins[j]:
                    value = n*a
                    while value <= limit:
                        if value not in counts:
                            bins[value.bit_length()].append(value)
                            counts[value] = 0
                        counts[value] += counts[n]
                        value *= q
    return counts


def normalize(r, x):
    if r.r == "Z":
        return x if x[0] % 4 == 1 else neg(x)
    for a, b in r.associates(x):
        if r.e:
            if a % 3 == 1 and b % 3 == 0:
                return a, b
        elif a % 2 and b % 2 == 0 and (a-1-b) % 4 == 0:
            return a, b
    raise ArithmeticError("noninvertible")


def unit6(r, x):
    return next((a, b) for a, b in r.associates(x)
                if a % 2 == 1 and b % 2 == 0 and (a+b) % 3 == 1)


def triangle(r, xs, change):
    """A largest-norm first summand up to conjugation, ties included."""
    xs.sort(key=r.norm)
    norms = list(map(r.norm, xs))
    rows = [(x, bisect_right(norms, n)) for x, n in zip(xs, norms, strict=True) if x[1] >= 0]
    return [change(x) for x in xs], rows


def plans(r, ideals, k, relaxed=0):
    # All ideals in the first case are precisely those divisible by pi.
    pi = {"Z": (2, 0), "G": (1, 1), "E": (1, -1)}[r.r]
    p = r.norm(pi)
    mod = r.power(pi, (k+1)//2 if relaxed == 2 else k)
    buckets = defaultdict(list)
    targets = []
    for x in ideals:
        if r.norm(x) % p == 0:
            targets.extend(r.associates(x))
        else:
            y = normalize(r, x)
            buckets[r.residue(y, mod)].append(y)
    yield "ram" if r.e else "even", targets, [triangle(r, a, neg) for a in buckets.values()]
    del targets, buckets
    if not r.e:
        return

    # No term divisible by 1-omega. Normalize simultaneous residues at 2 and 3.
    m = 1 << k
    buckets = defaultdict(list)
    targets = []
    for x in ideals:
        n = r.norm(x)
        if n % 3 == 0:
            continue
        if n % 2 == 0:
            targets.extend(r.associates(x))
        else:
            a, b = unit6(r, x)
            buckets[a % m, b % m].append((a, b))
    groups = []
    for (a, b), xs in buckets.items():
        ys = buckets.get((-a % m, -b % m), [])
        if ys:
            groups.append((ys, [(x, len(ys)) for x in xs if x[1] >= 0]))
    yield "inert", targets, groups
    # All units at 2 and 3. Order the two remaining terms by their residues at 2.
    xs = [x for bucket in buckets.values() for x in bucket]
    ys, rows = triangle(r, xs, lambda x: r.mul(x, (0, 1)))
    yield "away", [r.mul(x, (1, 1)) for x in xs], [(ys, rows)]


def compile_join(folder):
    exe = Path(folder).joinpath("join")
    run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
         str(ROOT.joinpath("join.cpp")), "-o", str(exe)], check=True)
    return exe


def join_cpp(exe, targets, groups):
    def u(n):
        return n.to_bytes(4, "little")

    def key(x):
        return pack(x).to_bytes(16, "little", signed=True)

    buf = bytearray(u(len(targets))+u(len(groups)))
    for t in targets:
        buf.extend(key(t))
    for ys, rows in groups:
        buf.extend(u(len(ys))+u(len(rows)))
        for y in ys:
            buf.extend(key(y))
        for x, end in rows:
            buf.extend(key(x)+u(end))
    ans = run([str(exe)], input=buf, capture_output=True, check=True).stdout
    return sorted(tuple(map(int, row.split())) for row in ans.splitlines())


def join_simple(targets, groups):
    indices = defaultdict(list)
    for k, t in enumerate(targets):
        indices[t].append(k)
    return sorted((g, i, j, k) for g, (ys, rows) in enumerate(groups)
                  for i, (x, end) in enumerate(rows) for j in range(end)
                  for k in indices.get(add(x, ys[j]), ()))


def join_python(targets, groups):
    """Two independent additive projections modulo 2^32, followed by tuple equality."""
    if len(targets) < 1024:
        return join_simple(targets, groups)
    mask = (1 << 32)-1

    def signature(x):
        a, b = x
        return ((a*2654435761+b*374761393) & mask, (a*2246822519-b*3266489917) & mask)

    def arrays(xs):
        return np.array([signature(x) for x in xs], dtype=np.uint32).T.copy()

    width = min(25, len(targets).bit_length()+4)
    shift = 32-width
    seen = np.zeros((2, 1 << width), dtype=np.uint8)
    for j, data in enumerate(arrays(targets)):
        seen[j, data >> shift] = 1
    # The last filter stores both coordinates exactly. No modular decision accepts a hit.
    lookup = {x: k for k, x in enumerate(targets)}
    if len(lookup) != len(targets):
        return join_simple(targets, groups)
    hits = []
    for g, (ys, rows) in enumerate(groups):
        if not rows or not ys:
            continue
        y, v = arrays(ys)
        x, u = arrays([a for a, _ in rows])
        stops = np.array([e for _, e in rows], dtype=np.int64)
        block = max(1, (1 << 18)//len(ys))
        for l in range(0, len(rows), block):
            h = min(l+block, len(rows))
            n = int(stops[l:h].max())
            if not n:
                continue
            grid = x[l:h, None]+y[:n]
            ids = np.flatnonzero(seen[0, grid >> shift])
            i, j = ids//n+l, ids % n
            keep = (j < stops[i]) & (seen[1, (u[i]+v[j]) >> shift] != 0)
            for ii, jj in zip(i[keep].tolist(), j[keep].tolist(), strict=True):
                k = lookup.get(add(rows[ii][0], ys[jj]))
                if k is not None:
                    hits.append((g, ii, jj, k))
    return sorted(hits)


def search(exe, name, bits, k=5, relaxed=0, verbose=True):
    r = Order(name)
    ideals, prime_count = r.full(bits, k, relaxed)
    hits = set()
    if verbose:
        print(f"{name} k={k} relaxed={relaxed} M<=2^{bits} prime-ideals={prime_count} ideals={len(ideals)}")
    for tag, targets, groups in plans(r, ideals, k, relaxed):
        pairs = sum(e for _, rows in groups for _, e in rows)
        fast = join_cpp(exe, targets, groups)
        slow = join_python(targets, groups)
        require(fast == slow, ("join", tag))
        if verbose:
            print(f"  {tag} targets={len(targets)} pairs={pairs} raw={len(fast)}")
        for g, i, j, t in fast:
            ys, rows = groups[g]
            x, y = rows[i][0], ys[j]
            require(add(x, y) == targets[t], "sum")
            if r.coprime(x, y):
                for f in (lambda a: a, r.bar):
                    hits.add(r.canonical([f(x), f(y), f(neg(targets[t]))]))
        del targets, groups
    return len(ideals), sorted(hits)
