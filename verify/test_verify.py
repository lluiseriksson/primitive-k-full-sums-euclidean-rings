"""Small independent exhaustive tests, arithmetic and adversarial joins."""
from itertools import product
from math import gcd, isqrt

import pytest

import verify_zero_float as v
from search import (Order, UNITS, ONE, RADIX, add, neg, join_cpp, join_python,
                    join_simple, normalize, unit6, compile_join, root, search)


@pytest.fixture(scope="session")
def exe(tmp_path_factory):
    return compile_join(tmp_path_factory.mktemp("cpp"))


def test_ast():
    assert v.ast_counts() == (0, 0, 0)


def test_constants():
    v.constants()
    v.rates()
    v.units()
    assert len(list(v.heights())) == 12


@pytest.mark.parametrize("r,k", list(product(UNITS, range(5, 8))))
def test_tighter_rounding_rejected(r, k, monkeypatch):
    entries = v.BOUNDS[r].copy()
    h, b = entries[k-5]
    entries[k-5] = h-1, b
    monkeypatch.setitem(v.BOUNDS, r, entries)
    with pytest.raises(ArithmeticError, match="height"):
        list(v.heights())
    entries[k-5] = h, b-1
    with pytest.raises(ArithmeticError, match="bits"):
        list(v.heights())


def test_bad_gain(monkeypatch):
    monkeypatch.setattr(v, "ROWS", v.ROWS[:-1]+[(2, 1, 750, 1, 12001125)])
    with pytest.raises(ArithmeticError, match="gain"):
        v.rates()


def test_roots():
    for k in range(5, 10):
        for a in (2, 3, 10, 65536, 114104, 86475, 10**30):
            assert [root(a**k+x, k) for x in (-1, 0, 1)] == [a-1, a, a]


def test_hash_collisions(exe):
    p = (1 << 61)-1
    targets = [(j*p, 0) for j in range(-4, 5)] + [(0, 0)]*2
    groups = [(targets, [(x, n) for x in targets for n in range(len(targets)+1)])]
    assert join_cpp(exe, targets, groups) == join_simple(targets, groups)
    targets = [(n << 32, 0) for n in range(1025)] + [(3, -7)]
    groups = [(targets, [(x, n) for n, x in enumerate(targets[:75])])]
    assert join_python(targets, groups) == join_simple(targets, groups) == join_cpp(exe, targets, groups)


@pytest.mark.parametrize("name", UNITS)
def test_residues(name):
    r = Order(name)
    pi = {"Z": (2, 0), "E": (1, -1), "G": (1, 1)}[name]
    d = {"Z": 2, "E": 2, "G": 3}[name]
    mod = r.power(pi, d)
    for x in product(range(-6, 7), [0] if name == "Z" else range(-6, 7)):
        if r.norm(x) % r.norm(pi):
            y = normalize(r, x)
            assert all(normalize(r, u) == y for u in r.associates(x))
            assert r.residue(y, mod) == r.residue(ONE, mod)
            assert r.bar(y) == normalize(r, r.bar(x))
        if name == "E" and gcd(r.norm(x), 6) == 1:
            assert len({unit6(r, y) for y in r.associates(x)}) == 1
    assert r.residue(ONE, mod) != r.residue(neg(ONE), mod)


def full_int(a, k, relaxed=0):
    for p in range(2, isqrt(a)+1):
        m = 0
        while a % p == 0:
            a //= p
            m += 1
        if 0 < m < ((k+1)//2 if p == relaxed else k):
            return False
    return a == 1


@pytest.mark.parametrize("k,relaxed", list(product([5, 6], [0, 2, 3])))
def test_integer(exe, k, relaxed):
    ns = {a for a in range(1, 16385) if full_int(a, k, relaxed)}
    assert ns == {a for a, _ in Order("Z").full(14, k, relaxed)[0]}
    assert not any(a+b in ns and gcd(a, b) == 1 for a, b in product(ns, repeat=2))
    assert search(exe, "Z", 14, k, relaxed, False) == (len(ns), [])


def divide_full(r, x, k):
    # All prime generators of norm <= 9 suffice when M<=256 and k>=5.
    ps = ([(1, 1), (2, 1), (2, -1), (3, 0)] if r.r == "G"
          else [(1, -1), (2, 0), (3, 1), (2, -1)])
    for p in ps:
        n = r.norm(p)
        e = 0
        while True:
            a, b = r.mul(x, r.bar(p))
            if a % n or b % n:
                break
            x = a//n, b//n
            e += 1
        if 0 < e < k:
            return False
    return r.norm(x) == 1


@pytest.mark.parametrize("name,k", list(product(["G", "E"], [5, 6])))
def test_disk(exe, name, k):
    r = Order(name)
    disk = {x for x in product(range(-296, 297), repeat=2)
            if 0 < r.norm(x) <= 256**2 and divide_full(r, x, k)}
    data, _ = r.full(8, k)
    assert disk == {y for x in data for y in r.associates(x)}
    triples = set()
    for x, y in product(disk, repeat=2):
        z = neg(add(x, y))
        if z in disk and r.coprime(x, y):
            triples.add(r.canonical([x, y, z]))
    assert search(exe, name, 8, k, verbose=False) == (len(data), sorted(triples))
    assert sorted(triples) == (v.EIS if name == "E" else [])


@pytest.mark.parametrize("name", ["G", "E"])
def test_split_prime_coprime(name):
    r = Order(name)
    a = (2, 1) if name == "G" else (3, 1)
    x, y = r.power(a, 5), r.power(r.bar(a), 5)
    assert gcd(r.norm(x), r.norm(y)) > 1 and r.coprime(x, y)
    assert not r.coprime(x, r.mul(a, y))
    assert 6*(1 << 43) < RADIX


@pytest.mark.parametrize("name", UNITS)
def test_residue_join_positive(name, exe):
    # Drop the large-prime conditions to create genuine primitive hits in
    # every branch, then compare the reduction with a direct coordinate sum.
    from search import plans
    r = Order(name)
    pi = {"Z": (2, 0), "G": (1, 1), "E": (1, -1)}[name]
    seed = {ONE, r.power(pi, 5), (31, 0), (32, 0)}
    seed.add(add(r.power(pi, 5), neg(ONE)))
    if name != "Z":
        seed.update(product(range(-5, 6), repeat=2))
    basis = set()
    for z in seed:
        n = r.norm(z)
        p = r.norm(pi)
        if not n or (n % p == 0 and n % p**5):
            continue
        if name == "E" and n % 2 == 0 and n % 1024:
            continue
        basis.update(min(r.associates(y)) for y in (z, r.bar(z)))
    all_terms = {y for x in basis for y in r.associates(x)}
    direct = {r.canonical([x, y, neg(add(x, y))]) for x in basis for y in all_terms
              if add(x, y) in all_terms and r.coprime(x, y)}
    reduced = set()
    for tag, targets, groups in plans(r, sorted(basis), 5):
        hits = join_cpp(exe, targets, groups)
        assert hits == join_simple(targets, groups)
        count = 0
        for g, i, j, t in hits:
            ys, rows = groups[g]
            x, y = rows[i][0], ys[j]
            if r.coprime(x, y):
                count += 1
                triple = [x, y, neg(targets[t])]
                reduced.add(r.canonical(triple))
                reduced.add(r.canonical([r.bar(z) for z in triple]))
        assert count, tag
    assert reduced == direct
