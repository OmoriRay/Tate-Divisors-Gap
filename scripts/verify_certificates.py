"""Finite verification for v4.0.0 (2026-12-29). Python 3.10+, no dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, lcm, prod
from operator import itemgetter


def compose(g, h):
    return tuple(g[i] for i in h)


def generated(gens, unit):
    seen, stack = {unit}, [unit]
    while stack:
        a = stack.pop()
        for b in gens:
            c = compose(a, b)
            if c not in seen:
                seen.add(c)
                stack.append(c)
    return frozenset(seen)


def subgroups(group):
    unit = min(group)
    seed = frozenset([unit])
    seen, stack = {seed}, [seed]
    while stack:
        h = stack.pop()
        yield h
        for x in sorted(group - h):
            k = generated(h | {x}, unit)
            if k not in seen:
                seen.add(k)
                stack.append(k)


def cosets(group, h):
    unused = set(group)
    while unused:
        g = min(unused)
        yield g
        unused.difference_update(compose(g, x) for x in h)


def blocks(group, n):
    return sorted({tuple(sorted({g[i] for g in group})) for i in range(n)})


def move(g, powers):
    out = [0] * len(powers)
    for i, a in enumerate(powers):
        out[g[i]] = a
    return tuple(out)


def expand(factors, caps):
    poly = Counter({(0,) * len(caps): 1})
    for block in factors:
        new = Counter()
        for m, value in poly.items():
            for i in block:
                if m[i] < caps[i]:
                    v = list(m)
                    v[i] += 1
                    new[tuple(v)] += value
        poly = new
    return poly


def index(rows, rank):
    """Euclidean row operations over Z. Zero denotes deficient rank."""
    rows = [list(row) for row in rows]
    result = 1
    for j in range(rank):
        rows = [v for v in rows if any(v)]
        if not any(v[j] for v in rows):
            return 0
        while True:
            pivot = min((v for v in rows if v[j]), key=lambda v: abs(v[j]))
            rows.remove(pivot)
            rows = [[a - (v[j] // pivot[j]) * b for a, b in zip(v, pivot)]
                    for v in rows]
            if not any(v[j] for v in rows):
                break
            rows.append(pivot)
        result *= abs(pivot[j])
    return result


def smith(matrix):
    """Smith pivots by unimodular operations."""
    a = [list(row) for row in matrix]
    diag = []
    while a and a[0]:
        pos = next(((i, j) for i, row in enumerate(a)
                    for j, x in enumerate(row) if x), None)
        if pos is None:
            break
        i, j = pos
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        while True:
            if a[0][0] < 0:
                a[0] = [-x for x in a[0]]
            p = a[0][0]
            for i in range(1, len(a)):
                if a[i][0]:
                    q = a[i][0] // p
                    a[i] = [x - q*y for x, y in zip(a[i], a[0])]
                    if a[i][0]:
                        a[0], a[i] = a[i], a[0]
                        break
            else:
                for j in range(1, len(a[0])):
                    if not a[0][j]:
                        continue
                    q = a[0][j] // p
                    for row in a:
                        row[j] -= q * row[0]
                    if a[0][j]:
                        for row in a:
                            row[0], row[j] = row[j], row[0]
                        break
                else:
                    bad = next((r for r in a[1:] if any(x % p for x in r)), None)
                    if bad is None:
                        break
                    a[0] = [x + y for x, y in zip(a[0], bad)]
        diag.append(p)
        a = [row[1:] for row in a[1:]]
    assert all(y % x == 0 for x, y in zip(diag, diag[1:]))
    return diag


def factors(values):
    # Sort primary valuations without factoring: compare-exchange with gcd and lcm.
    out = []
    for v in values:
        for i, x in enumerate(out):
            out[i], v = gcd(x, v), lcm(x, v)
        out.append(v)
    return out


def check_closure(group, monomials):
    """Test iteration on orbit bases at every subgroup of a finite example."""
    basis, divisor = {}, {}
    for h in subgroups(group):
        basis[h], divisor[h] = [], {}
        for m in monomials:
            if m in divisor[h]:
                continue
            orbit = {move(g, m) for g in h}
            kernel = sum(all(not a or g[i] == i for i, a in enumerate(m)) for g in h)
            b = len(h) // (len(orbit) * kernel)
            divisor[h].update(dict.fromkeys(orbit, b))
            basis[h].append((orbit, b))

    # Multiply scaled orbit sums, dropping terms in the monomial ideal.
    for h, rows in basis.items():
        for (left, a), (right, b) in combinations_with_replacement(rows, 2):
            coeffs = Counter(tuple(i+j for i, j in zip(x, y)) for x in left for y in right)
            for m, count in coeffs.items():
                if m in monomials:
                    assert count*a*b % divisor[h][m] == 0
        for k in basis:
            if not k < h:
                continue
            reps = list(cosets(h, k))
            for orbit, b in basis[k]:
                counts = Counter(move(g, m) for g in reps for m in orbit)
                assert all(count*b % divisor[h][m] == 0 for m, count in counts.items())
            assert all(divisor[h][m] % divisor[k][m] == 0 for m in monomials)
        for g in group:
            inv = tuple(g.index(i) for i in range(len(g)))
            conjugate = frozenset(compose(g, compose(x, inv)) for x in h)
            assert all(divisor[conjugate][move(g, m)] == b for m, b in divisor[h].items())


def verify_group(group, caps, weights=None, forbidden=()):
    # Extra permuted positions beyond len(caps) model a nonfaithful action.
    n = len(caps)
    ordinary = weights is None and not forbidden
    weights = weights or (1,) * n
    e = sum(a*w for a, w in zip(caps, weights))

    def survives(m):
        return not any(all(x >= y for x, y in zip(m, f)) for f in forbidden)

    big = blocks(group, n)
    basis = defaultdict(list)
    monomials = {m for m in product(*(range(c + 1) for c in caps)) if survives(m)}
    check_closure(group, monomials)
    for m in sorted(monomials):
        if min(move(g, m) for g in group) == m:
            basis[sum(a*w for a, w in zip(m, weights))].append(m)
    all_rows = defaultdict(list)
    count = 0
    for h in subgroups(group):
        count += 1
        reps = list(cosets(group, h))
        small = blocks(h, n)
        k = prod(factorial(len(b) * caps[b[0]]) // factorial(caps[b[0]]) ** len(b)
                 for b in small)
        by_degree = defaultdict(list)
        for length in range(sum(caps) + 1):
            for word in combinations_with_replacement(small, length):
                d = sum(weights[b[0]] for b in word)
                image = Counter()
                for m, value in expand(word, caps).items():
                    if not survives(m):
                        continue
                    for g in reps:
                        image[move(g, m)] += value
                if not image:
                    continue
                row = [image[m] for m in basis[d]]
                for m, v in zip(basis[d], row):
                    assert all(image[move(g, m)] == v for g in group)
                by_degree[d].append(row)
        for d, rows in by_degree.items():
            all_rows[d].extend(rows)
            if ordinary and d == e - 1:
                assert all(sum(bool(a) for a in row) == 1 for row in rows)
                for j, m in enumerate(basis[d]):
                    pos, = (i for i in range(n) if m[i] < caps[i])
                    orbit = next(b for b in big if pos in b)
                    assert gcd(*(row[j] for row in rows)) * len(orbit) == len(reps) * k
    for d, mons in basis.items():
        multipliers = [len({tuple(g[i] for i, a in enumerate(m) if a)
                        for g in group if move(g, m) == m}) for m in mons]
        rows = all_rows[d]
        assert all(all(a % b == 0 for a, b in zip(row, multipliers)) for row in rows)
        # Index equality proves simultaneous generation, beyond coordinate gcds.
        assert index(rows, len(mons)) == prod(multipliers)
        assert smith(rows) == factors(multipliers)
    assert set(basis) == set(all_rows)
    return count, len(basis)


def cyclic(sizes):
    return frozenset(tuple(sum(sizes[:i]) + (j + t) % s
                           for i, s in enumerate(sizes) for j in range(s))
                     for t in range(lcm(*sizes)))


def transfers():
    s3 = frozenset(permutations(range(3)))
    s4 = frozenset(permutations(range(4)))
    dihedral = generated([(1, 2, 3, 0), (0, 3, 2, 1)], (0, 1, 2, 3))
    cases = [(s3, (3,) * 3), (s4, (1,) * 4), (s4, (2,) * 4),
             (dihedral, (2,) * 4), (cyclic((1, 2)), (1,) * 3),
             (cyclic((2, 3)), (2, 2, 1, 1, 1)), (cyclic((1, 4)), (1,) * 5),
             (cyclic((2, 4)), (2, 2)), (cyclic((1, 3)), (2,)),
             (frozenset(g + (3,) for g in s3), (1, 1, 1, 2))]
    cases += [(cyclic((2, 2)), (2, 2, 2, 2), (1, 1, 2, 2),
               ((1, 0, 0, 1), (0, 1, 1, 0))),
              (s3, (2,) * 3, (2,) * 3, ((1, 1, 1),)),
              (s3, (0, 0, 0), (3, 3, 3))]
    subgroup_counts, degrees = zip(*(verify_group(*case) for case in cases))
    assert (sum(subgroup_counts), sum(degrees)) == (110, 79)
    print(f"PASS Theorem A: {sum(subgroup_counts)} subgroup cases, {sum(degrees)} degree lattices and iteration closure")


def compositions(n, d):
    if n == 1:
        yield (d,)
    else:
        for a in range(d + 1):
            for tail in compositions(n - 1, d - a):
                yield (a,) + tail


def multipliers(group, n, d):
    unseen = set(compositions(n, d))
    while unseen:
        m = min(unseen)
        orbit = {move(g, m) for g in group}
        unseen -= orbit
        kernel = sum(all(not x or g[i] == i for i, x in enumerate(m)) for g in group)
        yield m, len(group) // (len(orbit) * kernel)


def symmetric(m):
    return prod(factorial(v) for x, v in Counter(m).items() if x)


def standard_actions():
    for n in range(3, 7):
        sym = frozenset(permutations(range(n)))
        alt = frozenset(g for g in sym if sum(a > b for i, a in enumerate(g)
                                              for b in g[i+1:]) % 2 == 0)
        rotations = cyclic((n,))
        reflections = [tuple((j-i) % n for i in range(n)) for j in range(n)]
        dih = rotations.union(reflections)
        for d in range(1, n+2):
            sm = dict(multipliers(sym, n, d))
            assert all(v == symmetric(m) for m, v in sm.items())
            am = []
            for m, f in sm.items():
                v = f if m.count(0) >= 2 else f // gcd(f, 2)
                am.extend([v] * (1 + (len(set(m)) == n)))
            assert sorted(am) == sorted(v for _, v in multipliers(alt, n, d))
            for group in (rotations, dih):
                values = []
                for m, v in multipliers(group, n, d):
                    h = next(j for j in range(1, n+1) if m[j:]+m[:j] == m)
                    t = n // h
                    if group == dih:
                        fixed = [g for g in reflections if move(g, m) == m]
                        if fixed and not any(all(g[i] == i or not x
                                                 for i, x in enumerate(m)) for g in fixed):
                            t *= 2
                    assert v == t
                    values.append(v)
                if group == rotations:
                    assert lcm(*values) == gcd(n, d)
                if n == d:
                    assert lcm(*values) == len(group)
    for a, b in [(2, 2), (2, 3), (3, 2)]:
        n = a*b
        wreath = frozenset(tuple(a*outer[i]+inside[i][j] for i in range(b) for j in range(a))
                           for outer in permutations(range(b))
                           for inside in product(permutations(range(a)), repeat=b))
        assert len(wreath) == factorial(a)**b * factorial(b)
        for d in range(1, n+2):
            types = set()
            for m, v in multipliers(wreath, n, d):
                parts = [tuple(sorted(m[i:i+a])) for i in range(0, n, a)]
                key = tuple(sorted(x for x in parts if any(x)))
                assert key not in types
                types.add(key)
                assert v == prod(factorial(k) * symmetric(x)**k for x, k in Counter(key).items())
            assert len(types) == len({tuple(sorted(tuple(sorted(m[i:i+a]))
                                                  for i in range(0, n, a) if any(m[i:i+a])))
                                      for m in compositions(n, d)})
    print("PASS Theorem A: symmetric, alternating, cyclic, dihedral and wreath actions")


def pattern_order(h, n, d):
    # Assemble the rational series on moved letters and restore fixed letters.
    moved = [i for i in range(n) if any(g[i] != i for g in h)]
    r = len(moved)
    group = {tuple(moved.index(g[i]) for i in moved) for g in h}
    total = 1
    for levels in range(1, r+1):
        if levels*(levels+1)//2 > d:
            break
        for m in product(range(levels+1), repeat=r):
            if any(i not in m for i in range(1, levels+1)):
                continue
            if min(move(g, m) for g in group) != m:
                continue
            b = len({tuple(g[i] for i, x in enumerate(m) if x)
                     for g in group if move(g, m) == m})
            coeff = [1] + [0]*d
            for i in range(1, levels+1):
                size = sum(x >= i for x in m)
                coeff = ([0]*size + coeff)[:d+1]
                for j in range(size, d+1):
                    coeff[j] += coeff[j-size]
            for _ in range(n-r):
                for j in range(1, d+1):
                    coeff[j] += coeff[j-1]
            total *= b ** coeff[d]
    return total


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def labelled_groups(n):
    """Expand conjugacy representatives using normalizer orbits of right cosets.
    Store every labelled subgroup; check its size via the orbit enumerator.
    """
    p = list(permutations(range(n)))
    idx = {a: i for i, a in enumerate(p)}
    bits = [1 << j for j in range(len(p))]
    # Right multiplication permutes tuple positions.
    right = []
    for b in p:
        permute = itemgetter(*b)
        right.append([idx[permute(a)] for a in p])
    adj = [p[0][:j] + (j+1, j) + p[0][j+2:] for j in range(n-1)]
    conj = [[bits[idx[compose(t, compose(a, t))]] for a in p] for t in adj]
    inverses = [idx[tuple(g.index(j) for j in range(n))] for g in p]
    reps, known = [(1, ())], {1}
    for h, gens in reps:
        outside = (1 << len(p)) - 1 - h
        members = list(indices(h))
        # Conjugation by t normalizes H iff it sends each generator into H.
        normalizer = [(t, inv) for t, inv in enumerate(inverses)
                      if all(h & bits[right[inv][right[g][t]]] for g in gens)]
        while outside:
            x = (outside & -outside).bit_length() - 1
            for t, inv in normalizer:
                y = right[inv][right[x][t]]
                if outside & bits[y]:
                    outside ^= sum(bits[right[y][u]] for u in members)
            newgens = gens + (x,)
            paths = members.copy()
            size_mask = h
            for a in paths:
                for b in newgens:
                    ab = right[b][a]
                    if not size_mask & bits[ab]:
                        size_mask |= bits[ab]
                        paths.append(ab)
            if size_mask in known:
                continue
            reps.append((size_mask, newgens))
            orbit = [size_mask]
            known.add(size_mask)
            for mask in orbit:
                for row in conj:
                    other = sum(row[i] for i in indices(mask))
                    if other not in known:
                        known.add(other)
                        orbit.append(other)
    return p, sorted(known), len(reps)


def restricted_extrema(n, p, scores, second):
    # Enumerate the cyclic subgroup of each permutation, retaining one generator.
    position = {g: i for i, g in enumerate(p)}
    generators = {}
    for g in p:
        h, power = 1, g
        while power != p[0]:
            h |= 1 << position[power]
            power = compose(power, g)
        generators[h] = g
    assert generators.keys() <= scores.keys()
    assert len(generators) == (2, 5, 17, 67, 362, 2039)[n-2]
    cyclic_max = max(scores[h] for h in generators)
    exponent = dict(finite_coefficients((2,)))[n][0]
    assert cyclic_max == (3 if n == 3 else 2**exponent)
    winners = [h for h in generators if scores[h] == cyclic_max]
    moved = 3 if n == 3 else 2
    assert len(winners) == comb(n, moved)
    seen = set()
    for h, g in generators.items():
        sizes = tuple(sorted(map(len, blocks([p[i] for i in indices(h)], n))))
        if sizes not in seen:
            group = [p[i] for i in indices(h)]
            assert scores[h] == pattern_order(group, n, n)
            assert scores[h] == prod(b for _, b in multipliers(group, n, n))
            seen.add(sizes)
        assert (scores[h] == cyclic_max) == (sum(i != j for i, j in enumerate(g)) == moved)
    assert len(seen) == (2, 3, 5, 7, 11, 15)[n-2]

    abelian = set()
    for h in scores:
        group = [p[i] for i in indices(h)]
        if all(compose(g, x) == compose(x, g) for i, g in enumerate(group) for x in group[:i]):
            abelian.add(h)
    assert len(abelian) == (2, 5, 21, 87, 612, 3649)[n-2]
    assert generators.keys() <= abelian
    abelian_max = max(scores[h] for h in abelian)
    assert abelian_max == {2: 2, 3: 3, 4: 64}.get(n, second)
    if n >= 5:
        assert all(h in abelian for h in scores if scores[h] == second)
    print(f"PASS Theorem A: d={n}, abelian={len(abelian)}, max={abelian_max}, "
          f"cyclic={len(generators)}, max={cyclic_max}, winners={len(winners)}")


def extrema():
    assert factors([4, 6, 9]) == [1, 6, 36]
    for n, count, classes, target in (
            (2, 2, 2, 2), (3, 6, 4, 6), (4, 30, 11, 96),
            (5, 156, 19, 221184), (6, 1455, 56, 2**46 * 3**11),
            (7, 11300, 96, 2**166 * 3**39)):
        p, subs, nc = labelled_groups(n)
        assert (len(subs), nc) == (count, classes)
        # Group words with identical stabilizer and pointwise kernel in S_n.
        masks = Counter()
        @cache
        def setwise(subset):
            return sum(1 << i for i, g in enumerate(p) if all(g[j] in subset for j in subset))

        for m in compositions(n, n):
            fixed = point = (1 << len(p)) - 1
            for level in set(m) - {0}:
                cells = tuple(i for i, v in enumerate(m) if v == level)
                fixed &= setwise(cells)
                for i in cells:
                    point &= setwise((i,))
            masks[fixed, point] += 1
        assert sum(masks.values()) == comb(2*n-1, n)
        by_index = defaultdict(list)
        for h in subs:
            order = h.bit_count()
            hist = Counter()
            for (f, k), times in masks.items():
                stabilizer = (h & f).bit_count()
                b, rem = divmod(stabilizer, (h & k).bit_count())
                assert not rem
                hist[b] += times * stabilizer
            assert all(x % order == 0 for x in hist.values())
            spectrum = {b: x//order for b, x in sorted(hist.items()) if b > 1}
            score = prod(b**x for b, x in spectrum.items())
            assert lcm(*spectrum) == order
            if n <= 5:
                group = [p[i] for i in indices(h)]
                assert score == pattern_order(group, n, n)
                if n == 4:
                    orbits = tuple(sorted(map(len, blocks(group, n))))
                    attainable = {
                        (1, 1, 1, 1): {1: {1}},
                        (1, 1, 2): {2: {16}},
                        (1, 3): {3: {3}, 6: {48}},
                        (2, 2): {2: {8}, 4: {64}},
                        (4,): {4: {8, 32}, 8: {64}, 12: {24}, 24: {96}},
                    }
                    assert score in attainable[orbits][order]
                    assert score == prod(b for _, b in multipliers(group, n, n))
            if n == 5 and order == 120:
                assert score == 2880
                print("PASS Theorem A: S5:", score, spectrum)
            by_index[score].append((h, spectrum))
        best, second = sorted(by_index, reverse=True)[:2]
        scores = {h: value for value, groups in by_index.items() for h, _ in groups}
        restricted_extrema(n, p, scores, second)
        winners = []
        for h, spectrum in by_index[best]:
            moved = {j for i in indices(h) for j in range(n) if p[i][j] != j}
            winners.append((h.bit_count(), len(moved), spectrum))
        assert best == target
        if n < 5:
            assert len(winners) == 1 and winners[0][:2] == (factorial(n), n)
        else:
            a, c = (dict(finite_coefficients((i,)))[n][0] for i in (2, 3))
            assert winners == [(6, 3, {2: a-c, 6: c})] * comb(n, 3)
            triple = [g + tuple(range(3, n)) for g in permutations(range(3))]
            assert pattern_order(triple, n, n) == best
            b = dict(finite_coefficients(DOUBLE))[n][0]
            assert second == 2**(a+b) == 2**{5: 16, 6: 60, 7: 216}[n]
            pairings = Counter()
            for h, _ in by_index[second]:
                group = [p[i] for i in indices(h)]
                pairs = [block for block in blocks(group, n) if len(block) > 1]
                assert all(len(block) == 2 for block in pairs)
                assert len(group) == 2**len(pairs)  # full product, no linked swaps
                if not pairings[len(pairs)]:
                    assert pattern_order(group, n, n) == second
                pairings[len(pairs)] += 1
            expected = {2: 3 * comb(n, 4)}
            if n == 6:
                expected[3] = 15
            assert pairings == expected
            print(f"PASS Theorem A: d={n} second index 2^{a+b}, pair counts {dict(pairings)}")
        print(f"PASS Theorem A: d={n}: groups={count}, classes={nc}, max={best}, "
              f"winners={len(winners)}, (order,moved,hist)={winners[0]}")


START = 100  # The estimates with the conditioning ratio apply from here on.
LIMIT_P, LIMIT_Q = F(1, 12), F(1, 56)
LOWER_3, UPPER_3 = F(19, 12), F(8, 5)
DOUBLE, TRIPLE = (2, 2), (2, 2, 2)
EXCEPTIONS = {(5, (5,)), (6, TRIPLE)}


def cycle_types(u, least=2):
    """All partitions of u into parts >= least, in sorted order."""
    if u == 0:
        yield ()
    for length in range(least, u + 1):
        for rest in cycle_types(u - length, length):
            yield (length,) + rest


def log_cap(length):
    """Ceiling of 5 log_2(length), divided by 5, computed via integers."""
    power = length**5
    exponent = (power - 1).bit_length()
    assert 2**(exponent - 1) < power <= 2**exponent
    return F(exponent, 5)


def check_small_orbit_orders():
    counts, failures = [], []
    for n in range(2, 8):
        count = 0
        for k in range(1, n):
            for order in range(n, n * factorial(n - k) + 1, n):
                if factorial(n) % order or 2 * order >= factorial(n):
                    continue
                count += 1
                bound = F(2**k * 3**(n - 1 - k))
                for p in (5, 7):
                    if order % p == 0:
                        bound *= F(p, 3)
                if bound < order:
                    failures.append((n, k, order, bound))
        counts.append(count)
        if n >= 3:
            odd_length = n if n % 2 else n - 1
            assert factorial(n - 2) * odd_length**2 >= factorial(n) // 2
    assert counts == [0, 0, 5, 14, 35, 77]
    assert failures == [(6, 2, 144, 108)]
    assert 144 // 6 == factorial(4) > factorial(2) * factorial(3)
    assert 2**2 * 3**2 * 4 == 144
    print("PASS Theorem A: Small orbit order table:", counts, "one resolved exception (6, 2, 144)")


def check_large_orbit_line():
    # At n=8 the chord has the steepest descent and n times its mean is largest.
    slope = (F(3, 2) - F(15, 8 * 8)) / 6
    assert slope == F(27, 128)
    assert F(3, 2) - 2 * slope > 1
    assert F(3, 2) - 4 * slope > F(1, 2)
    assert F(3, 2) > F(15, 16)
    mean = F(3, 2) - 5 * slope
    assert mean == F(57, 128) and 8 * mean == F(27, 8) + F(9, 8 * 6)
    assert factorial(8)**(57 * 50) < 2**(896 * 49)


def check_swap_cosets():
    # Six letters suffice for the union of three transpositions.
    def cycle_type(g):
        return tuple(sorted(len(b) for b in blocks(generated([g], unit), 6) if len(b) > 1))

    unit = tuple(range(6))
    swaps = [g for g in permutations(unit) if sum(i != x for i, x in enumerate(g)) == 2]
    s, t = (1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 4, 5)
    d = generated([s, t], unit)
    types = Counter(tuple(sorted(cycle_type(compose(x, y)) for y in d)) for x in swaps if x not in d)
    assert types == {((2,), DOUBLE, DOUBLE, TRIPLE): 1,
                     ((2,), DOUBLE, (2, 3), (3,)): 8,
                     ((2,), (3,), (3,), (4,)): 4}
    assert F(3, 2) + 2 * F(7, 8) + F(1, 2) == F(15, 4) < 4 * F(49, 50)
    assert F(3, 2) / 2 + F(1, 3) == F(13, 12)
    assert (1 + 5 * F(1, 2)) / 6 == F(7, 12)
    assert (F(13, 12) + F(7, 12)) / 2 == F(5, 6) < F(9, 10)
    assert (2 * F(3, 2) + 1) / 4 == (3 * F(3, 2) + 3 + F(1, 2)) / 8 == 1
    print("PASS Theorem A: all 13 outside transpositions in the two-swap coset table")


def check_support_tail():
    # Base cases and ratio comparisons for the independent model.
    assert 2**2 >= 3 and 2**2 - 1 == 3
    assert UPPER_3 < 2 and 4 <= 2**(4 - 2) and 5 < 2**3
    assert F(3, 56) * UPPER_3 < F(7, 72)
    assert F(8, 16 * 15) < F(1, 18)
    assert F(5 * 3, 32 * 31) < F(1, 18)
    assert (F(2, 4) + F(3, 8) * UPPER_3) / 21 < F(1, 18)
    assert F(6, 4 * 3**3) == F(1, 18) and 7**2 < 3 * 6**2
    assert F(7, 4 * 7 * 3**2) < F(15, 8 * 7 * 9)
    assert F(8**2, 4 * 3**4) == F(16, 81) < F(15, 8 * 9) and 9**4 < 3 * 8**4
    # Conditioning when u >= 16.
    assert F(comb(2, 1), 4) == F(1, 2)
    assert 16 + 1 <= 4 * 16
    assert 81 * 16**5 * 8**2 < 15**2 * 3**16
    assert 17**5 < 3 * 16**5
    assert 16**4 == 2**16 and 17**4 < 2 * 16**4
    assert F(15, 32) < F(1, 2)


def check_geometric_moments():
    for u, loss, correction in ((2, F(53, 72), F(17, 216)),
                                (3, F(585, 784), F(69, 2744))):
        x = F(1, 2**u)
        first = x / (1 - x)
        second = x * (1 + x) / (1 - x)**2
        moment = u**2 * second - 3 * u * first + 2
        assert (moment - (1 - x)) / 2 == loss < F(3, 4)
        assert x**2 / (1 - x) == (LIMIT_P if u == 2 else LIMIT_Q)
        assert x**2 / (1 - x) * (F(u + 1, 2) - moment / 4) == correction


def check_expansions():
    # Compare the logarithmic derivative with direct multiplication of
    # truncated series and evaluate the binomial moments by differences.
    order = 5
    rows = []
    for a, k in [(2, 1), (3, 1), (2, 2)]:
        u = a * k
        x = F(1, 2**a)
        ratio = x / (1 - x)
        grid = []
        for y in range(2 * order + 3):
            j = a * (1 + y)
            numerator = list(range(1, j)) + list(range(1, u + 1))
            denominator = [F(i, 2) for i in range(1, u + j + 1)]
            series = [F(1)] + [F()] * order
            for t in numerator:
                for b in range(order, 0, -1):
                    series[b] -= t * series[b-1]
            for t in denominator:
                for b in range(1, order + 1):
                    series[b] += t * series[b-1]
            for b in range(1, order + 1):
                assert b * series[b] == sum(series[b-s] * (
                    sum(t**s for t in denominator) - sum(t**s for t in numerator))
                    for s in range(1, b + 1))
            for d in (j + u, j + u + 7):
                value = prod(1 - F(i, d) for i in numerator) / prod(1 - t/d for t in denominator)
                assert value == F(2**(u+j)*comb(2*d-u-j-1, d-j), comb(2*d-1, d))
            grid.append(series)
        row = []
        for b, diff in enumerate(zip(*grid)):
            mean = F()
            for i in range(2*b + 1):
                mean += diff[0] * comb(k+i-1, i) * ratio**i
                diff = [v - w for w, v in zip(diff, diff[1:])]
            assert diff and not any(diff)
            row.append(x * ratio**k * mean)
        rows.append(row[:3])
    p, q, r = rows
    assert p == [LIMIT_P, F(17, 216), F(115, 1296)]
    assert q == [LIMIT_Q, F(69, 2744), F(24309, 537824)]
    assert r == [F(1, 36), F(1, 72), F(-37, 3888)]
    assert [a+b for a, b in zip(p, r)] == [F(1, 9), F(5, 54), F(77, 972)]
    print("PASS Theorem A: exact second-order terms, recurrence and degree tests through order five")


def check_conditioning():
    d = START
    # Lower bound for p, and the comparison log_2(3) q > p/3.
    assert F(3, 2) * (1 - F(3, 4 * (d - 3))) > F(3 * d, 4 * (d - 3))
    assert LOWER_3 * LIMIT_Q * (1 - F(3, 4 * (d - 4))) > LIMIT_P / 3
    mean = 2 + 4 * F(1, 3)
    assert 8 * F(4, 9) + (mean - 5) * (mean - 6) == 8
    assert 1 - F(1, d - 5) == F(94, 95) > F(49, 50)
    for u, target in ((4, F(15, 8)), (6, F(3))):
        # E[1 - J_u(j)/R_u] from selected degrees of the marked pair.
        k = u // 2
        degrees = (2, 4, 8, 10) if u == 4 else (2, 4)
        saved = F()
        for j in degrees:
            weight = F(comb(j // 2 + k - 2, k - 1) * 3**k, 4**(j // 2 + k - 1))
            s = F((j - u - 1) * (j - u - 2), 4)
            saved += weight * s / (1 + s / d)
        cost = F(3 * d, 4 * (d - 3)) + F((u - 2) * d, 2 * (d - u))
        assert saved > target > cost, (u, saved, target, cost)
    print("PASS Theorem A: Conditioning estimates and first-order coefficients: OK")


def check_slacks(rows, expected):
    """Check all domain sizes, exact minima and the complete lists of witnesses."""
    assert rows.keys() == expected.keys()
    for label, (count, minimum, *witnesses) in expected.items():
        values = rows[label]
        least = min(values.values())
        where = sorted(key for key, value in values.items() if value == least)
        assert (len(values), least, where) == (count, minimum, witnesses), (label, least, where)
        print(f"PASS Theorem A: {label}, {count} cases, minimum {least} at {where}")


def check_infinite_and_large_d(types):
    rows = defaultdict(dict)
    baseline = 4 * LIMIT_P / 3
    assert baseline == F(1, 9) and LOWER_3 * LIMIT_Q > LIMIT_P / 3
    d = START
    for lengths in types:
        u = sum(lengths)
        fixed = F(1, prod(2**i - 1 for i in lengths))
        w = fixed * sum(F(i, 2**i) * log_cap(i) for i in lengths)
        v = fixed * sum(F(i, 2**i) for i in lengths)
        assert w <= baseline and (w == baseline) == (lengths == DOUBLE)
        if u >= 4 and lengths != DOUBLE:
            assert w <= baseline/2 and (w == baseline/2) == (lengths == TRIPLE)
        if u >= 7:
            assert u*v < 15*baseline/8
        if lengths in (DOUBLE, TRIPLE):
            assert w == v == (baseline if lengths == DOUBLE else baseline / 2)
            continue  # Handled by the strict savings in check_conditioning.
        factor = (1 - F(3, 4 * (d - 3))) * prod(
            1 - F(1, 2 * (d - i)) for i in range(3, u + 1)
        )
        rows["E-9w"][lengths] = factor - 9*w
        if lengths == (3,):
            rows["7E/8-9w"][lengths] = 7*factor/8 - 9*w
        if u >= 4:
            rows["E-18w"][lengths] = factor - 18*w
        if u >= 7:
            rows["15E/8-9uv"][lengths] = 15*factor/8 - 9*u*v
    check_slacks(rows, {
        "E-9w": (172, F(568331, 2634520), (3,)),
        "7E/8-9w": (1, F(1945973, 21076160), (3,)),
        "E-18w": (171, F(217754823, 6407152640), (2, 3)),
        "15E/8-9uv": (165, F(690255241671277, 28268117270986752), (2,)*4),
    })
    print(f"PASS Theorem A: Limit and d >= {START}: {len(types)} cycle types with 3 <= u <= 15")


def finite_coefficients(lengths):
    """For each d return the coefficients at d-i, one per marked cycle i."""
    a = [1] + [0] * (START - 1)
    for i in lengths:
        for j in range(i, START):
            a[j] += a[j - i]
    for d in range(sum(lengths), START):
        yield d, tuple(a[d - i] for i in lengths)
        a = list(accumulate(a))  # Restore one more fixed letter.


def cross_check_coefficients(types):
    """Independent enumeration and direct summation over the moved degree."""
    all_types = {t for k in range(1, 8)
                 for t in combinations_with_replacement(range(2, 16), k) if sum(t) <= 15}
    assert all_types == set(types) | {(2,)}
    rows = 0
    for lengths in all_types:
        moved = [1] + [0] * (START - 1)
        for i in lengths:
            moved = [sum(moved[j::-i]) for j in range(START)]
        for d, coeffs in finite_coefficients(lengths):
            free = d - sum(lengths)
            for i, value in zip(lengths, coeffs):
                degree = d - i
                if free == 0:
                    assert value == moved[degree]
                else:
                    assert value == sum(moved[j] * comb(free + degree - j - 1, free - 1)
                                        for j in range(degree + 1))
            rows += 1
    assert rows == 15368
    print(f"PASS Theorem A: Independent coefficient cross-check: {rows} rows")


def check_finite_degrees(types):
    p = {d: a for d, (a,) in finite_coefficients((2,))}
    q = {d: a for d, (a,) in finite_coefficients((3,))}
    r = {d: row[0] for d, row in finite_coefficients(DOUBLE)}
    multipliers = [prod(factorial(m) for m in Counter(t).values()) for t in cycle_types(4, 1)]
    assert sorted(multipliers) == [1, 1, 2, 2, 24]
    assert (p[4], q[4], 2**p[4] * 3**q[4], prod(multipliers)) == (4, 1, 48, 96)
    assert [(p[d], q[d]) for d in (5, 6, 7)] == [(13, 3), (46, 11), (166, 39)]
    rows = defaultdict(dict)
    for d in range(5, START):
        a, c = p[d], q[d]
        base, target = F(4*a, 3), a+r[d]
        rows["12A-N"][d] = 12*a - comb(2*d-1, d)
        rows["19C/12-A/3"][d] = LOWER_3*c - F(a, 3)
        rows["7l/8-24C/5"][d] = 7*base/8 - 3*UPPER_3*c
        rows["l-U"][d] = base - target
        rows["U-9l/10"][d] = target - 9*base/10
        if d >= 8:
            rows["U-49l/50"][d] = target - 49*base/50
    for lengths in types:
        u = sum(lengths)
        costs = [i * log_cap(i) for i in lengths]
        for d, coeffs in finite_coefficients(lengths):
            if d < 5:
                continue
            key = d, lengths
            w = sum(c * a for c, a in zip(costs, coeffs))
            v = sum(i * a for i, a in zip(lengths, coeffs))
            base, target = F(4*p[d], 3), p[d]+r[d]
            rows["l-w"][key] = base - w
            rows["U-w"][key] = target - w
            if u >= 4 and lengths != DOUBLE and key not in EXCEPTIONS:
                rows["l/2-w"][key] = base/2 - w
            if u >= 7:
                rows["15l/8-uv"][key] = 15*base/8 - u*v
            if lengths == (4,) and d <= 7:
                total = 2*p[d] + 6*UPPER_3*q[d] + w
                assert total == F({5: 314, 6: 1108, 7: 3932}[d], 5)
                rows["four-cycle"][key] = 4*target - total
            if lengths == TRIPLE:
                gap = 4*target - (2*p[d] + 8*r[d] + w)
                rows["three swaps"][key] = gap
                if d > 6:
                    rows["three swaps strict"][key] = gap
            if key in EXCEPTIONS:
                assert w == {5: 12, 6: 36}[d]
    assert (p[6], r[6]) == (46, 14)
    assert F(3 * 92 + 3 * 56 + 36, 8) == 60 < F(4 * p[6], 3)
    check_slacks(rows, {
        "12A-N": (95, 30, 5),
        "19C/12-A/3": (95, F(5, 12), 5),
        "7l/8-24C/5": (95, F(23, 30), 5),
        "l-U": (95, F(4, 3), 5, 6),
        "U-9l/10": (95, F(2, 5), 5),
        "U-49l/50": (92, F(14, 15), 8),
        "l-w": (15266, F(44, 15), (5, (3,))),
        "U-w": (15266, F(8, 5), (5, (3,))),
        "l/2-w": (15074, F(2, 3), (5, (4,))),
        "15l/8-uv": (14415, 245, (8, (2,)*4)),
        "four-cycle": (3, F(6, 5), (5, (4,))),
        "three swaps": (94, 0, (6, TRIPLE)),
        "three swaps strict": (93, 72, (7, TRIPLE)),
    })


def check_cyclic_bounds(types):
    assert 256*12**3 < 3**12 and 13**3 < 3*12**3
    short = 1/(1-F(7, 108))
    medium = 1/(1-F(12, 98))
    assert short == F(108, 101) and medium == F(49, 43)
    assert short/9 < F(1, 8) and short/18 < F(1, 16)
    assert (medium*F(7, 4))**2 < F(3**7, 16**2)
    pairs = dict(finite_coefficients((2,)))
    rows = defaultdict(dict)
    for lengths in types:
        if sum(lengths) > 11:
            continue
        inv = max(lengths) == 2
        if sum(lengths) < 6 and not inv:
            limit = sum(F(i, 2**i) for i in lengths) / prod(2**i-1 for i in lengths)
            assert short * limit < F(1, 16)
        for d, coeffs in finite_coefficients(lengths):
            if 5 <= d < 60:
                v = sum(i * a for i, a in zip(lengths, coeffs))
                name = "cyclic involutions" if inv else "cyclic higher orders"
                rows[name][d, lengths] = (1+inv)*pairs[d][0] - v
    check_slacks(rows, {
        "cyclic involutions": (211, 14, (5, DOUBLE)),
        "cyclic higher orders": (2550, 4, (5, (3,))),
    })


def extremal_bounds():
    assert 3**12 > 2**19 and 3**5 < 2**8 and log_cap(3) == UPPER_3
    assert 3**9 == 19683 > 16384 == 2**14
    assert LIMIT_P - F(1, 9) == F(-14, 504) and LIMIT_Q == F(9, 504)
    assert (1 + 3 * F(1, 3) + 2 * F(1, 7)) / 6 == F(8, 21)
    check_small_orbit_orders()
    check_large_orbit_line()
    check_swap_cosets()
    check_support_tail()
    check_geometric_moments()
    check_expansions()
    check_conditioning()
    types = [t for u in range(3, 16) for t in cycle_types(u)]
    assert len(types) == len(set(types)) == 174
    check_infinite_and_large_d(types)
    check_finite_degrees(types)
    check_cyclic_bounds(types)
    cross_check_coefficients(types)


def schubert():
    # Gr(2,4), basis 1, s1, s2, s11, s21, s22. Multiply by s1 or s2.
    pieri = (((1,), (2, 3), (4,), (4,), (5,), ()),
             ((2,), (4,), (5,), (), (), ()))
    degrees = [0, 1, 2, 2, 3, 4]
    for d in range(9):
        basis = [(i, j) for i in range(6) for j in range(i, 6)
                 if degrees[i] + degrees[j] == d]
        rows = []
        for split in (True, False):
            letters = list(product(range(2), range(2))) if split else [(0, 0), (1, 0)]
            for length in range(d + 1):
                for word in combinations_with_replacement(letters, length):
                    if sum(x+1 for x, _ in word) != d:
                        continue
                    poly = Counter({(0, 0): 1})
                    for x, slot in word:
                        out = Counter()
                        for m, coeff in poly.items():
                            for i in ([slot] if split else [0, 1]):
                                for label in pieri[x][m[i]]:
                                    out[m[:i]+(label,)+m[i+1:]] += coeff
                        poly = out
                    rows.append([poly[m] + (poly[m[::-1]] if split else 0) for m in basis])
        assert smith(rows) == sorted(2 if i == j and i else 1 for i, j in basis)
    print("PASS Theorem A: two Grassmannian slots, all nine degrees by Pieri multiplication")


HALF = F(1, 2)
SMALL = F(1, 10)
FIFTH = F(1, 5)
CUT = F(9, 25)
TAIL = 52


def bracket_log(n):
    """Natural log via the odd series, including an upper bound on its tail."""
    y = F(n - 1, n + 1)
    a = 2 * sum(y**i / i for i in range(1, 161, 2))
    return a, a + 2 * y**161 / (161 * (1 - y*y))


def check_candidates():
    assert 2**19 < 3**12 and 3**5 < 2**8
    # h_n / h_{n-2} and the bound F < 7/5.
    assert 2 * F(1, 4) < 1  # 2 t(1-t)(1-t^2) < 1
    assert 3**2 < 4*4 and 1 + UPPER_3/4 == F(7, 5)
    assert 2 / (1 + F(2, 5)) > F(7, 5)
    t = F(2, 5)
    assert (1+t)*(1+t+t*t) > 2 and t*(1+t+t*t) > 1-t
    # The two comparisons for S_3 x P_1.
    assert 1 - UPPER_3*HALF - (UPPER_3-1)*HALF**2 > 0
    assert HALF*(1+HALF+HALF**2) + LOWER_3*HALF**2*(1-F(3, 5)**2) > 1
    assert F(3, 5)*(1+F(3, 5)+F(3, 5)**2) > 1

    # S_3 versus P_3 on (0,1/2], and S_3 versus P_2 on [1/2,1).
    assert 6/(1+HALF)**3 > UPPER_3*(4*HALF**2+2*HALF**3+HALF**4-1)
    assert LOWER_3*HALF*(1+HALF)**2 > 1+HALF+HALF**2
    assert LOWER_3 > 1 and 2*LOWER_3 > 1
    l2, u2 = bracket_log(2)
    l3, u3 = bracket_log(3)
    digits = "49612991428408881179"
    left = F(int(digits), 10**len(digits))
    right = left + F(1, 10**len(digits))

    def gap(x, lam):
        return 1 + lam*x*(1-x*x)/(1+x+x*x) - 3/(1+x)**2

    assert F(99, 200) < left < right < HALF
    assert gap(left, u3/l2) < 0 < gap(right, l3/u2)
    print("PASS Theorem B: Candidates and switch: 0." + digits + " < t_* < 0." + str(int(digits)+1))


def exp_lower(x):
    assert x >= 0
    return sum(x**j / factorial(j) for j in range(13))


def check_long_codes():
    # The minorant (1-t)(1+t^2/3)(1+x+x^2/2), x=t/2-t^2/3,
    # decreases: log derivative <= -1 + 1/3 + 1/2.
    assert -1 + F(1, 3) + HALF < 0
    for lo, hi, length, z in (
        (F(0), F(1, 3), F(4), F(7, 5)),
        (F(1, 3), F(11, 25), F(11, 2), F(5, 4)),
        (F(11, 25), HALF, F(6), F(5, 4)),
    ):
        assert 4*(1+lo)*(1+lo**2/3) >= length >= 2 > z > 1
        # Tangent at z lies above the curve at the right endpoint.
        assert (z*z - (z-1)*length) * exp_lower(length-z) > length
        x = hi/2 - hi**2/3
        lower = (1-hi)*(1+hi**2/3)*(1+x+x*x/2)
        assert (z*z - (z-1)*length/2) < lower * exp_lower(z-1)
    print("PASS Theorem B: Long binary codes: all three tangent bounds passed")


def correction(m):
    return max(m-6, 0)*(m+2)


def check_cycle_constants():
    # The small-orbit order estimate is shared with Theorem A.
    assert factorial(8) < 2**(7 + correction(7))
    assert 2*7-2 >= 7+2
    # Ratios after l=7 for D(l), and after i=3 for log_2 i.
    assert correction(7) == 9 and correction(8) == 20
    assert correction(9) == 33 and correction(9)*F(11, 20) < correction(8)
    assert correction(8)*HALF == 10 and 3*HALF < 2
    assert 4**3 <= 3**4 and F(4, 3)*F(11, 20) < 1 and UPPER_3*F(11, 20) < 1
    # Sparse tail. At q=sqrt(2/t), D(m) q^{-m} peaks at m=7.
    assert 2*SMALL <= 1
    assert correction(8)**2 * SMALL / 2 < correction(7)**2
    # e < 11/4 from the factorial series through degree 3, then a geometric tail.
    assert sum(F(1, factorial(j)) for j in range(4)) + F(1, 24)/(1-F(1, 5)) < F(11, 4)
    assert (F(11, 4)*9)**2 * SMALL**3 / 2**7 < F(3, 40)**2
    assert (1-UPPER_3*SMALL)*(1-2*SMALL)-F(3, 40) > HALF + F(5, 6)*SMALL
    # Dense estimates: t^2 rho <= 1/10 follows by maximizing at t^2=1-t.
    # At this point 10 t^2(1-t) <= 1+t iff 19 <= 31 t.
    assert F(19, 31)**2+F(19, 31) < 1
    assert F(1, 10) <= F(11, 20)**2/3
    for m in (7, 8):
        assert correction(m)*F(11, 20)**(m-2) < 1
        assert (m+2)**2 < 3**(m-2)
    for m in (9, 10):
        assert (m+2*(2**(m//2)-1))**2 < 3**(m-2)
    assert 5**2 < 3**3 and 6**2 < 3**4
    assert (4*2*F(11, 20)**2)/3 < 1 and 2*UPPER_3/4 < 1
    # Upper tail for the interval test, in steps of one moved letter.
    assert (TAIL+1)**4 * F(9, 11) < TAIL**4
    print("PASS Theorem B: Cycle constants: sparse, dense and large-motion bounds passed")


def correction_caps(t):
    """D_u(t) for 0 <= u < TAIL. Count subsets by their number of cycles."""
    caps = [F(0)]*7 + [9*t**5]
    marks = [0] + [10*t**5]*3 + [
        correction(2*j)*t**(2*j-2) for j in range(4, TAIL//2)
    ]
    for n in range(4, TAIL//2):
        cap = sum(comb(n, j)*marks[j] for j in range(1, n+1))
        caps.extend((cap, cap))
    return caps


def cycle_bounds(lo, hi):
    """Upper endpoints on the entire closed interval, in units of p."""
    r = (1-lo)/(1+lo)
    a = 1/(1+lo)
    e3_over_rho = (1-lo**2)/(1+lo+lo**2)
    e4_over_rho2 = (1-lo**2)/(1+lo**2)
    # The factor two lets us charge the correction only outside the Young subgroup.
    caps = [2*d for d in correction_caps(hi)]
    powers = [r**j for j in range(TAIL//2)]
    tail = (5*TAIL + 2*TAIL**2 * hi**2)*powers[TAIL//2-1]

    # Involutions with j swaps, and one 3-cycle plus j swaps.
    swaps = [F(0)] + [powers[j-1]*(2*j+caps[2*j]) for j in range(1, TAIL//2)]
    triples = [
        powers[j]*e3_over_rho*(2*j + 3*UPPER_3*hi + caps[2*j+3])
        for j in range((TAIL-2)//2)
    ] + [tail]
    # At least four letters in cycles of length >= 3.
    long = max(tail, max(
        powers[u//2-1]*(a if u % 2 else 1)*e4_over_rho2 *
        (max(u-4+8*hi**2, u-6+6*UPPER_3*hi) + caps[u])
        for u in range(4, TAIL)
    ))
    noninv = max(long, max(triples))
    double = max(tail, max(swaps[2:]))
    three = max(tail, max(swaps[3:]))
    # The centralizer of an isolated 3-cycle: average over its three powers.
    one = (swaps[1]+2*triples[1])/3
    rest = max(noninv, max((swaps[j]+2*triples[j])/3 for j in range(2, len(swaps))))
    return double, three, long, noninv, one, rest


def interval_margins(lo, hi):
    j, k, l, n, one, rest = cycle_bounds(lo, hi)
    # Each c(P_i)/p decreases in t. At least one optimal index is in this range.
    target = max(i/(1+hi)**(i-1) for i in range(3, 11))
    v0, v1 = max(2, j, n), max(j, n)
    margins = {"no 3-cycle": target - (3*max(j, l)+l)/4}
    if hi <= FIFTH:
        margins["3-cycle"] = target - (2*v0+n)/3
    elif hi <= CUT:
        margins["few inverters"] = target - (5*v0+4*n)/9
        margins["isolated triple"] = target - (v1+max(rest, (one+rest)/2))/2
    else:
        margins["no swaps"] = target - (2*v1+n)/3
        margins["coset parity"] = target - (v1+max(k, n))/2
    return margins


def check_intervals():
    pending = [(SMALL, FIFTH, 0), (FIFTH, CUT, 0), (CUT, HALF, 0)]
    counts = {}
    deepest = 0
    leaves = []
    while pending:
        lo, hi, depth = pending.pop()
        margins = interval_margins(lo, hi)
        if min(margins.values()) > 0:
            assert all(isinstance(x, F) for x in margins.values())
            leaves.append((lo, hi, margins))
            for label in margins:
                counts[label] = counts.get(label, 0)+1
            deepest = max(deepest, depth)
            continue
        assert depth < 18, (lo, hi, margins)
        mid = (lo+hi)/2
        pending.extend(((lo, mid, depth+1), (mid, hi, depth+1)))
    assert counts == {"no 3-cycle": 145, "3-cycle": 33, "few inverters": 99,
                      "isolated triple": 99, "no swaps": 13, "coset parity": 13}
    leaves.sort()
    assert leaves[0][0] == SMALL and leaves[-1][1] == HALF
    assert all(a[1] == b[0] for a, b in zip(leaves, leaves[1:]))
    least, lo, hi, row = min((value, lo, hi, name) for lo, hi, margins in leaves
                             for name, value in margins.items())
    assert (lo, hi, row) == (F(201, 800), F(161, 640), "isolated triple")
    assert deepest == 11
    assert least == F(157303585020183319144940203, 23232785367621669823394611200000)
    assert least > F(6, 10**6)
    print("PASS Theorem B: Closed subintervals passed:", counts, "maximum depth", deepest)
    print("PASS Theorem B: Smallest certified interval margin in units of p:", least)


def threefold():
    a, b, h = (0,), (1, 2), (0, 1, 2)
    caps = (1, 1, 1)
    matrix = [[expand([u, v, h], caps)[caps] for v in (a, b)] for u in (a, b)]
    assert matrix == [[0, 2], [2, 2]] and index(matrix, 2) == 4
    curves = [(0, 1, 1), (1, 1, 0)]
    rows = [[expand(pair, caps)[m] for m in curves]
            for pair in combinations_with_replacement([a, b], 2)]
    # A rational line on the split axis supplies the missing class.
    assert index(rows, 2) == 2 and index(rows + [[1, 0]], 2) == 1
    print(f"PASS Theorem C: {matrix}, discriminant 4, indices 2 and 1")


def block_prescriptions():
    # Enumerate every choice of cycle representatives that the separate
    # primes might supply. Each fixes the other blocks pointwise.
    for sizes in [(2,), (3,), (4,), (2, 2), (2, 2, 2)]:
        unit = tuple(range(sum(sizes)))
        choices = []
        start = 0
        for n in sizes:
            stop = start + n
            block = unit[start:stop]
            for length in sorted({2, n, n-1} - {1}):
                cycles = []
                for word in permutations(block, length):
                    if word[0] != min(word):
                        continue
                    g = list(unit)
                    for x, y in zip(word, word[1:] + word[:1]):
                        g[x] = y
                    cycles.append(tuple(g))
                choices.append(cycles)
            start = stop
        for gens in product(*choices):
            group = generated(gens, unit)
            assert len(group) == prod(map(factorial, sizes))
            assert tuple(map(len, blocks(group, len(unit)))) == sizes
    print("PASS Theorem C: every cycle choice for the five extremal block patterns")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    transfers()
    standard_actions()
    extrema()
    extremal_bounds()
    schubert()
    check_candidates()
    check_long_codes()
    check_cycle_constants()
    check_intervals()
    threefold()
    block_prescriptions()
    for d in range(2, 8):
        group = cyclic((3,)) if d == 3 else cyclic((2,) + (1,)*(d-2))
        expected = 3 if d == 3 else 2**dict(finite_coefficients((2,)))[d][0]
        assert prod(b for _, b in multipliers(group, d, d)) == expected
    print("PASS Theorem C: extremal Frobenius actions in degrees 2 through 7")
