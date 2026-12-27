"""Finite verification for v3.0.0 (2026-12-28). Python 3.10+, no dependencies."""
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


def smith(matrix, boundary=None):
    """Smith pivots by unimodular operations. Track inverse column moves on d0."""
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
        if boundary is not None:
            boundary[0], boundary[j] = boundary[j], boundary[0]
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
                    if boundary is not None:
                        boundary[0] = [x + q*y for x, y in zip(boundary[0], boundary[j])]
                    if a[0][j]:
                        for row in a:
                            row[0], row[j] = row[j], row[0]
                        if boundary is not None:
                            boundary[0], boundary[j] = boundary[j], boundary[0]
                        break
                else:
                    bad = next((r for r in a[1:] if any(x % p for x in r)), None)
                    if bad is None:
                        break
                    a[0] = [x + y for x, y in zip(a[0], bad)]
        diag.append(p)
        if boundary is not None:
            assert not any(boundary.pop(0))  # d1 d0 = 0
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
    for m in product(*(range(c + 1) for c in caps)):
        if survives(m) and min(move(g, m) for g in group) == m:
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
    print(f"PASS Theorem A: {sum(subgroup_counts)} subgroup cases, {sum(degrees)} degree lattices")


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


def check_type_bounds(lengths, w, v, baseline, d):
    """w is an upper bound for the log-weighted score, v for the unweighted one."""
    u = sum(lengths)
    key = (d, lengths)
    assert w < baseline or (d is None and lengths == DOUBLE), key
    if lengths == (3,):
        assert w < F(7, 8) * baseline, key
    if u >= 4 and lengths != DOUBLE and key not in EXCEPTIONS:
        assert w < baseline / 2 or (d is None and lengths == TRIPLE), key
    if u >= 7:
        assert u * v < F(15, 8) * baseline, key


def check_infinite_and_large_d(types):
    baseline = 4 * LIMIT_P / 3
    assert baseline == F(1, 9) and LOWER_3 * LIMIT_Q > LIMIT_P / 3
    d = START
    for lengths in types:
        u = sum(lengths)
        fixed = F(1, prod(2**i - 1 for i in lengths))
        w = fixed * sum(F(i, 2**i) * log_cap(i) for i in lengths)
        v = fixed * sum(F(i, 2**i) for i in lengths)
        check_type_bounds(lengths, w, v, baseline, None)
        if lengths in (DOUBLE, TRIPLE):
            assert w == v == (baseline if lengths == DOUBLE else baseline / 2)
            continue  # Handled by the strict savings in check_conditioning.
        factor = (1 - F(3, 4 * (d - 3))) * prod(
            1 - F(1, 2 * (d - i)) for i in range(3, u + 1)
        )
        check_type_bounds(lengths, w, v, baseline * factor, START)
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
    for d in range(5, START):
        assert 12 * p[d] >= comb(2 * d - 1, d), d
        assert LOWER_3 * q[d] > F(p[d], 3), d
        baseline = F(4 * p[d], 3)
        assert baseline > p[d]+r[d] > baseline * (F(49, 50) if d >= 8 else F(9, 10))
    checked = 0
    special = {}
    for lengths in types:
        costs = [i * log_cap(i) for i in lengths]
        for d, coeffs in finite_coefficients(lengths):
            if d < 5:
                continue
            w = sum(c * a for c, a in zip(costs, coeffs))
            v = sum(i * a for i, a in zip(lengths, coeffs))
            check_type_bounds(lengths, w, v, F(4 * p[d], 3), d)
            assert w < p[d] + r[d]
            if lengths == (4,) and d <= 7:
                total = 2*p[d] + 6*UPPER_3*q[d] + w
                assert total == F({5: 314, 6: 1108, 7: 3932}[d], 5) < 4*(p[d]+r[d])
            if lengths == TRIPLE:
                total = 2*p[d] + 8*r[d] + w
                assert total <= 4*(p[d]+r[d])
                assert (total == 4*(p[d]+r[d])) == (d == 6)
            if d == 6 and lengths in (DOUBLE, TRIPLE):
                special[lengths] = w
            checked += 1
    assert (p[6], special[DOUBLE] / 4, special[TRIPLE] / 6) == (46, 14, 6)
    assert (2 * p[6], special[DOUBLE], special[TRIPLE]) == (92, 56, 36)
    assert F(3 * 92 + 3 * 56 + 36, 8) == 60 < F(4 * p[6], 3)
    assert checked == sum(START - max(5, sum(t)) for t in types) == 15266
    print(f"PASS Theorem A: 5 <= d < {START}: {checked} degree/type pairs; d=4 sharpness: OK")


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


def galois_lattices(group):
    elements = sorted(group)
    n = len(elements)
    regular = {g: [elements.index(compose(g, h)) for h in elements] for g in elements}
    # A4 has no subgroup of index two, so its sign representation is trivial.
    positive = next((h for h in subgroups(group) if len(h)*2 == n), group)
    sign = {g: [[1 if g in positive else -1]] for g in elements}
    perm, aug, dual = {}, {}, {}
    for g, action in regular.items():
        p = [[int(i == j) for j in action] for i in range(n)]
        perm[g] = p
        # Augmentation basis e_j-e_last. In the dual, e_last = -sum(e_i).
        aug[g] = [[row[j] - row[-1] for j in range(n-1)] for row in p[:-1]]
        dual[g] = [[row[j] - p[-1][j] for j in range(n-1)] for row in p[:-1]]
    return perm, sign, aug, dual


def h1(action, group):
    # Normalized inhomogeneous cochains. Encode f(gh)-f(g)-g f(h) = 0.
    unit, *rest = sorted(group)
    r = len(action[unit])
    offsets = {g: i*r for i, g in enumerate(rest)}
    d0 = [[x - int(i == j) for j, x in enumerate(row)]
          for g in rest for i, row in enumerate(action[g])]
    prediction = smith(d0)
    d1 = []
    for g, h in product(rest, repeat=2):
        gh = compose(g, h)
        for i in range(r):
            row = [0] * (len(rest)*r)
            if gh != unit:
                row[offsets[gh]+i] += 1
            row[offsets[g]+i] -= 1
            for j, x in enumerate(action[g][i]):
                row[offsets[h]+j] -= x
            d1.append(row)
    # Track an integral basis of ker d1, then divide by im d0 in that basis.
    smith(d1, d0)
    actual = smith(d0)
    assert len(actual) == len(d0) and actual == prediction
    return tuple(x for x in actual if x > 1)


def generator_words(gens, unit):
    paths = [unit]
    words = {unit: ()}
    for a in paths:
        for i,b in enumerate(gens):
            c = compose(a,b)
            if c not in words:
                paths.append(c)
                words[c] = words[a]+(i,)
    return words


def characters(G, q):
    one = min(G)
    gens, words = [], {one:()}
    for x in sorted(G):
        if x not in words:
            gens.append(x)
            words = generator_words(gens, one)
    for v in product(range(q), repeat=len(gens)):
        f = {a:sum(v[j] for j in w)%q for a,w in words.items()}
        if all((f[compose(a,b)]-f[a]-f[b])%q==0 for a in G for b in gens):
            yield f


def sylow_tests(group, lattices, result):
    # Natural H^1 coordinates: zero for permutation, sign modulo two when
    # nontrivial, augmentation modulo subgroup order and characters for J.
    # On the first three, restriction is reduction and conjugation is trivial.
    sign = lattices[1]
    subs = list(subgroups(group))
    inverse = {a: tuple(map(a.index, range(len(a)))) for a in group}

    def orders(h):
        return 1, 2 if any(sign[x][0][0] == -1 for x in h) else 1, len(h)

    checked = 0
    for p in (2, 3):
        if len(group) % p:
            continue
        q = p
        while len(group) % (p*q) == 0:
            q *= p
        global_chars = list(characters(group, q))
        assert len(global_chars) == gcd(prod(result[3]), q)
        for v in (h for h in subs if len(h) == q):
            checked += 1
            basis = sorted(v)
            # Enumerate every intersection V cap aVa^-1.
            pairs = [(x, y) for a in group for x in v
                     if (y := compose(inverse[a], compose(x, a))) in v]
            local = list(characters(v, q))
            stable = {tuple(f[x] for x in basis) for f in local
                      if all(f[x] == f[y] for x, y in pairs)}
            image = {tuple(f[x] for x in basis) for f in global_chars}
            assert stable == image and len(local) == prod(h1(lattices[3], v))
            if (len(group), p) in ((6, 3), (12, 2)):
                assert len(stable) == 1 < len(local)
            for i, modulus in enumerate(orders(v)):
                assert prod(h1(lattices[i], v)) == modulus
                assert set(range(modulus)) == {x % modulus for x in range(orders(group)[i])}
    assert checked == {4: 1, 6: 4, 8: 1, 12: 5}[len(group)]
    return checked


def noncyclic():
    unit = tuple(range(4))
    v4 = generated([(1, 0, 3, 2), (2, 3, 0, 1)], unit)
    s3 = frozenset(permutations(range(3)))
    d4 = generated([(1, 2, 3, 0), (0, 3, 2, 1)], unit)
    # With trivial F2 coefficients all coboundaries vanish.
    assert sum(all(f[compose(g, h)] == (f[g] ^ f[h]) for g, h in product(v4, repeat=2))
               for f in (dict(zip(sorted(v4), v)) for v in product(range(2), repeat=4))) == 4
    a4 = generated([(1, 2, 0, 3), (1, 0, 3, 2)], unit)
    for name, group, dual_expected, invisible in (
            ("V4", v4, (2, 2), 2), ("S3", s3, (2,), 1), ("D4", d4, (2, 2), 2),
            ("A4", a4, (3,), 2)):
        n = len(group)
        lattices = galois_lattices(group)
        result = [h1(action, group) for action in lattices]
        assert result == [(), () if name == "A4" else (2,), (n,), dual_expected]
        # Under the connecting homomorphism, 1 maps to g -> g e_last - e_last.
        # Test its multiples for being coboundaries on each cyclic subgroup.
        aug = lattices[2]
        unseen = set(range(n))
        for c in {generated([g], min(group)) for g in group}:
            assert h1(aug, c) == ((len(c),) if len(c) > 1 else ())
            boundary = [[x - int(i == j) for j, x in enumerate(row)]
                        for g in sorted(c) for i, row in enumerate(aug[g])]
            cycle = [row[-1] for g in sorted(c) for row in lattices[0][g][:-1]]
            base = smith(boundary)
            kernel = {k for k in range(n)
                      if smith([r + [k*x] for r, x in zip(boundary, cycle)]) == base}
            assert kernel == set(range(0, n, len(c)))
            unseen &= kernel
        assert len(unseen) == invisible
        checked = sylow_tests(group, lattices, result)
        print(f"PASS Theorem D: {name} Smith H1 permutation/sign/I/J = {result}, "
              f"cyclic kernel {invisible}, stable sets = images for {checked} Sylows")


def wild_norms():
    """F_p[x]/f, actual norms of nonconstant polynomials over this field."""
    for p, e, lower in [(2,2,[1,1]), (2,4,[1,1,0,0]), (2,6,[1,1,0,0,0,0]),
                        (3,3,[1,2,0])]:
        q = p**e
        digits = [tuple((i//p**j)%p for j in range(e)) for i in range(q)]
        def encode(v):
            return sum((a%p)*p**j for j,a in enumerate(v))
        @cache
        def plus(i,j):
            return encode(a+b for a,b in zip(digits[i],digits[j]))
        @cache
        def times(i,j):
            v = [0]*(2*e-1)
            for a,x in enumerate(digits[i]):
                for b,y in enumerate(digits[j]):
                    v[a+b] += x*y
            for a in reversed(range(e-1)):
                for b,x in enumerate(lower):
                    v[a+b] -= v[e+a]*x
            return encode(v[:e])
        def frob(i):
            return times(i,i) if p==2 else times(times(i,i),i)
        assert all({times(i,j) for j in range(q)} == set(range(q)) for i in range(1,q))
        def pmul(u,v):
            z = [0]*(len(u)+len(v)-1)
            for a,x in enumerate(u):
                for b,y in enumerate(v):
                    z[a+b] = plus(z[a+b], times(x,y))
            return z
        def val(v):
            return next(i for i,t in enumerate(v) if t)
        cases = 0
        for h in range(1,e+1):
            if e%h:
                continue
            for a,b in product(range(q),repeat=2):
                z = [a,b,p]
                norm = [1]
                for _ in range(e//h):
                    norm = pmul(norm,z)
                    for _ in range(h):
                        z = list(map(frob,z))
                assert z == [a,b,p] and val(norm)==(e//h)*val(z)
                conj = norm
                for _ in range(h):
                    conj = list(map(frob,conj))
                assert conj == norm
                cases += 1
        assert cases == q*q*sum(e % h == 0 for h in range(1, e+1))
        print(f"PASS Theorem B: GF({p}^{e}): {cases} polynomial norms over all intermediate fields")


def veronese():
    # Evaluate every coordinate at (1, epsilon) over F_p[epsilon]/epsilon^2.
    for p, n in ((2, 2), (2, 4), (2, 6), (3, 3), (3, 6), (5, 5), (3, 4)):
        def multiply(u, v):
            a, b = u
            c, d = v
            return a*c % p, (a*d + b*c) % p

        coords = []
        for i in range(n+1):
            value = (1, 0)
            for j in range(n):
                value = multiply(value, (0, 1) if j < i else (1, 0))
            coords.append(value)
        pure = [multiply((comb(n, i), 0), v) for i, v in enumerate(coords)]
        assert coords == [(1, 0), (0, 1)] + [(0, 0)]*(n-1)
        assert any(b for a, b in pure) == (n % p != 0)
    print("PASS Theorem B: complete dual Veronese tangent and pure-power comparison")


def one_parameter():
    # Test the one-variable construction over F_2(t) with constants F_64.
    # Represent monic polynomials by bit masks, test the full Frobenius orbit
    # of a root under x -> x^64 (including its exact return time).
    def rem(a, f):
        while a.bit_length() >= f.bit_length():
            a ^= f << (a.bit_length()-f.bit_length())
        return a
    def square(a,f):
        return rem(sum(1 << (2*i) for i in indices(a)),f)
    primes = []
    for f in range(32,64):
        if any(not rem(f,g) for g in range(2,8)):
            continue
        x = 2
        for j in range(1,6):
            for _ in range(6):
                x = square(x,f)
            assert (x==2)==(j==5)
        primes.append(f)
    assert len(primes)==6
    for f in primes:
        for m in range(1, 31):
            # Compare the actual root orbits before and after adjoining F64.
            for step in (m, lcm(m, 6)):
                orbit = set()
                x = 2
                while x not in orbit:
                    orbit.add(x)
                    for _ in range(step):
                        x = square(x, f)
                assert x == 2 and len(orbit) == 5 // gcd(5, m)
    print("PASS Theorem B: 6 quintic primes over F2, F64 and 30 changes of constants")


def simultaneous():
    for orders in [(), (2,), (2, 4), (2, 3), (4, 6), (2, 2, 2), (3, 6, 9), (4, 6, 8)]:
        e = lcm(*orders)
        # Compute exponents of scalars by iterating each actual shift e times.
        powers = []
        for n in orders:
            pos = wraps = 0
            for _ in range(e):
                pos += 1
                if pos == n:
                    pos = 0
                    wraps += 1
            assert pos == 0
            powers.append(wraps)
        representatives = list(product(*(range(n) for n in orders)))
        scalars = set()
        for js in representatives:
            v = tuple(a*j for a, j in zip(powers, js))
            scalars.add(tuple(x % e for x in v))
            period = lcm(*(n // gcd(j, n) for j, n in zip(js, orders)))
            split = [h for h in range(1, e+1) if e % h == 0 and
                     all(x % (e//h) == 0 for x in v)]
            assert min(split) == period
        assert len(scalars) == prod(orders)
        assert min(h for h in range(1, e+1) if e % h == 0 and
                   all(x % (e//h) == 0 for x in powers)) == e
        for m in range(1, 2*e + 2):
            s = gcd(e, m)
            relative = e // s
            images = set()
            splits = {}
            for js in representatives:
                v = tuple(a*j % relative for a, j in zip(powers, js))
                images.add(v)
                assert (not any(v)) == all(m*j % n == 0 for j, n in zip(js, orders))
                h = lcm(*(n // gcd(n, j) for n, j in zip(orders, js)))
                degrees = {b for b in range(1, relative+1) if relative % b == 0
                           and all(x % (relative//b) == 0 for x in v)}
                assert min(degrees) == h // gcd(h, m)
                splits[js] = degrees
            assert len(images) == prod(n // gcd(n, m) for n in orders)
            # Test the common splitting condition on the entire subgroup A[h].
            for h in range(1, e+1):
                if e % h:
                    continue
                common = set.intersection(*(degrees for js, degrees in splits.items()
                                            if all(h*j % n == 0 for j, n in zip(js, orders))))
                assert min(common) == h // gcd(h, s)
    print("PASS Theorem B: eight valuation models, restriction kernels and residual splitting degrees")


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
    print(f"PASS Theorem A: {matrix}, discriminant 4, indices 2 and 1")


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
    print("PASS Theorem A: every cycle choice for the five extremal block patterns")


def lifts():
    for n in range(2, 13):
        # Apply the semilinear shift to tensor words. Constants fix t.
        for j in range(-2 * n, 2 * n + 1):
            word = tuple((3 * i + 1) % n for i in range(abs(j)))
            state = word
            exponent = 0
            for _ in range(n):
                exponent += (-1 if j < 0 else 1) * state.count(n - 1)
                state = tuple((x + 1) % n for x in state)
            assert state == word and exponent == j
            assert any(exponent + n * b == 0 for b in range(-2, 3)) == (j % n == 0)
        for r in range(1, 4):
            assert sum(all(a % n == 0 for a in v)
                       for v in product(range(n), repeat=r)) == 1
    print("PASS Theorem B: cyclic lifts, duals and norm valuations, degrees 2 through 12")


def descent():
    # In the Kummer colimit, [a] mod n goes to [a*m/n] mod m.
    for n in range(1, 25):
        for m in range(n, 97, n):
            assert {F(a*(m//n) % m, m) for a in range(n)} == {F(a, n) for a in range(n)}
    for n in range(1, 33):
        for m in range(1, 49):
            phi_sum = sum(sum(gcd(a, j) == 1 for a in range(1, j + 1))
                          for j in range(1, n + 1) if n % j == m % j == 0)
            assert phi_sum == len(blocks(generated([tuple((i + m) % n for i in range(n))],
                                                   tuple(range(n))), n))
    print("PASS Theorem C: 1536 periodic rank checks")
    # Evaluate cyclotomic polynomials at 1 via the divisor identity.
    values = {}
    for n in range(2, 257):
        v, rem = divmod(n, prod(values[i] for i in values if n % i == 0))
        p = next(i for i in range(2, n+1) if n % i == 0)
        rest = n
        while rest % p == 0:
            rest //= p
        assert rem == 0 and v == (p if rest == 1 else 1)
        values[n] = v
    print("PASS Theorem D: cyclotomic determinant factors through order 256")
    # Involutions (x,y) -> (x, ax-y). Norm kernel generated by (0,1).
    for a in range(-10, 11):
        fixed = (2 // gcd(a, 2), a // gcd(a, 2))
        gap = index([fixed, (0, 1)], 2)
        order = index([(-a,), (2,)], 1)
        assert order * gap == 2 and order == (1 if a % 2 else 2)
    # Swap: in the basis (1,-1) of W both boundary coordinates are units.
    assert index([(1,), (-1,)], 1) == 1
    assert index([(1, 1), (1, -1)], 2) == 2
    # Augmentation lattices of cyclic actions. Differences in the basis e_i-e_last.
    for n in range(2, 11):
        rows = []
        for i in range(n - 1):
            v = [int(j == i) - int(j == n - 1) for j in range(n)]
            rows.append([v[j] - v[j - 1] for j in range(n - 1)])
        assert index(rows, n - 1) == n
    # Mixed extension M=Z + Z/t, sigma(x,y)=(x,ax-y).
    for t in range(2, 20):
        for a in range(t):
            boundaries = {(2 * y - a * x) % t for x, y in product(range(t), repeat=2)}
            connecting = {(a * x) % gcd(2, t) for x in range(t)}
            assert t // len(boundaries) == gcd(2, t) // len(connecting)
    print("PASS Theorem D: involutions, augmentation lattices and torsion")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    transfers()
    standard_actions()
    extrema()
    extremal_bounds()
    schubert()
    threefold()
    block_prescriptions()
    lifts()
    veronese()
    wild_norms()
    one_parameter()
    simultaneous()
    descent()
    noncyclic()
