"""Checks for "Filters leave pure states pure" (A. Hewitt, 2026).

All arithmetic is exact (fractions.Fraction). The script checks lemmas, formulas and examples, mostly
on random data; it does not test the proofs, and no proof depends on it. Numbers refer to the paper.

The state spaces are those of Theorem 2, with rational coordinates: Hermitian matrices over Q, Q(i), the
rational quaternions and the rational octonions, a ball, and a direct sum. An element of V is a list of
rational numbers. A space knows its product, its scalar product, its unit 1 and random pure states. The
filters are taken from the product: P_x v = <x, v> x and P_x' v = v - 3 x.v + 2 x.(x.v). So the formula of
Theorem 2 is checked against the product and not put in.

A  From filters to a cone (Sections 2 and 3).
     A1  P_x and P_x' are filters, and what they let pass adds to one;
     A2  P_x' is the orthogonal projection T_x on the span of the states that x excludes;
     A3  Lemma 4(b) and (3.1): frames, and where a linear form is greatest;
     A4  (3.2), for vectors g of the cone that need not be states;
     A5  Lemma 6: the T of exclusive states commute, and what their product leaves of 1.
B  Lemma 7: the pure states at which <x + delta f, .> is greatest, for a sequence of delta.
C  Three pure states (Section 5).
     C1  the inequality in the proof of Proposition 8, for any three pure states;
     C2  Proposition 8, by the rank of T_1, T_2 and T_3 together;
     C3  (5.1), by the dimensions.
D  The theorems (Section 6).
     D1  Theorem 1;
     D2  the parts of a pure state in (5.1), in the proof of Theorem 1;
     D3  x + y_x = y + x_y, in the proof of Theorem 2;
     D4  the product in Theorem 2;
     D5  the unit, the symmetry of L_a and the Jordan identity;
     D6  Lemma 9: filters for all faces.
E  The chain law (Sections 2, 6 and 7).
     E1  Lemma 9: P_G P_F = P_G for G in F;
     E2  (2.2);
     E3  (7.1) in Lemma 10, the chain law for the states that a pure state excludes.
F  The formula behind the unique spectra in Section 11.
G  The examples of Section 10, for d = 4 over Q(i). The matrices are chosen such that h is rational.
     G1  tr ab >= h(a) h(b), with equality for b = a^-1;
     G2  (10.1): w and 1 - w are on the boundary, and what they are orthogonal to;
     G3  a filter that leaves a mixture;
     G4  transition probabilities that are not symmetric, 1/d and 1/2 among them;
     G5  a pure state whose length is not 1;
     G6  Lemma 7 fails: the greatest value is at a distance of the order delta^(d-1);
     G7  the pillow, d = 3 with diagonal matrices: a self-dual cone, and a center with two spectra.
H  The examples of Section 9 without (K): a thickened disc, with five components of the sequences, and a cone of
     dimension five that is not closed, with 16 of its frames.

Run:  python3 -I -B filters_check.py            (all checks must pass)
      python3 -I -B filters_check.py --mutate   (every altered claim must be detected)
Standard library only.
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

MUTATE = "--mutate" in sys.argv
results, claims = [], []
rng = random.Random(20261227)


def check(name, cond):
    results.append(bool(cond))
    print(("PASS " if cond else "FAIL ") + name)


def altered(name, holds):
    """An altered claim must fail. It is reported at the end, with --mutate."""
    claims.append((name, bool(holds)))


# ------------------------------------------------------------------ scalars: lists of 1, 2, 4 or 8 rationals
def conj(a): return [a[0]] + [-x for x in a[1:]]
def add(a, b): return [x + y for x, y in zip(a, b)]
def sub(a, b): return [x - y for x, y in zip(a, b)]
def scale(a, r): return [x * r for x in a]


def mul(a, b):
    """The Cayley-Dickson product."""
    if len(a) == 1:
        return [a[0] * b[0]]
    h = len(a) // 2
    p1, p2, q1, q2 = a[:h], a[h:], b[:h], b[h:]
    return sub(mul(p1, q1), mul(conj(q2), p2)) + add(mul(q2, p1), mul(p2, conj(q1)))


# ------------------------------------------------------------------ state spaces
class Space:
    """dim, rank, the weights of the scalar product, the unit 1, and the product as a table: table[r] lists the
    (s, k, c) for which the product of the basis elements r and s has the coordinate c at k."""

    def __init__(self, rank, weights, one, table):
        self.rank, self.weights, self.one, self.table = rank, weights, [Fr(x) for x in one], table
        self.dim = len(weights)

    def times(self, a, b):
        out = [Fr(0)] * self.dim
        for r, x in enumerate(a):
            if x:
                for s, k, c in self.table[r]:
                    if b[s]:
                        out[k] += c * x * b[s]
        return out

    def dot(self, a, b): return sum((w * x * y for w, x, y in zip(self.weights, a, b)), Fr(0))
    def sq(self, a): return self.dot(a, a)
    def u(self, a): return self.dot(self.one, a)
    def yes(self, x, v): return scale(x, self.dot(x, v))

    def no(self, x, v):
        t = self.times(x, v)
        return [a - 3 * b + 2 * c for a, b, c in zip(v, t, self.times(x, t))]

    def noes(self, states, v):
        for x in states:
            v = self.no(x, v)
        return v

    def basis(self): return [[Fr(int(i == k)) for i in range(self.dim)] for k in range(self.dim)]
    def any(self): return [Fr(rng.randint(-3, 3)) for _ in range(self.dim)]
    def ray(self, v): return self.u(v) > 0 and self.times(v, v) == scale(v, self.u(v))

    def away(self, *states):
        """A pure state that the given states exclude."""
        while True:
            v = self.noes(states, self.pure())
            if self.u(v):
                return scale(v, 1 / self.u(v))

    def frame(self):
        out = []
        while len(out) < self.rank - 1:
            out.append(self.away(*out))
        rest = self.one
        for x in out:
            rest = sub(rest, x)
        return out + [rest]

    def mixture(self, k=3):
        r = [rng.randint(1, 4) for _ in range(k)]
        out = [Fr(0)] * self.dim
        for t in r:
            out = add(out, scale(self.pure(), Fr(t, sum(r))))
        return out


class Matrices(Space):
    """Hermitian n x n matrices over the scalars of dimension d; n = 3 if d = 8. The coordinates are the diagonal
    and then the entries above it."""

    def __init__(self, d, n):
        self.d, self.n = d, n
        self.above = [(i, j) for i in range(n) for j in range(i + 1, n)]
        size = n + d * len(self.above)
        basis = [self.matrix([int(i == k) for i in range(size)]) for k in range(size)]
        table = []
        for a in basis:
            row = []
            for s, b in enumerate(basis):
                c = add(self.coordinates(self.product(a, b)), self.coordinates(self.product(b, a)))
                row += [(s, k, Fr(x, 2)) for k, x in enumerate(c) if x]
            table.append(row)
        super().__init__(n, [1] * n + [2] * (size - n), [1] * n + [0] * (size - n), table)

    def matrix(self, v):
        d, n = self.d, self.n
        m = [[[v[i]] + [0] * (d - 1) if i == j else None for j in range(n)] for i in range(n)]
        for k, (i, j) in enumerate(self.above):
            m[i][j] = list(v[n + d * k:n + d * (k + 1)])
            m[j][i] = conj(m[i][j])
        return m

    def coordinates(self, m):
        return [m[i][i][0] for i in range(self.n)] + [x for i, j in self.above for x in m[i][j]]

    def product(self, a, b):
        out = [[[0] * self.d for _ in range(self.n)] for _ in range(self.n)]
        for i, j, k in itertools.product(range(self.n), repeat=3):
            out[i][j] = add(out[i][j], mul(a[i][k], b[k][j]))
        return out

    def pure(self):
        """The matrix v v* / |v|^2. Over the octonions one coordinate of v is real."""
        while True:
            v = [[rng.randint(-2, 2) for _ in range(self.d)] for _ in range(self.n)]
            if self.d == 8:
                v[rng.randrange(3)] = [rng.randint(1, 2)] + [0] * 7
            r = sum(x * x for a in v for x in a)
            if r:
                return [Fr(x, r) for x in self.coordinates([[mul(a, conj(b)) for b in v] for a in v])]


class Ball(Space):
    """The ball of dimension m: the pairs (s, a) with (s, a).(t, b) = (st + ab, sb + ta)."""

    def __init__(self, m):
        table = [[(k, k, Fr(1)) for k in range(m + 1)]]
        table += [[(0, k, Fr(1)), (k, 0, Fr(1))] for k in range(1, m + 1)]
        super().__init__(2, [2] * (m + 1), [1] + [0] * m, table)

    def pure(self):
        t = [Fr(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(self.dim - 2)]
        r = sum(x * x for x in t)
        return [Fr(1, 2), (r - 1) / (r + 1) / 2] + [x / (r + 1) for x in t]


class Sum(Space):
    """The direct sum of two spaces."""

    def __init__(self, a, b):
        self.parts = a, b
        table = [list(row) for row in a.table]
        table += [[(s + a.dim, k + a.dim, c) for s, k, c in row] for row in b.table]
        super().__init__(a.rank + b.rank, a.weights + b.weights, a.one + b.one, table)

    def pure(self):
        a, b = self.parts
        return a.pure() + [Fr(0)] * b.dim if rng.random() < 0.6 else [Fr(0)] * a.dim + b.pure()


PLANES = [Matrices(1, 3), Matrices(2, 3), Matrices(4, 3), Matrices(8, 3)]
LARGER = [Matrices(2, 4), Sum(Matrices(1, 3), Ball(3))]
SPACES = PLANES + LARGER + [Ball(4)]
HIGH = PLANES + LARGER                                                      # three exclusive pure states


def everywhere(spaces, samples, f): return all([f(s) for s in spaces for _ in range(samples)])


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for j in range(len(rows[0])):
        i = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][j]:
                t = rows[i][j] / rows[r][j]
                rows[i] = [x - t * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


# ------------------------------------------------------------------ A  from filters to a cone
def part_a(n=12):
    def a1(s):
        x, y, z = s.pure(), s.pure(), s.pure()
        p, q = s.yes(x, y), s.no(x, y)
        return (s.yes(x, p) == p and s.no(x, q) == q and s.u(p) + s.u(q) == 1 and s.ray(x)
                and s.dot(z, q) >= 0 and 0 <= s.dot(x, y) <= 1 and not any(s.no(x, x)))
    check(f"A1 P_x and P_x' are filters, and u(P_x y) + u(P_x' y) = 1, {len(SPACES)} spaces, {n} times each",
          everywhere(SPACES, n, a1))

    def a2(s):
        x, v, w = s.pure(), s.any(), s.any()
        g = s.away(x)
        return s.dot(x, g) == 0 and s.no(x, g) == g and s.dot(w, s.no(x, v)) == s.dot(s.no(x, w), v)

    def a2_span(s):
        x = s.pure()
        size = rank([s.no(x, e) for e in s.basis()])
        return rank([s.away(x) for _ in range(3 * size)]) == size
    check("A2 P_x' is the orthogonal projection on the span of the states that x excludes, "
          f"{len(SPACES)} spaces", everywhere(SPACES, n, a2) and everywhere(SPACES, 1, a2_span))

    def a3(s):
        f = s.frame()
        r = sorted((Fr(rng.randint(-5, 5)) for _ in f), reverse=True)
        b, total = [Fr(0)] * s.dim, [Fr(0)] * s.dim
        for t, x in zip(r, f):
            b, total = add(b, scale(x, t)), add(total, x)
        return (total == s.one and all(s.ray(x) for x in f)
                and all(s.dot(x, y) == (x is y) for x in f for y in f)
                and s.dot(b, f[0]) == r[0] and all(s.dot(b, s.pure()) <= r[0] for _ in range(5))
                and s.sq(b) == sum(t * t for t in r))
    check("A3 Lemma 4(b) and (3.1): frames, the greatest value of a linear form, and the length",
          everywhere(SPACES, n, a3))

    def a4(s, r=1):
        x, y = s.pure(), s.pure()
        g = add(s.away(x), scale(s.away(x), rng.randint(0, 3)))                    # not normalized
        return 0 <= s.dot(g, y) and s.dot(g, y) ** 2 <= r * s.sq(g) * (1 - s.dot(x, y)) ** 2
    check(f"A4 (3.2) for vectors g of the cone that are orthogonal to x, {len(SPACES)} spaces, {3 * n} times each",
          everywhere(SPACES, 3 * n, a4))
    altered("(3.2) with half of the right side", everywhere(SPACES, 3 * n, lambda s: a4(s, Fr(1, 4))))

    def commute(s, exclusive=True):
        x, v = s.pure(), s.any()
        y = s.away(x) if exclusive else s.pure()
        return s.no(x, s.no(y, v)) == s.no(y, s.no(x, v)), x, y

    def a5(s):
        ok, x, y = commute(s)
        return ok and s.no(x, s.no(y, s.one)) == sub(sub(s.one, x), y)
    check("A5 Lemma 6: the T of exclusive states commute, and their product takes 1 to 1 - x - y",
          everywhere(SPACES, n, a5))
    altered("Lemma 6 for states that do not exclude one another",
            everywhere(SPACES, n, lambda s: commute(s, False)[0]))


# ------------------------------------------------------------------ B  pure states close to a pure state
def part_b(n=6):
    def path(s):
        """x, a direction f orthogonal to x and K_x, and pure states close to x with their p and delta."""
        while True:
            x, z = s.pure(), s.pure()
            q = s.dot(x, z)
            if Fr(1, 4) <= q < 1:
                break
        z_x = scale(s.no(x, z), 1 / (1 - q))
        f = sub(sub(z, scale(x, q)), scale(z_x, 1 - q))
        out = []
        for k in range(3, 9):
            t = Fr(1, 2 ** k)
            p = q / (q + t * t * (1 - q))
            y = add(add(scale(x, p), scale(z_x, 1 - p)), scale(f, p * t / q))
            out.append((p, p * t / q / (2 * p - 1), y))
        return x, z_x, f, out

    def lemma(s, r=1):
        x, z_x, f, out = path(s)
        g, ok, small = s.away(x), True, True
        ok &= s.dot(f, x) == 0 == s.dot(f, g) and not any(s.no(x, f))
        for p, delta, y in out:
            other = sub(add(x, z_x), y)
            high = p / (2 * p - 1)
            size = delta * delta * s.sq(f)
            # x + delta f in the form (3.1): it is greatest at y, because high > 0 > 1 - high
            ok &= s.ray(y) and s.ray(other) and s.dot(y, other) == 0 and high >= 1
            ok &= add(x, scale(f, delta)) == add(scale(y, high), scale(other, 1 - high))
            # here r = 0 and w = (high - 1) other
            w = scale(other, high - 1)
            ok &= (high - 1) ** 2 + s.sq(w) <= size and s.sq(sub(y, x)) <= 4 * size
            ok &= s.sq(w) == -s.dot(add(x, scale(f, delta)), w) <= -delta * s.dot(f, w)
            ok &= s.dot(g, y) <= 1 - s.dot(x, y) == s.sq(sub(y, x)) / 2
            error = s.sq(sub(sub(y, x), scale(f, delta * r)))
            ok &= r != 1 or error * p == (1 - p) * size
            small = error * 100 < size                                       # for the least delta
        return ok, small

    check(f"B1 Lemma 7: the greatest value of <x + delta f, .> is at s, the estimates in the proof, and the "
          f"distance from s to x + delta f, {len(SPACES)} spaces", everywhere(SPACES, n, lambda s: all(lemma(s))))
    altered("Lemma 7 with s = x + (1/2) delta f + o(delta)",
            everywhere(SPACES, n, lambda s: lemma(s, Fr(1, 2))[1]))


# ------------------------------------------------------------------ C  three pure states
def part_c(n=25):
    def c1(s, r=Fr(1, 2)):
        x = s.frame()
        y = [s.pure() for _ in range(3)]
        h = [sub(a, b) for a, b in zip(y, x)]
        value = s.dot(y[0], add(y[1], y[2]))
        return 0 <= value <= r * sum(s.sq(a) for a in h) + s.dot(h[0], add(h[1], h[2]))
    check(f"C1 the inequality in the proof of Proposition 8, {len(HIGH)} spaces, {n} triples each",
          everywhere(HIGH, n, c1))
    altered("the inequality with 1/4 in the place of 1/2", everywhere(HIGH, n, lambda s: c1(s, Fr(1, 4))))

    def joint(s, k):
        x = s.frame()[:k]
        return rank([sum((s.no(y, e) for y in x), []) for e in s.basis()]) == s.dim
    check(f"C2 Proposition 8: T_1 f = T_2 f = T_3 f = 0 only for f = 0, {len(HIGH)} spaces",
          everywhere(HIGH, 1, lambda s: joint(s, 3)))
    altered("Proposition 8 for two states", everywhere(HIGH, 1, lambda s: joint(s, 2)))

    def c3(s):
        x = s.frame()
        sizes = {}
        for i, j in itertools.combinations(range(s.rank), 2):
            def part(v):
                v = s.noes([y for k, y in enumerate(x) if k not in (i, j)], v)
                v = sub(v, s.no(x[i], v))
                return sub(v, s.no(x[j], v))
            sizes[i, j] = rank([part(e) for e in s.basis()])
        if isinstance(s, Matrices):
            assert set(sizes.values()) == {s.d}
        return s.rank + sum(sizes.values()) == s.dim
    check(f"C3 (5.1): the dimensions of the N_ij and of the lines through the x_i add to that of V, "
          f"{len(SPACES)} spaces", everywhere(SPACES, 1, c3))


# ------------------------------------------------------------------ D  the theorems
def parts(s, x, y):
    """The numbers <x_i, y> and the parts y_ij of y in N_ij, for a frame x."""
    p = [s.dot(a, y) for a in x]
    out = {}
    for i, j in itertools.combinations(range(s.rank), 2):
        v = s.noes([a for k, a in enumerate(x) if k not in (i, j)], y)
        out[i, j] = sub(sub(v, scale(x[i], p[i])), scale(x[j], p[j]))
    return p, out


def two(s):
    while True:
        x, y = s.pure(), s.pure()
        if s.dot(x, y) < 1:
            return x, y


def part_d(n=12):
    check(f"D1 Theorem 1: P_x' y is a positive multiple of a pure state, {len(SPACES)} spaces, {3 * n} times each",
          everywhere(SPACES, 3 * n, lambda s: s.ray(s.no(*two(s)))))

    def both(s):
        x, y = two(s)
        return s.ray(add(s.yes(x, y), s.no(x, y)))
    altered("Theorem 1 for P_x + P_x'", everywhere(SPACES, n, both))

    def d2(s, r=2):
        x, y = s.frame(), s.pure()
        p, q = parts(s, x, y)
        total = [Fr(0)] * s.dim
        for v in [scale(a, t) for a, t in zip(x, p)] + list(q.values()):
            total = add(total, v)
        return total == y and all(s.sq(q[i, j]) == r * p[i] * p[j] for i, j in q)
    check("D2 the parts of a pure state y in (5.1) add to y, and |y_ij|^2 = 2 p_i p_j", everywhere(SPACES, n, d2))
    altered("|y_ij|^2 = p_i p_j", everywhere(SPACES, n, lambda s: d2(s, 1)))

    def d3(s, sign=1):
        x, y = two(s)
        r = sign / (1 - s.dot(x, y))
        other = sub(add(x, scale(s.no(x, y), abs(r))), y)
        return (add(x, scale(s.no(x, y), r)) == add(y, scale(s.no(y, x), r))
                and s.ray(other) and s.dot(y, other) == 0)
    check("D3 x + y_x = y + x_y, and what y leaves of the sum is a pure state that y excludes",
          everywhere(SPACES, n, d3))
    altered("x - y_x = y - x_y", everywhere(SPACES, n, lambda s: d3(s, -1)))

    def formula(s, x, v, r=1): return scale(sub(add(v, scale(s.yes(x, v), r)), s.no(x, v)), Fr(1, 2))

    def d4(s, r=1):
        x, v = s.pure(), s.any()
        return formula(s, x, v, r) == s.times(x, v)
    check("D4 Theorem 2: x.v = (v + P_x v - P_x' v)/2 for all v in V", everywhere(SPACES, n, d4))
    altered("Theorem 2 without P_x", everywhere(SPACES, n, lambda s: d4(s, 0)))

    def d5(s):
        x, v, w = s.frame(), s.any(), s.any()
        r = [Fr(rng.randint(-3, 3)) for _ in x]

        def left(numbers, v):
            out = [Fr(0)] * s.dim
            for t, y in zip(numbers, x):
                out = add(out, scale(formula(s, y, v), t))
            return out
        squares = [t * t for t in r]
        a = [Fr(0)] * s.dim
        for t, y in zip(r, x):
            a = add(a, scale(y, t))
        return (left([1] * len(x), v) == v and s.dot(left(r, v), w) == s.dot(v, left(r, w))
                and left(r, a) == left(squares, s.one) and s.u(a) == sum(r)
                and left(r, left(squares, v)) == left(squares, left(r, v)))
    check("D5 the unit, the symmetry of L_a, the square and the trace of a, and the Jordan identity",
          everywhere(SPACES, n, d5))

    def d6(s):
        x, y, v = s.frame(), s.pure(), s.any()
        k = rng.randint(1, s.rank - 1)
        inside, outside = s.away(*x[k:]), s.away(*x[:k])
        a, b = s.noes(x[k:], y), s.noes(x[:k], y)
        return (s.noes(x[k:], inside) == inside and not any(s.noes(x[:k], inside))
                and s.noes(x[:k], outside) == outside and not any(s.noes(x[k:], outside))
                and s.u(a) + s.u(b) == 1 and all(s.ray(c) or not any(c) for c in (a, b))
                and not any(s.noes(x, v)))
    check("D6 Lemma 9: complementary filters for a face, which leave pure states pure", everywhere(SPACES, 2 * n, d6))


# ------------------------------------------------------------------ E  the chain law
def part_e(n=20):
    def e1(s):
        x, v = s.frame(), s.any()
        k = rng.randint(2, s.rank - 1)
        g = s.away(*x[k:])
        ok = s.yes(g, s.noes(x[k:], v)) == s.yes(g, v)
        # the filter for a face is the same for another frame
        if s.rank - k >= 2:
            c = s.away(*x[:k], *x[k + 2:])
            other = sub(add(x[k], x[k + 1]), c)
            ok &= s.noes([c, other] + x[k + 2:], v) == s.noes(x[k:], v)
        return ok
    check(f"E1 Lemma 9: P_G P_F = P_G for G in F, {len(HIGH)} spaces, {n} times each", everywhere(HIGH, n, e1))

    def e2(s, inside=True):
        while True:
            z, x = s.away(), s.pure()                                     # F: the states that z excludes
            v = s.no(z, x)
            if s.u(v):
                break
        x_f = scale(v, 1 / s.u(v))
        g = s.away(z) if inside else s.pure()                             # a pure state in F, and a face of F
        h = s.away(z, g)
        ok = s.ray(x_f) and s.dot(x, g) == s.u(v) * s.dot(x_f, g)
        return ok and (not inside or s.u(s.noes([z, h], x)) == s.u(v) * s.u(s.noes([z, h], x_f)))
    check("E2 (2.2): p(x, G) = p(x, F) p(x_F, G) for G in F, with a pure state x_F", everywhere(HIGH, n, e2))
    altered("the chain law for a G that is not in F", everywhere(HIGH, n, lambda s: e2(s, False)))

    def e3(s, excluded=True):
        def p(x, y): return s.u(s.yes(y, x))
        while True:
            x, b = s.pure(), s.pure()
            if x != b:
                break
        y = s.away(b) if excluded else s.pure()                          # p(y, b) = 0
        left = s.no(b, x)
        x_b = scale(left, 1 / s.u(left))
        ok = s.ray(x_b) and p(x_b, b) == 0 and p(x, x_b) == 1 - p(x, b) > 0
        return ok and (p(y, b) == 0 or not excluded) and p(x, y) == p(x, x_b) * p(x_b, y)
    check(f"E3 (7.1): p(x, y) = p(x, x_b) p(x_b, y) for y that b excludes, {len(SPACES)} spaces, {n} times each",
          everywhere(SPACES, n, e3))
    altered("(7.1) for y that b does not exclude", everywhere(SPACES, n, lambda s: e3(s, False)))


# ------------------------------------------------------------------ F  unique spectra
def part_f():
    def f1(s):
        x, y = s.frame(), s.frame()
        r, t = ([Fr(rng.randint(-4, 4)) for _ in x] for _ in range(2))
        a = [Fr(0)] * s.dim
        for c, v in list(zip(r, x)) + [(-c, v) for c, v in zip(t, y)]:
            a = add(a, scale(v, c))
        table = [[s.dot(v, w) for w in y] for v in x]
        return (all(sum(row) == 1 for row in table) and all(sum(c) == 1 for c in zip(*table))
                and s.sq(a) == sum(table[i][j] * (r[i] - t[j]) ** 2 for i in range(len(x)) for j in range(len(x))))
    check("F1 unique spectra: the matrix of two frames, and the square of the length of a difference",
          everywhere(SPACES, 6, f1))


# ------------------------------------------------------------------ G  the example of Section 10, d = 4, over Q(i)
def c_mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def c_sub(x, y): return (x[0] - y[0], x[1] - y[1])


def c_inv(x):
    r = x[0] * x[0] + x[1] * x[1]
    return (x[0] / r, -x[1] / r)


def m_mul(a, b):
    return [[tuple(sum((c_mul(x, r[j])[k] for x, r in zip(row, b)), Fr(0)) for k in (0, 1)) for j in range(len(b[0]))]
            for row in a]


def m_sum(*terms):
    """The sum of r m over the pairs (r, m)."""
    size = range(4)
    return [[tuple(sum((r * m[i][j][k] for r, m in terms), Fr(0)) for k in (0, 1)) for j in size] for i in size]


def dagger(a): return [[(a[j][i][0], -a[j][i][1]) for j in range(len(a))] for i in range(len(a[0]))]
def diagonal(t): return [[(Fr(t[i]) if i == j else Fr(0), Fr(0)) for j in range(4)] for i in range(4)]
def m_trace(a, b): return sum((c_mul(a[i][k], b[k][i])[0] for i in range(4) for k in range(4)), Fr(0))


def reduce(a):
    """The rank, the determinant and, if there is one, the inverse of a."""
    rows = [list(row) + one for row, one in zip(a, diagonal([1] * 4))]
    r, det = 0, (Fr(1), Fr(0))
    for j in range(4):
        i = next((i for i in range(r, 4) if rows[i][j] != (0, 0)), None)
        if i is None:
            det = (Fr(0), Fr(0))
            continue
        if i != r:
            rows[i], rows[r], det = rows[r], rows[i], (-det[0], -det[1])
        det = c_mul(det, rows[r][j])
        t = c_inv(rows[r][j])
        rows[r] = [c_mul(t, x) for x in rows[r]]
        for i in range(4):
            if i != r and rows[i][j] != (0, 0):
                t = rows[i][j]
                rows[i] = [c_sub(x, c_mul(t, y)) for x, y in zip(rows[i], rows[r])]
        r += 1
    return r, det, [row[4:] for row in rows]


def root(r):
    """The fourth root of a rational number that has one."""
    def one(k):
        t = round(k ** 0.25)
        assert t ** 4 == k
        return t
    return Fr(one(r.numerator), one(r.denominator))


def height(a):
    """h(a) = sqrt(d) (det a)^(1/d) for d = 4."""
    _, det, _ = reduce(a)
    assert det[1] == 0
    return 2 * root(det[0])


def part_g(n=12):
    one = diagonal([1] * 4)
    def number(): return (Fr(rng.randint(-2, 2)), Fr(rng.randint(-2, 2)))

    def projection():
        while True:
            v = [[number()] for _ in range(4)]
            r = sum(x[0][0] ** 2 + x[0][1] ** 2 for x in v)
            if r:
                return m_sum((1 / r, m_mul(v, dagger(v))))

    def positive():
        """g t g* with a triangular g of determinant one and a diagonal t whose determinant is a fourth power."""
        g = [[number() if j < i else (Fr(int(i == j)), Fr(0)) for j in range(4)] for i in range(4)]
        t = [Fr(rng.randint(1, 4), rng.randint(1, 3)) for _ in range(3)]
        t.append(Fr(rng.randint(1, 3)) ** 4 / (t[0] * t[1] * t[2]))
        return m_mul(m_mul(g, diagonal(t)), dagger(g))

    def g1(r=1):
        a, b = positive(), positive()
        inverse = reduce(a)[2]
        return m_trace(a, b) >= r * height(a) * height(b), m_trace(a, inverse) == r * height(a) * height(inverse)
    tests = [g1() for _ in range(n)]
    check(f"G1 tr ab >= h(a) h(b), with equality for b = a^-1, {n} pairs", all(x and y for x, y in tests))
    altered("G1 with h(a) = (det a)^(1/d)", all(all(g1(Fr(1, 4))) for _ in range(3)))

    def pure_state(t):
        """a with trace one and c with det(a - c) = c^4: a = c(1 + b), where b has the eigenvalues t, 1/t, t, 1/t."""
        turn = one
        for _ in range(2):
            turn = m_mul(turn, m_sum((1, one), (-2, projection())))
        b = m_mul(m_mul(turn, diagonal([t, 1 / t, t, 1 / t])), dagger(turn))
        a = m_sum((1, one), (1, b))
        c = 1 / m_trace(a, one)
        return m_sum((c, a)), c

    def dot(v, w): return m_trace(v[0], w[0]) + v[1] * w[1]
    def minus(v): return m_sum((1, one), (-1, v[0])), -v[1]

    good = mixed = uneven = True
    even = length = True
    for k in range(n):
        a, c = pure_state(Fr(rng.randint(1, 3), rng.randint(1, 3)) ** 2)
        x = a, height(a)
        inverse = reduce(a)[2]
        w = m_sum((1, one), (-c, inverse)), c * height(inverse)
        rest = minus(w)
        good &= m_trace(a, one) == 1 and reduce(m_sum((1, a), (-c, one)))[1] == (c ** 4, 0)
        good &= height(w[0]) == w[1] and height(rest[0]) == -rest[1]
        back = reduce(w[0])[2]
        r = 1 / m_trace(back, one)
        other = m_sum((r, back)), -height(m_sum((r, back)))
        good &= dot(w, x) == 1 == dot(rest, other) and dot(rest, x) == 0 == dot(w, other)
        b = positive()
        v = b, height(b) * Fr(rng.randint(-3, 3), 3)
        good &= dot(w, v) >= 0 and dot(rest, v) >= 0 and dot(w, v) + dot(rest, v) == m_trace(b, one)
        p = projection()
        q = m_sum((1, one), (-1, p))
        mixed &= reduce(m_mul(m_mul(q, a), q))[0] == 3
        even &= m_trace(p, a) == dot(w, (p, Fr(0)))
        length &= dot(x, x) == 1
    check(f"G2 (10.1): w and 1 - w are on the boundary and orthogonal to x' and x, {n} pure states", good)
    check(f"G3 what the filter P_x' for x = (p, 0) leaves of a pure state has rank d - 1, {n} cases", mixed)

    quarter = diagonal([Fr(1, 4)] * 4)
    p = projection()
    c = Fr(1, 8)                                                          # c^4 = det(1/4 - c)
    w = m_sum((1, one), (-c, reduce(quarter)[2])), c * height(reduce(quarter)[2])
    x = quarter, height(quarter)
    uneven &= m_trace(p, quarter) == Fr(1, 4) and dot(w, (p, Fr(0))) == Fr(1, 2) and dot(w, x) == 1
    check("G4 for a = 1/d the transition probabilities are 1/d and 1/2", uneven and height(w[0]) == w[1])
    altered("(S) in the example", even)
    check("G5 the pure state (1/d, 1/sqrt(d)) has the square length 2/d", dot(x, x) == Fr(2, 4) and x[1] == Fr(1, 2))
    altered("(B) in the example", length)

    good, near = True, True
    for k in range(1, 8):
        r = Fr(1, 2 ** k)
        top, delta = 1 / (1 - r ** 4), 2 * r / (1 - r ** 4)
        small = r ** 4 / (1 + 3 * r ** 4)
        p = diagonal([1, 0, 0, 0])
        s = diagonal([1 - 3 * small, small, small, small])
        s = s, height(s)
        gap = m_sum((top, one), (-1, p)), -delta                          # top 1 - (x + delta (0, 1))
        good &= height(gap[0]) == delta and dot(gap, s) == 0 and m_trace(s[0], one) == 1
        good &= abs(s[1] / delta ** 3 - Fr(1, 4)) < 4 * r ** 4 and 1 - s[0][0][0][0] < s[1]
        near = abs(s[1] - delta) < delta / 10                              # for the least delta
    check("G6 the state at which <x + delta (0, 1), .> is greatest, and its distance from x, of the order delta^3", good)
    altered("Lemma 7 in the example", near)

    # d = 3 with diagonal matrices: (a, t) = (a_1, a_2, a_3, sqrt(3) t), so h(a) = (a_1 a_2 a_3)^(1/3) in this scale
    def pillow(v, w): return sum(x * y for x, y in zip(v[:3], w[:3])) + 3 * v[3] * w[3]
    def cubes():
        r = [Fr(rng.randint(1, 5), rng.randint(1, 3)) for _ in range(3)]
        return [x ** 3 for x in r], r[0] * r[1] * r[2]
    good = True
    for _ in range(20 * n):
        (a, h), (b, k) = cubes(), cubes()
        good &= pillow(a + [h], b + [-k]) >= 0
        good &= pillow(a + [h], [1 / x for x in a] + [-1 / h]) == 0 and pillow(a + [2 * h], [1 / x for x in a] + [-1 / h]) < 0
    third = Fr(1, 3)
    corners = [[Fr(int(i == j)) for j in range(4)] for i in range(3)]
    poles = [[third] * 3 + [third], [third] * 3 + [-third]]
    test = [[Fr(1, 2)] * 3 + [Fr(1, 2)], [Fr(1, 2)] * 3 + [-Fr(1, 2)]]           # w and 1 - w for a = 1/3
    center = [third] * 3 + [Fr(0)]
    good &= all(pillow(t, v) == (i == j) for i, t in enumerate(test) for j, v in enumerate(poles))
    good &= all(pillow(t, v) == (i == j) for i, t in enumerate(corners) for j, v in enumerate(corners))
    good &= all(abs(v[3]) ** 3 == v[0] * v[1] * v[2] for v in test + poles)       # on the boundary of the cone
    good &= center == [sum(v) / 2 for v in zip(*poles)] == [sum(v) / 3 for v in zip(*corners)]
    check(f"G7 the pillow: self-dual, {20 * n} pairs, and its center has the spectra 1/3, 1/3, 1/3 and 1/2, 1/2", good)


# ------------------------------------------------------------------ H  the examples of Section 9
def part_h(n=300):
    size = 5

    def inside(v):
        """(t, r, s, z) is in the cone over K, that is, t K contains (r, s, z)."""
        t, r, s, z = v
        return (t >= 0 and r * r + s * s <= t * t
                and all(2 * abs(x) <= t - s and x * x + r * r <= t * t for x in z))

    def some(edge=False):
        """A vector of the cone. With edge, one component of z is as great as it can be."""
        while True:
            m = Fr(rng.randint(0, 9), rng.randint(1, 9))
            r, root = (1 - m * m) / (1 + m * m) * rng.choice((1, -1)), 2 * m / (1 + m * m)      # r^2 + root^2 = 1
            s = Fr(rng.randint(-12, 12), 12)
            if s * s <= root * root:
                break
        most = min((1 - s) / 2, root)
        z = [most * Fr(rng.randint(-6, 6), 6) for _ in range(size)]
        if edge:
            z[rng.randrange(size)] = most
        t = Fr(rng.randint(1, 9), rng.randint(1, 4))
        return [t, t * r, t * s, [t * x for x in z]]

    zero = [Fr(0)] * size
    x, y, y1 = [1, 0, 1, zero], [1, 1, 0, zero], [1, -1, 0, zero]
    tests = {"x": lambda v: (v[0] + v[2]) / 2, "y": lambda v: (v[0] + v[1]) / 2, "y1": lambda v: (v[0] - v[1]) / 2}
    def times(k, v): return [k * v[0], k * v[1], k * v[2], [k * a for a in v[3]]]
    def no(v): return [(v[0] - v[2]) / 2, Fr(0), (v[2] - v[0]) / 2, list(v[3])]                       # P_x'
    good = all(inside(v) for v in (x, y, y1))
    good &= [[tests[k](v) for v in (x, y, y1)] for k in ("x", "y", "y1")] == [[1, Fr(1, 2), Fr(1, 2)], [Fr(1, 2), 1, 0],
                                                                              [Fr(1, 2), 0, 1]]
    for i in range(n):
        v = some(i % 2 == 0)
        w = no(v)
        good &= inside(v) and inside(w) and no(w) == w and tests["x"](v) + w[0] == v[0] and tests["x"](w) == 0
        good &= tests["y"](v) + tests["y1"](v) == v[0] and no(times(tests["x"](v), x)) == [0, 0, 0, zero]
        a = Fr(rng.randint(0, 5))                                                 # b = a(t - s) + c.z with |c| <= 2a
        c = [Fr(rng.randint(-3, 3)) for _ in range(size)]
        total = sum(abs(k) for k in c) or 1
        c = [2 * a * k / total for k in c]
        def form(v): return a * (v[0] - v[2]) + sum(k * q for k, q in zip(c, v[3]))
        good &= form(v) >= 0 and form(x) == 0 and form(w) == form(v)
    left = no(y)
    ends = [[Fr(1, 2), Fr(0), -Fr(1, 2), [Fr(k, 2) * (-1) ** j for j in range(size)]] for k in (1, -1)]
    good &= left == [Fr(1, 2), 0, -Fr(1, 2), zero] and all(inside(e) for e in ends)
    good &= [sum(q) / 2 for q in zip(*(e[:3] for e in ends))] == left[:3]
    check(f"H1 the thickened disc of Section 9: filters, (S), and a filter that leaves a mixture, {n} vectors", good)

    # The cone of dimension five. The basis is x_1, x_2, x_3 of the frame at the start, and J w_1, J w_2 in the plane N.
    third, one = Fr(1, 3), [Fr(1)] * 3 + [Fr(0)] * 2

    def dot(a, b):
        return sum(p * q for p, q in zip(a[:3], b[:3])) + third * (2 * a[3] * b[3] + 2 * a[4] * b[4] - a[3] * b[4] - a[4] * b[3])

    def comb(p, a, q, b): return [p * k + q * m for k, m in zip(a, b)]
    def members(frame): return [comb(third, one, 1, v) for v in frame[0]]

    def near(frame, turn, tan):
        """The frame y_i at the angle phi with tan(phi/2) = tan, for J turned by turn * 120 degrees, and its own J."""
        cos, sin = (1 - tan * tan) / (1 + tan * tan), 2 * tan / (1 + tan * tan)
        w, j = frame
        return ([comb(cos, w[i], sin, j[(i + turn) % 3]) for i in range(3)],
                [comb(-sin, w[i], cos, j[(i + turn) % 3]) for i in range(3)])

    def apart(new, frames): return all(dot(a, b) > 0 for old in frames for a in members(old) for b in members(new))

    start = ([[Fr(int(i == k)) - (third if k < 3 else 0) for k in range(5)] for i in range(3)],
             [[Fr(k) for k in v] for v in ([0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 0, -1, -1])])
    frames, tan, good = [start], Fr(1, 2), True
    for _ in range(2):
        for frame in list(frames):
            for turn in range(3):
                while not apart(near(frame, turn, tan), frames):
                    tan /= 2
                new = near(frame, turn, tan)
                cos, sin = (1 - tan * tan) / (1 + tan * tan), 2 * tan / (1 + tan * tan)
                x, y = members(frame), members(new)
                good &= [[dot(a, b) for b in y] for a in y] == [[int(i == k) for k in range(3)] for i in range(3)]
                good &= [sum(k) for k in zip(*y)] == one
                good &= all(dot(y[i], x[k]) == (1 - cos) / 3 for i in range(3) for k in range(3) if i != k)
                b2, b3, n1, n2 = (Fr(rng.randint(-5, 5)) for _ in range(4))      # c = b2 x_2 + b3 x_3 + n1 J w_1 + n2 J w_2
                normal = comb(n1, frame[1][0], n2, frame[1][1])
                form = comb(1, comb(b2, x[1], b3, x[2]), 1, normal)
                good &= dot(form, y[0]) == (1 - cos) / 3 * (b2 + b3) + sin * dot(normal, frame[1][turn])
                frames.append(new)
    pure = [z for frame in frames for z in members(frame)]
    for i, frame in enumerate(frames):
        x = members(frame)
        left = [z for k, z in enumerate(pure) if k // 3 != i]
        good &= all(dot(x[1], z) > 0 and dot(x[2], z) > 0 and sum(dot(a, z) for a in x) == 1 for z in left)
    check(f"H2 the cone of dimension five of Section 9: {len(frames)} frames, and what P_x' leaves of a state of another frame", good)
    pair = near(start, 0, Fr(1, 8)), near(start, 1, Fr(1, 8))
    altered("H2 for two frames at the same angle", apart(pair[1], pair[:1]))


part_a()
part_b()
part_c()
part_d()
part_e()
part_f()
part_g()
part_h()

if MUTATE:
    for name, holds in claims:
        print(("MISSED   " if holds else "detected ") + name)

print()
print(f"{len(results)} checks, {results.count(False)} failed")
missed = sum(holds for _, holds in claims)
if MUTATE:
    print(f"{len(claims)} altered claims, {missed} missed")
sys.exit(1 if not all(results) or (MUTATE and missed) else 0)
