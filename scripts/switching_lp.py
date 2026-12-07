"""Exact finite-domain profile-switching LP. Python 3, standard library only."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, pairwise, product
from math import lcm


@lru_cache(None)
def group_splits(count, n):
    """Counts received by n agents. Unused copies go to disposal."""
    if n == 0:
        return [()]
    return [
        (k,) + rest for k in range(count + 1) for rest in group_splits(count - k, n - 1)
    ]


def simplex_game(payoffs, shift):
    """Solve the restricted matrix game by a Fraction packing simplex, with Bland pivots."""
    nr, nc = len(payoffs), len(payoffs[0])
    table = []
    basis = []
    for i, row in enumerate(payoffs):
        table.append(
            [F(x + shift) for x in row] + [F(i == j) for j in range(nr)] + [F(1)]
        )
        basis.append(nc + i)
    obj = [F(-1)] * nc + [F(0)] * (nr + 1)
    while True:
        entering = next((k for k, x in enumerate(obj[:-1]) if x < 0), None)
        if entering is None:
            break
        leaving = min(
            (i for i, r in enumerate(table) if r[entering] > 0),
            key=lambda i: (table[i][-1] / table[i][entering], basis[i]),
        )
        row = table[leaving]
        pivot = row[entering]
        row[:] = [x / pivot for x in row]
        for other in [obj] + table:
            coef = other[entering]
            if other is not row and coef:
                other[:] = [y - coef * x for x, y in zip(row, other)]
        basis[leaving] = entering
    scale = obj[-1]
    weights = [F(0)] * nc
    for i, col in enumerate(basis):
        if col < nc:
            weights[col] = table[i][-1] / scale
    return 1 / scale - shift, [x / scale for x in obj[nc:-1]], weights


class SwitchingLP:
    """Anonymous lotteries on agent permutations of symmetric finite report profiles."""

    def __init__(self, groups, reports, n, alpha, profiles=None, comparisons=None):
        self.n, self.groups, self.alpha = n, groups, alpha
        self.reports = tuple(tuple(map(F, row)) for row in reports)
        assert all(len(v) == len(groups) and min(v) >= 0 for v in self.reports)
        mult = lcm(*(x.denominator for row in self.reports for x in row))
        self.scale = mult * lcm(*range(1, n + 1))
        integer = [tuple(int(x * mult) for x in row) for row in self.reports]
        assignments = [
            tuple(zip(*cols)) for cols in product(*(group_splits(k, n) for k in groups))
        ]
        utility = {
            b: tuple(sum(x * y for x, y in zip(b, row)) for row in integer)
            for a in assignments
            for b in a
        }
        shares = tuple(
            max(min(utility[b][t] for b in a) for a in assignments)
            for t in range(len(reports))
        )
        self.mms = tuple(F(x, mult) for x in shares)
        types = range(len(reports))
        self.profiles = sorted(
            set(
                profiles
                if profiles is not None
                else combinations_with_replacement(types, n)
            )
        )
        self.edges = []  # (truthful profile, true type, deviating profile, report)
        for h, p in enumerate(self.profiles):
            for a in sorted(set(p)):
                for b in types:
                    if a == b:
                        continue
                    q = list(p)
                    q[q.index(a)] = b
                    q = tuple(sorted(q))
                    if q in self.profiles and (
                        comparisons is None or (p, a, b) in comparisons
                    ):
                        self.edges.append((h, a, self.profiles.index(q), b))
        self.terms = []
        self.actions = []
        self.outcomes = []
        for h, p in enumerate(self.profiles):
            terms = []
            for e, (k, a, l, b) in enumerate(self.edges, 1):
                if h == k:
                    terms.append((e, a, a, -1))
                if h == l:
                    terms.append((e, b, a, 1))
            self.terms.append([e for e, _, _, _ in terms])
            # Equal utility vectors are interchangeable in this LP.
            acts = {}
            for alloc in assignments:
                if any(
                    p[i] == p[i - 1] and alloc[i] < alloc[i - 1] for i in range(1, n)
                ):
                    continue
                if any(
                    utility[b][t] * alpha.denominator < shares[t] * alpha.numerator
                    for b, t in zip(alloc, p)
                ):
                    continue
                counts = {t: p.count(t) for t in p}
                values = {
                    (t, a): sum(utility[b][a] for b, s in zip(alloc, p) if s == t)
                    * (self.scale // (mult * counts[t]))
                    for _, t, a, _ in terms
                }
                act = tuple(sign * values[t, a] for _, t, a, sign in terms)
                acts.setdefault(act, alloc)
            if not acts:
                raise ValueError(f"No fair allocation at {p}")
            self.actions.append(list(acts))
            self.outcomes.append(list(acts.values()))
        self.shift = 1 + max(
            sum(x * g for x, g in zip(row, groups)) for row in integer
        ) * (self.scale // mult)

    def payoffs(self, policy):
        total = [0] * (
            1 + len(self.edges)
        )  # the first row is the zero regret lower bound
        for terms, acts, j in zip(self.terms, self.actions, policy):
            for e, value in zip(terms, acts[j]):
                total[e] += value
        return total

    def best_response(self, dual):
        # Integer pricing with a common exact denominator.
        den = lcm(*(v.denominator for v in dual))
        w = [int(x * den) for x in dual]
        result = []
        for terms, acts in zip(self.terms, self.actions):
            nonzero = [(i, w[e]) for i, e in enumerate(terms) if w[e]]
            result.append(
                min(
                    range(len(acts)),
                    key=lambda j: sum(c * acts[j][i] for i, c in nonzero),
                )
            )
        return tuple(result)

    def verify(self, policies, primal, dual):
        assert min(primal) >= 0 and sum(primal) == 1
        assert min(dual) >= 0 and sum(dual) == 1
        columns = [self.payoffs(col) for col in policies]
        upper = max(
            sum(w * col[e] for w, col in zip(primal, columns)) for e in range(len(dual))
        )
        lower = sum(v * w for v, w in zip(self.payoffs(self.best_response(dual)), dual))
        assert lower == upper, (lower, upper)
        return upper / self.scale

    def solve(self):
        # Double oracle: omitted pure columns factor as independent choices at each profile.
        rows = [0]
        policies = [tuple(0 for _ in self.profiles)]
        cols = [self.payoffs(policies[0])]
        while True:
            game = [[c[e] for c in cols] for e in rows]
            val, y, p = simplex_game(game, self.shift)
            dual = [F(0)] * (1 + len(self.edges))
            for e, w in zip(rows, y):
                dual[e] = w
            rvalues = [
                sum(prob * c[e] for prob, c in zip(p, cols) if prob)
                for e in range(len(dual))
            ]
            row = max(range(len(dual)), key=rvalues.__getitem__)
            policy = self.best_response(dual)
            col = self.payoffs(policy)
            price = sum(w * x for w, x in zip(dual, col) if w)
            if rvalues[row] <= val and price >= val:
                value = self.verify(policies, p, dual)
                return value, [(q, w) for q, w in zip(policies, p) if w], dual
            if rvalues[row] > val:
                assert row not in rows
                rows.append(row)
            if price < val:
                assert policy not in policies
                policies.append(policy)
                cols.append(col)


def six_good_model(epsilon, alpha):
    reports = [(4, 1, 1), (1, 4, 1), (5 + epsilon, 3, 1)]
    return SwitchingLP((2, 2, 2), reports, 3, alpha)


def small_cases():
    for epsilon, alpha in [
        (F(1, 20), F(4, 5)),
        (F(1, 20), F(5, 6)),
        (F(1, 100), F(251, 300)),
        (F(1, 20), F(17, 20)),
        (F(1, 8), F(7, 8)),
    ]:
        yield f"six-good-eps={epsilon}-alpha={alpha}", six_good_model(epsilon, alpha)
    for k in range(1, 6):
        # Group order is one special, two large goods, k units.
        j = 1
        reports = [
            (1, k + 1, 1),
            (1 + 2 * j - F(1, 20), k + 1 - j, 1),
            (k + 1, k + 1 - k // 2, 1),
        ]
        for alpha in [F(5, 6) + F(1, 300), F(6, 7)]:
            yield f"chain-{k + 3}-{alpha}", SwitchingLP((1, 2, k), reports, 3, alpha)
    # The nine-good source chain; include the three changed-agent comparison orbits
    # actually needed by its proof. Every included comparison is a valid TIE constraint.
    for k, alpha in [(5, F(17, 20)), (6, F(87, 100))]:
        j = 1
        types = [
            (1, k + 1, 1),
            (1 + 2 * j - F(1, 20), k + 1 - j, 1),
            (k + 1, k + 1 - k // 2, 1),
        ]
        profiles = [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 2)]
        edges = {((0, 0, 2), 0, 1), ((0, 0, 2), 2, 1), ((0, 0, 1), 1, 0)}
        yield (
            f"source-chain-{k + 3}",
            SwitchingLP((1, 2, k), types, 3, alpha, profiles, edges),
        )
    # Public compatible reports, including the literature's homogeneous star.
    for n in [3, 4]:
        for m in [7, 8] if n == 3 else [8, 9]:
            groups = ((1,) * (n - 3)) + (m - (n - 3) - 6, 3, 1, 1, 1)
            # Extra goods first, then smalls, medium goods, two d goods, largest core good.
            reports = [
                (10,) * (n - 3) + (1, 3, 6 - F(1, 20), 6, 7),
                (9,) * (n - 3) + (1, 3, 4, 5, 7),
            ]
            ps = [(0,) * n, (0,) * (n - 1) + (1,)]
            for alpha in [F(89, 100), F(91, 100)]:
                yield (
                    f"rank-star-{n}-{m}-{alpha}",
                    SwitchingLP(groups, reports, n, alpha, ps, {((0,) * n, 0, 1)}),
                )
    # Common strictly increasing ranks. Original compatible types are perturbed
    # in the same direction, with fully labeled goods and every switch included.
    for n, m in [(3, 8), (4, 7)]:
        large = (10,) * (n - 3)
        v = ((1,) * (m - (n - 3) - 6)) + (3, 3, 3, 6 - F(1, 20), 6, 7) + large
        w = ((1,) * (m - (n - 3) - 6)) + (3, 3, 3, 4, 5, 7) + (9,) * (n - 3)
        rows = [tuple(x + F(i, 10000) for i, x in enumerate(row, 1)) for row in (v, w)]
        assert all(all(x < y for x, y in pairwise(row)) for row in rows)
        yield f"strict-full-{n}-{m}", SwitchingLP((1,) * m, rows, n, F(89, 100))
    # Two-agent control with both directions on the full report cube.
    yield (
        "two-agent-control",
        SwitchingLP(
            (1, 1, 2),
            [(1, 3, 1), (3, 1, 1), (F(2, 3) + F(1, 100), F(2, 3), F(1, 3))],
            2,
            F(7, 10),
        ),
    )


if __name__ == "__main__":
    for name, model in small_cases():
        print(name, "MMS", ",".join(map(str, model.mms)), flush=True)
        optimum, primal, dual = model.solve()
        print(
            "  exact min worst additive regret",
            optimum,
            "profiles",
            len(model.profiles),
            "IC orbits",
            len(model.edges),
            "primal support",
            len(primal),
            "positive dual IC weights",
            [(i, str(x)) for i, x in enumerate(dual[1:], 1) if x],
            flush=True,
        )
