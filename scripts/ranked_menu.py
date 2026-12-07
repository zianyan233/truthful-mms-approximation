"""A deterministic 2/3-MMS direct mechanism for three agents with public rankings."""

from fractions import Fraction as F
from itertools import pairwise

# C chooses. P and Q always receive a fixed completion in the selected alternative.
# Each row starts with one nine-item block and repeats its second block forever.
WORDS = (
    ("CPQQPQQPQ", "QPQQPQQPQ"),
    ("PCQQPQQQP", "QCQQPQQQP"),
    ("PQCPQCCQC", "PQCPQCCQC"),
    ("PQCCQPQQP", "QQPQQPQQP"),
)
WEIGHTS = (F(2, 9), F(2, 9), F(4, 9), F(1, 9))


def menu_owner(option, rank):
    """Return the role assigned to a one-based position in a zero-based menu row."""
    if rank < 1:
        raise ValueError("ranks start at 1")
    if option not in range(len(WORDS)):
        raise ValueError("unknown alternative")
    first, repeat = WORDS[option]
    return (first if rank <= 9 else repeat)[(rank - 1) % 9]


def allocate(reports):
    """Rows C,P,Q in public rank order. Return disjoint tuples of one-based ranks."""
    if len(reports) != 3 or len({len(v) for v in reports}) != 1:
        raise ValueError("three reports on the same goods are required")
    for v in reports:
        if any(x < 0 for x in v) or any(x < y for x, y in pairwise(v)):
            raise ValueError("the reports must respect the public order")
    m = len(reports[0])

    def score(option):
        return sum(
            x for rank, x in enumerate(reports[0], 1) if menu_owner(option, rank) == "C"
        )

    option = max(range(4), key=score)  # ties go to the first option
    return tuple(
        tuple(j for j in range(1, m + 1) if menu_owner(option, j) == a) for a in "CPQ"
    )


def allocate_public(reports, rankings):
    """Three arbitrary public rankings, each listing the one-based good identifiers."""
    if len(reports) != 3 or len(rankings) != 3:
        raise ValueError("three agents are required")
    m = len(reports[0])
    goods = set(range(1, m + 1))
    for row, order in zip(reports, rankings):
        if len(row) != m or len(order) != m or set(order) != goods:
            raise ValueError("each public order must be a permutation of the goods")
        v = [row[j - 1] for j in order]
        if any(x < 0 for x in v) or any(x < y for x, y in pairwise(v)):
            raise ValueError("the reports must respect the public orders")
    alternatives = []
    for option in range(4):
        pointers = [0] * 3
        used = set()
        bundles = [[], [], []]
        for rank in range(1, m + 1):
            i = "CPQ".index(menu_owner(option, rank))
            while rankings[i][pointers[i]] in used:
                pointers[i] += 1
            g = rankings[i][pointers[i]]
            bundles[i].append(g)
            used.add(g)
        alternatives.append(tuple(map(tuple, bundles)))
    return max(alternatives, key=lambda a: sum(reports[0][g - 1] for g in a[0]))


def check_prefixes():
    first_ranks = ((2, 3), (1, 3), (1, 2))
    counts = [{a: 0 for a in "CPQ"} for _ in range(4)]
    excess = []
    for t in range(1, 19):
        for s, row in enumerate(counts):
            row[menu_owner(s, t)] += 1
        for s, rs in enumerate(first_ranks):
            for agent, r in zip("PQ", rs):
                assert counts[s][agent] >= F(2, 3) * F(max(0, t - r + 1), 4 - r)
        avg = sum(w * row["C"] for w, row in zip(WEIGHTS, counts))
        d = 9 * avg - 2 * t
        assert d >= 0 and d.denominator == 1
        excess.append(int(d))
    # For t>=9 every subsequent nine positions repeat. Check drift for the six
    # passive-agent inequalities and the weighted chooser inequality exactly.
    for s, rs in enumerate(first_ranks):
        for agent, r in zip("PQ", rs):
            increment = sum(menu_owner(s, j) == agent for j in range(10, 19))
            assert increment >= F(2, 3) * F(9, 4 - r)
    assert (
        sum(
            w * sum(menu_owner(s, j) == "C" for j in range(10, 19))
            for s, w in enumerate(WEIGHTS)
        )
        == 2
    )
    return excess


if __name__ == "__main__":
    print("9 times chooser prefix excess at t=1,...,18:", check_prefixes())
    print("Repeated nine-rank increments verify the inequalities for every m.")
    v = ((1,) * 7, (1,) * 7, (3, 1, 1, 1, 1, 1, 1))
    bundles = allocate(v)
    assert bundles[2] == (2, 5)
    print("Seven-good tight example, bundles C,P,Q:", bundles, "Q utility/MMS = 2/3")
