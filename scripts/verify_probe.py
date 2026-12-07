"""Reproduce the exact optima, or replay the saved certificates without re-solving."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path

from ranked_menu import allocate, allocate_public, check_prefixes, menu_owner
from switching_lp import small_cases


def solve_certificate(model):
    value, primal, dual = model.solve()
    lottery = []
    for i, allocs in enumerate(model.outcomes):
        marg = defaultdict(F)
        for action, w in primal:
            marg[action[i]] += w
        lottery.append(
            [{"bundles": allocs[j], "p": str(w)} for j, w in sorted(marg.items())]
        )
    return {
        "alpha": str(model.alpha),
        "mms": list(map(str, model.mms)),
        "value": str(value),
        "groups": model.groups,
        "reports": [list(map(str, row)) for row in model.reports],
        "profiles": model.profiles,
        "edges": model.edges,
        "lottery": lottery,
        "dual": list(map(str, dual)),
    }


def replay(model, cert):
    fields = (
        cert["alpha"],
        cert["mms"],
        tuple(cert["groups"]),
        cert["reports"],
        list(map(tuple, cert["profiles"])),
        list(map(tuple, cert["edges"])),
    )
    assert fields == (
        str(model.alpha),
        list(map(str, model.mms)),
        model.groups,
        [list(map(str, row)) for row in model.reports],
        model.profiles,
        model.edges,
    )
    dual = tuple(map(F, cert["dual"]))
    assert len(dual) == 1 + len(model.edges) and min(dual) >= 0 and sum(dual) == 1
    regrets = [F(0)] * len(dual)
    assert len(cert["lottery"]) == len(model.profiles)
    for k, entries in enumerate(cert["lottery"]):
        total = F(0)
        for entry in entries:
            w = F(entry["p"])
            alloc = tuple(map(tuple, entry["bundles"]))
            # Identifies an enumerated fair outcome, including the disposal option.
            j = model.outcomes[k].index(alloc)
            assert w > 0
            total += w
            for edge, x in zip(model.terms[k], model.actions[k][j]):
                regrets[edge] += w * x / model.scale
        assert total == 1
    best = model.payoffs(model.best_response(dual))
    floor = sum(w * x for w, x in zip(dual, best)) / model.scale
    assert max(regrets) == floor == F(cert["value"])
    return floor


def named_check(cert):
    """Independent labeled six-good primal and dual check on all 27 report profiles."""
    eps, alpha = F(1, 20), F(17, 20)
    rows = [(4, 4, 1, 1, 1, 1), (1, 1, 4, 4, 1, 1), (5 + eps, 5 + eps, 3, 3, 1, 1)]
    vals = [
        [sum(x for g, x in enumerate(row) if s >> g & 1) for s in range(64)]
        for row in rows
    ]
    allocs = [
        tuple(sum(1 << g for g, j in enumerate(owners) if j == i) for i in range(3))
        for owners in product(range(4), repeat=6)
    ]
    mu = [max(min(v[s] for s in alloc) for alloc in allocs) for v in vals]
    assert mu == [4, 4, 6]
    profs = list(product(range(3), repeat=3))
    canonical = list(map(tuple, cert["profiles"]))
    mean = {}
    for p in profs:
        # Lift each anonymous count-vector lottery to the named profile.
        cp = tuple(sorted(p))
        matches = [
            order
            for order in permutations(range(3))
            if tuple(cp[j] for j in order) == p
        ]
        expected = [[F(0) for _ in rows] for _ in p]
        for ent in cert["lottery"][canonical.index(cp)]:
            counts = ent["bundles"]
            assert all(sum(col) <= 2 for col in zip(*counts))
            assert all(len(b) == 3 and min(b) >= 0 for b in counts)
            w = F(ent["p"]) / len(matches)
            for order in matches:
                # Identical-valued goods within a pair can be assigned in either order.
                for i, j in enumerate(order):
                    for t, row in enumerate(rows):
                        u = sum(counts[j][k] * row[2 * k] for k in range(3))
                        if t == p[i]:
                            assert u >= alpha * mu[t]
                        expected[i][t] += w * u
        mean[p] = expected

    def switches():
        for p in profs:
            for i, a in enumerate(p):
                for b in range(3):
                    if b != a:
                        q = p[:i] + (b,) + p[i + 1 :]
                        yield p, i, a, b, q

    weighted = []
    worst = F(0)
    for p, i, a, b, q in switches():
        worst = max(worst, mean[q][i][a] - mean[p][i][a])
        if sorted(p) == [0, 0, 1] and a == 0 and b == 2:
            weighted.append((p, i, a, q, F(1, 12)))  # 6 edges
        if sorted(p) == [0, 0, 1] and a == 1 and b == 2:
            weighted.append((p, i, a, q, F(1, 12)))  # 3 edges
        if sorted(p) == [0, 0, 2] and a == 2 and b == 0:
            weighted.append((p, i, a, q, F(1, 12)))  # 3 edges
    assert len(allocs) == 4096 and len(profs) == 27
    assert sum(1 for _ in switches()) == 162 and len(weighted) == 12
    assert sum(w for *_, w in weighted) == 1
    # Table of local prices in the paper, before division by the 12 edges.
    local_prices = {
        (0, 0, 0): (6, F(181, 10)),
        (0, 0, 1): (224, -18),
        (0, 0, 2): (32, 2),
        (0, 1, 2): (134, 5),
    }
    floor = F(0)
    for p in profs:
        terms = []
        for truth, i, a, dev, weight in weighted:
            if truth == p:
                terms.append((i, a, -weight))
            if dev == p:
                terms.append((i, a, weight))
        profile_class = tuple(sorted(p))
        assert bool(terms) == (profile_class in local_prices)
        if terms:
            fair = [
                alloc
                for alloc in allocs
                if all(vals[t][s] >= alpha * mu[t] for t, s in zip(p, alloc))
            ]
            price = min(
                sum(w * vals[a][alloc[i]] for i, a, w in terms) for alloc in fair
            )
            assert (len(fair), 12 * price) == local_prices[profile_class]
            floor += price
    assert floor == worst == eps / 6 == F(cert["value"])
    print(
        "Independent labeled check: 4096 allocations incl. disposal, 27 profiles, 162 ICs,"
    )
    print("12 dual edges of weight 1/12; exact primal and dual =", floor)


def check_lottery_obstruction():
    tau, alpha = F(1, 10000), F(51, 100)
    rows = [
        tuple(F(x) + (6 - i) * tau for i, x in enumerate(base))
        for base in ((4, 4, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1))
    ]
    vals = [
        [sum(x for g, x in enumerate(row) if mask >> g & 1) for mask in range(64)]
        for row in rows
    ]
    allocs = [
        tuple(sum(1 << g for g, a in enumerate(owners) if a == i) for i in range(3))
        for owners in product(range(4), repeat=6)
    ]
    mu = [max(min(v[b] for b in alloc) for alloc in allocs) for v in vals]
    fair = [
        alloc
        for alloc in allocs
        if all(vals[t][b] >= alpha * mu[t] for t, b in zip((0, 1, 1), alloc))
    ]
    assert fair and min((a[0] & 3).bit_count() for a in fair) == 1
    # Check the matching construction on these strict rows. Each permutation
    # is an equally likely assignment of names to the three roles of PQRR.
    counts = [[0] * 6 for _ in range(3)]
    for role_names in permutations(range(3)):
        bundles = [0] * 3
        for g in range(6):
            role = (0, 1, 2, 2)[g % 4]
            agent = role_names[role]
            counts[agent][g] += 1
            bundles[agent] |= 1 << g
        for i, t in enumerate((0, 1, 1)):
            assert 2 * vals[t][bundles[i]] >= mu[t]
    assert all(n == 2 for row in counts for n in row)
    print("Strict CUQ control at alpha=51/100: every fair outcome gives the first")
    print("agent a top-two good; required expected count >= 1, CUQ count = 2/3.")


def check_public_orders():
    assert allocate_public([()] * 3, [()] * 3) == ((), (), ())
    for m in range(1, 9):
        common = tuple(range(1, m + 1))
        orders = [common, common[::-1], common[1::2] + common[::2]]
        reports = [
            tuple((m - order.index(g)) ** (1 + i) for g in common)
            for i, order in enumerate(orders)
        ]
        bundles = allocate_public(reports, orders)
        assert sorted(g for b in bundles for g in b) == list(common)
        # The proof works for every word, irrespective of the selected alternative.
        for option in range(4):
            free = set(common)
            for j in common:
                i = "CPQ".index(menu_owner(option, j))
                picked = next(g for g in orders[i] if g in free)
                assert reports[i][picked - 1] >= reports[i][orders[i][j - 1] - 1]
                free.remove(picked)
        same = [tuple(reversed(common))] * 3
        assert allocate_public(same, [common] * 3) == allocate(same)
    print(
        "Public-order allocation entry point and rank dominance checked on m=1,...,8."
    )


def main():
    if not __debug__:
        raise SystemExit("Run the verifier with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--write", type=Path, help="solve all LPs and save the certificates"
    )
    mode.add_argument(
        "--replay", type=Path, help="read and verify previously saved certificates"
    )
    args = parser.parse_args()
    data = json.loads(args.replay.read_text()) if args.replay else {}
    print("Exact worst additive regret in each test (zero is TIE on that LP).")
    done = set()
    for name, model in small_cases():
        if not args.replay:
            data[name] = solve_certificate(model)
        cert = data[name]
        value = replay(model, cert)
        done.add(name)
        print(
            f"{name}: n={model.n} m={sum(model.groups)} alpha={model.alpha} "
            f"profiles={len(model.profiles)} IC={len(model.edges)} MMS={','.join(cert['mms'])} "
            f"primal=dual={value}",
            flush=True,
        )
    assert done == set(data)
    if args.write:
        args.write.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    named_check(data["six-good-eps=1/20-alpha=17/20"])
    check_lottery_obstruction()
    check_public_orders()
    excess = check_prefixes()
    print("Nine times chooser prefix surplus above (2/9)t, t=1,...,18:", *excess)
    print("All six passive prefix inequalities and all periodic increments verified.")
    v = ((1,) * 7, (1,) * 7, (3, 1, 1, 1, 1, 1, 1))
    # The row-4 deletion and residual PQQ pattern cover every prefix: after
    # rank 9 the nine-position period is also a multiple of three.
    word = "".join(menu_owner(3, j) for j in range(1, 19))
    assert word[2:4] == "CC" and word[:2] + word[4:] == ("PQQ" * 6)[:16]
    assert sum(v[2]) == 9 and v[2][0] == sum(v[2][1:4]) == sum(v[2][4:]) == 3
    assert allocate(v) == ((3, 6, 7), (1, 4), (2, 5))
    print("Tight example for this menu: bundles", allocate(v), "Q utility 2, MMS 3.")


if __name__ == "__main__":
    main()
