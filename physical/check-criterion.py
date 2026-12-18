"""Independent finite checks of the local classification. Python 3.10+, stdlib.
From this directory run python -B check-criterion.py or append --check to compare.
No Lean source, build output, or previously computed enumeration is read as input.

Every oriented cover has capacity total_supply+1. Feasible downward flow
decomposes into paths from supply to demand since ranks decrease, so total_supply
is already a sufficient cap. With integer data, the augmenting path algorithm
either realizes all demands exactly or produces a cut ruling out even real flows.
A separate graph calculation tests whether each task component is a chain.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys


@lru_cache(None)
def flow(levels, edges):
    """Vertices numbered in rank order. Edges given upwards (lower, upper)."""
    n = len(levels)
    d = [levels[0] + levels[-1] - 2 * k for k in levels]
    if sum(d):
        return "imbalance", sum(d), ()
    source, sink = n, n + 1
    res = [{} for _ in range(n + 2)]

    def arc(i, j, c):
        res[i][j], res[j][i] = c, 0

    total = sum(max(v, 0) for v in d)
    for i, j in edges:
        arc(j, i, total + 1)
    for i, v in enumerate(d):
        if v < 0:
            arc(source, i, -v)
        if v > 0:
            arc(i, sink, v)
    sent = 0
    while sent < total:
        queue = deque([source])
        pred = {source: None}
        while queue and sink not in pred:
            i = queue.popleft()
            for j, c in res[i].items():
                if c and j not in pred:
                    pred[j] = i
                    queue.append(j)
        if sink not in pred:
            # Reachable original vertices form a lower set with excess supply.
            cut = tuple(i for i in range(n) if i in pred)
            assert all(j not in cut or i in cut for i, j in edges)
            assert sum(d[i] for i in cut) == sent - total < 0
            return "cut", total - sent, cut
        step = total
        j = sink
        while j != source:
            i = pred[j]
            step = min(step, res[i][j])
            j = i
        sent += step
        j = sink
        while j != source:
            i = pred[j]
            res[i][j] -= step
            res[j][i] += step
            j = i
    # Check every signed equation using the reverse residual as flow.
    balance = [0] * n
    for i, j in edges:
        assert res[i][j] >= 0
        balance[i] += res[i][j]
        balance[j] -= res[i][j]
    assert balance == d
    return "pass", 0, ()


def inspect(ranks, edges, names=None, exposure=False):
    n = len(ranks)
    down = [{i} for i in range(n)]
    up = [{i} for i in range(n)]
    for i, j in sorted(edges, key=lambda e: e[1]):
        assert ranks[j] == ranks[i] + 1 and i < j
        down[j].update(down[i])
    for j in range(n):
        for i in down[j]:
            up[i].add(j)
    assert len(up[0]) == len(down[-1]) == n
    pairs = {(i, j) for j in range(n) for i in down[j]}
    if exposure:
        # Enumerate the actual weak flags and the adjacent endpoints.
        for length in (2, 3):
            seen = set()
            for x in product(range(n), repeat=length):
                if all((i, j) in pairs for i, j in zip(x, x[1:])):
                    padded = (0,) + x + (n - 1,)
                    seen.update(zip(padded, padded[2:]))
            assert seen == {(i, j) for i, j in pairs if length == 3 or i == 0 or j == n - 1}
    failures = []
    names = names if names is not None else list(range(n))
    low = high = True
    for i, j in sorted(pairs):
        nodes = sorted(up[i] & down[j])
        idx = {v: k for k, v in enumerate(nodes)}
        arcs = tuple((idx[a], idx[b]) for a, b in edges if a in idx and b in idx)
        levels = tuple(ranks[v] - ranks[i] for v in nodes)
        status, amount, cut = flow(levels, arcs)
        if status != "pass":
            low &= i != 0
            high &= j != n - 1
            row = dict(interval=[names[i], names[j]], failure=status)
            if status == "imbalance":
                row["sum_demand"] = amount
            else:
                row["excess_supply"] = amount
                row["lower_set"] = [names[nodes[v]] for v in cut]
            failures.append(row)
    return dict(intervals=len(pairs), principal=2*n-1, lower=low, upper=high,
                r2=low and high, r3_plus=not failures, failures=failures)


def orders(n):
    # Every new maximal label has a unique ideal of strict predecessors.
    if not n:
        yield ()
        return
    for before in orders(n-1):
        for mask in range(1 << (n-1)):
            if ideal(before, mask):
                yield before + (mask,)


def ideal(before, mask):
    return all(not (mask >> j & 1) or p & mask == p for j, p in enumerate(before))


def chains(before):
    # Transitivity of comparability, independent of the lattice of states.
    comp = [p | (1 << i) for i, p in enumerate(before)]
    for i, p in enumerate(before):
        for j in range(i):
            if p >> j & 1:
                comp[j] |= 1 << i
    return all(comp[i] == comp[j] for i, p in enumerate(comp)
               for j in range(i) if p >> j & 1)


def states(before, exposure=False):
    masks = [s for s in range(1 << len(before)) if ideal(before, s)]
    index = {v: k for k, v in enumerate(masks)}
    edges = [(index[s ^ (1 << k)], j) for j, s in enumerate(masks)
             for k in range(len(before)) if s >> k & 1 and s ^ (1 << k) in index]
    return inspect([v.bit_count() for v in masks], edges, masks, exposure)


def task_counts():
    out = []
    for n in range(1, 7):
        stats = Counter()
        orders_seen = set()
        for before in orders(n):
            assert before not in orders_seen
            orders_seen.add(before)
            result = states(before)
            expected = chains(before)
            assert result["r2"] == result["r3_plus"] == expected
            stats.update(dict(orders=1, chains=int(expected), intervals=result["intervals"],
                              principal=result["principal"],
                              **{k: int(result[k]) for k in ("r2","r3_plus","lower","upper")}))
        assert stats["orders"] == (0, 1, 2, 7, 40, 357, 4824)[n]
        assert stats["chains"] == (0, 1, 2, 5, 15, 52, 203)[n]
        out.append(dict(tasks=n, **stats))
    return out


def compositions(n):
    if not n:
        yield ()
    for a in range(1, n+1):
        for rest in compositions(n-a):
            yield (a,) + rest


@lru_cache(None)
def interfaces(a, b):
    # All bipartite incidence matrices with no empty row or column.
    rows = []
    for masks in product(range(1, 1 << b), repeat=a):
        joined = 0
        for m in masks:
            joined |= m
        if joined == (1 << b) - 1:
            rows.append(tuple((i, a+j) for i, m in enumerate(masks)
                              for j in range(b) if m >> j & 1))
    return rows


def bounded_counts():
    out, examples = [], {}
    for n in range(2, 10):
        stats = Counter()
        for internal in compositions(n-2):
            widths = (1,) + internal + (1,)
            ranks = [k for k, w in enumerate(widths) for _ in range(w)]
            options = [interfaces(a, b) for a, b in zip(widths, widths[1:])]
            for choice in product(*options):
                arcs = [(i+sum(widths[:k]), j+sum(widths[:k]))
                        for k, block in enumerate(choice) for i, j in block]
                v = inspect(ranks, arcs)
                stats.update(dict(orders=1, intervals=v["intervals"], principal=v["principal"],
                                  **{k: int(v[k]) for k in ("lower","upper","r2","r3_plus")}))
                assert not v["r3_plus"] or v["r2"]
                for side, other in (("lower","upper"),("upper","lower"),("r2","r3_plus")):
                    if v[side] and not v[other] and side not in examples:
                        examples[side] = dict(ranks=ranks, upward_edges=arcs,
                                              **inspect(ranks, arcs, exposure=True))
        out.append(dict(vertices=n, **stats))
    return out, examples


def canonical(ranks, edges):
    # Bounded graded order isomorphisms preserve ranks. Minimize over all
    # relabellings within a level. No global relabelling sets the dual equal.
    from itertools import permutations
    from math import factorial, prod
    widths = tuple(ranks.count(k) for k in range(ranks[-1]+1))
    groups = [tuple(i for i, rank in enumerate(ranks) if rank == k)
              for k in range(ranks[-1]+1)]
    best, sym = None, 0
    given = tuple(sorted(edges))
    for local in product(*(permutations(g) for g in groups)):
        perm = sum(local, ())
        label = tuple(sorted((perm[i], perm[j]) for i, j in edges))
        if best is None or label < best:
            best = label
        sym += label == given
    return (widths, best), prod(factorial(v) for v in widths) // sym


def separation_search():
    """Extend the minimal-size search by safe necessary conditions.
    An interval missing both endpoints in a poset of height <= 4 has
    height <= 2. Its entire flow can follow one saturated path. Higher
    diagrams only need testing when every principal demand sum vanishes.
    """
    from math import comb, prod

    def interface_count(a, b):
        # Start with nonempty rows, exclude empty columns by inclusion-exclusion.
        return sum((-1)**j * comb(b, j) * (2**(b-j)-1)**a for j in range(b+1))

    def principal_balance(ranks, arcs):
        down = [{i} for i in range(len(ranks))]
        up = [{i} for i in range(len(ranks))]
        for a, b in arcs:
            down[b].update(down[a])
        for b, v in enumerate(down):
            if sum(ranks[b] - 2*ranks[i] for i in v):
                return False
            for i in v:
                up[i].add(b)
        return all(sum(ranks[a]+ranks[-1]-2*ranks[j] for j in v) == 0
                   for a, v in enumerate(up))

    searched, classes, orbit = [], Counter(), {}
    for n in range(10, 13):
        stats = dict(vertices=n, height_ge_five=0, whole_balanced=0,
                     principal_balanced=0, r2=0, separated=0)
        for middle in compositions(n-2):
            if len(middle) < 4:
                continue
            w = (1,) + middle + (1,)
            sizes = [interface_count(a,b) for a,b in zip(w, w[1:])]
            stats["height_ge_five"] += prod(sizes)
            if sum((len(w)-1-2*k)*v for k,v in enumerate(w)):
                continue
            stats["whole_balanced"] += prod(sizes)
            ranks = [k for k,v in enumerate(w) for _ in range(v)]
            options = []
            start = 0
            for k, (a,b) in enumerate(zip(w,w[1:])):
                parts = interfaces(a,b)
                assert len(parts) == sizes[k]
                options.append([tuple((i+start,j+start) for i,j in part) for part in parts])
                start += a
            for choice in product(*options):
                edges = sum(choice, ())
                if not principal_balance(ranks, edges):
                    continue
                stats["principal_balanced"] += 1
                result = inspect(ranks, edges)
                if result["r2"]:
                    stats["r2"] += 1
                    if not result["r3_plus"]:
                        stats["separated"] += 1
                        key, size = canonical(ranks, edges)
                        classes[key] += 1
                        orbit[key] = size
        searched.append(stats)
    assert [v["separated"] > 0 for v in searched] == [False, False, True]
    assert classes == orbit
    representatives = []
    for (widths, edges), count in sorted(classes.items()):
        levels = [i for i, n in enumerate(widths) for _ in range(n)]
        check = inspect(levels, edges, exposure=True)
        assert check["r2"] and not check["r3_plus"]
        representatives.append(dict(orbit=count, ranks=levels, upward_edges=edges, **check))
    return dict(counts=searched, isomorphism_classes=len(classes), representatives=representatives)


def main():
    tasks = task_counts()
    graded, examples = bounded_counts()
    labels = "0abcdefghij1"
    layers = [0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5]
    nexts = ["ab", "cd", "de", "f", "fh", "gh", "i", "ij", "j", "1", "1", ""]
    arcs = [(i, labels.index(j)) for i, js in enumerate(nexts) for j in js]
    sep = inspect(layers, arcs, labels, True)
    assert sep["r2"] and not sep["r3_plus"] and sep["intervals"] == 60
    assert sep["failures"] == [dict(interval=["a","i"],failure="imbalance",sum_demand=1)]
    # A balanced interval can fail by a cut. Five lower vertices are
    # supplied through just one upper vertex and the common top.
    levels = [0] + [1]*6 + [2]*6 + [3]
    edges = [(0, i) for i in range(1, 7)] + [(i, 7) for i in range(1, 6)]
    edges += [(6, j) for j in range(8, 13)] + [(j, 13) for j in range(7, 13)]
    blocked = inspect(levels, edges, exposure=True)
    assert len(blocked["failures"]) == 1 and blocked["failures"][0]["failure"] == "cut"
    assert blocked["failures"][0]["excess_supply"] == 1
    return dict(
        scope="Finite local tests only. No power-limit estimate or novelty claim.",
        criterion="Downward cover flow with inflow minus outflow equal to rank(a)+rank(b)-2rank(x).",
        counts="Intervals include singletons. Principal counts the whole interval once. Lower and upper count orders passing the respective principal families.",
        task_scope="All naturally labelled orders on 1 through 6 tasks. Each label respects predecessors. State labels are bit masks of ideals. Counts include isomorphic copies.",
        tasks=tasks,
        task_examples={name: dict(predecessor_masks=mask, **states(mask,True))
                       for name, mask in {"independent":(0,0,0),"chain_and_point":(0,1,0),
                                          "merge":(0,0,3),"split":(0,1,1)}.items()},
        graded_scope="All bounded graded diagrams on 2 through 9 vertices with consecutive labels by rank. Includes all labelings within each rank, without quotient by isomorphism.",
        graded=graded,
        one_sided_examples=examples,
        search_scope="Isomorphism is rank-preserving, without identifying duals. Each orbit count checked using automorphisms. Search only for r2 pass and r3_plus failure. Height below five cannot separate. Whole or principal demand imbalance rules out r2. Exhaustive after these exclusions. Counts are rank-labelled.",
        separation_search=separation_search(),
        separation=dict(source="../Separation.md",vertices=labels,ranks=layers,
                        upper_covers=nexts,**sep),
        balanced_obstruction=dict(ranks=levels,upward_edges=edges,**blocked),
        validation="Every feasible flow checked vertex by vertex. Every failed balanced flow checked by a lower-set cut. Weak flags of lengths two and three directly enumerated for the listed individual examples.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all validation checks are active.")
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("Usage: python -B check-criterion.py [--check]")
    result = main()
    body = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    path = Path(__file__).with_name("criterion-cases.json")
    if sys.argv[1:]:
        assert body == path.read_bytes(), "Receipt differs from independent recomputation"
    else:
        path.write_bytes(body)
    print("Verified", sum(x["orders"] for x in result["tasks"]), "task orders and",
          sum(x["orders"] for x in result["graded"]), "bounded graded diagrams.")

