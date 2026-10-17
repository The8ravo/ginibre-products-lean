"""Independent finite stress check of the manuscript's literal real Wick model.

This uses no project definitions. It enumerates all equal-color pairings,
identifies the row/column endpoints of the corresponding entries, and counts
connected face-pairing graphs by E-V. Finite evidence, not a limiting proof.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import json


def pairings(points):
    if not points:
        yield ()
        return
    x = points[0]
    for j in range(1, len(points)):
        y = points[j]
        for rest in pairings(points[1:j] + points[j + 1:]):
            yield ((x, y),) + rest


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, x, y):
        self.p[self.find(x)] = self.find(y)

    def count(self):
        return len({self.find(x) for x in range(len(self.p))})


def counts(K, powers):
    entries = [[] for _ in range(K)]
    offset = 0
    for face, n in enumerate(powers):
        L = 2 * K * n
        for t in range(n):
            word = [(a, False) for a in range(K)] + [
                (a, True) for a in reversed(range(K))]
            for step, (a, transposed) in enumerate(word):
                x = offset + 2 * K * t + step
                y = offset + ((2 * K * t + step + 1) % L)
                row, col = (y, x) if transposed else (x, y)
                entries[a].append((row, col, face))
        offset += L
    options = [list(pairings(tuple(e))) for e in entries]
    connected = Counter()
    all_counts = Counter()
    for color_pairs in product(*options):
        vertices = UF(offset)
        faces = UF(len(powers))
        for pairs in color_pairs:
            for (r, c, f), (rr, cc, ff) in pairs:
                vertices.union(r, rr)
                vertices.union(c, cc)
                faces.union(f, ff)
        h = K * sum(powers) - vertices.count()
        all_counts[h] += 1
        if faces.count() == 1:
            connected[h] += 1
    return connected, all_counts


def one_cycle(K, n):
    return Fraction(K * (K + 1), 2) * sum(
        K**j * comb((K + 1) * n - 1, n - 2 - j)
        for j in range(max(0, n - 1)))


def two_cycle(K, a, b):
    return (Fraction(2 * K * a * b, (K + 1) * (a + b))
            * comb((K + 1) * a, a) * comb((K + 1) * b, b))


rows = []
for K in (1, 2, 3):
    for powers in ((1,), (2,), (3,), (1, 1), (1, 2), (2, 1), (1, 1, 1)):
        c, a = counts(K, powers)
        if len(powers) == 1:
            n = powers[0]
            assert c[-1] == comb((K + 1) * n, n) // (K * n + 1)
            assert c[0] == one_cycle(K, n)
        if len(powers) == 2:
            assert c[-1] == 0
            assert c[0] == two_cycle(K, *powers)
        if len(powers) == 3:
            assert c[-1] == c[0] == 0
        assert all(h >= len(powers) - 2 for h in c)
        rows.append({"K": K, "powers": powers, "connected_by_defect": dict(c),
                     "all_by_defect": dict(a)})

result = {"status": "passed", "cases": len(rows),
          "scope": "K=1,2,3; seven positive face power patterns with total <=3",
          "limitations": "Independent finite evidence only; no asymptotic or all-defect certification.",
          "rows": rows}
Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({"status": result["status"], "cases": len(rows)}))
