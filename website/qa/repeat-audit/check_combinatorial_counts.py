"""Independent finite check: literal polygon covariance quotients only."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import hashlib
import json

ROOT = Path(r"C:\Users\Guangyi Zou\Desktop\product RMT")


def pairings(xs):
    if not xs:
        yield ()
        return
    a, *rest = xs
    for i, b in enumerate(rest):
        for ps in pairings(rest[:i] + rest[i + 1 :]):
            yield ((a, b),) + ps


class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]
            a = self.p[a]
        return a

    def union(self, a, b):
        self.p[self.find(a)] = self.find(b)


def count(K, ns):
    edges = []
    by_color = [[] for _ in range(K)]
    for face, n in enumerate(ns):
        start = len(edges)
        word = [(a, False) for a in range(K)] + [(a, True) for a in reversed(range(K))]
        for offset, (a, transposed) in enumerate(word * n):
            e = len(edges)
            s, t = e, start + (offset + 1) % (2 * K * n)
            row, col = (t, s) if transposed else (s, t)
            edges.append((face, row, col))
            by_color[a].append(e)
    result = Counter()
    for color_pairs in product(*(tuple(pairings(es)) for es in by_color)):
        vertices, faces = DSU(len(edges)), DSU(len(ns))
        for a, b in (p for ps in color_pairs for p in ps):
            fa, ra, ca = edges[a]
            fb, rb, cb = edges[b]
            vertices.union(ra, rb)
            vertices.union(ca, cb)
            faces.union(fa, fb)
        if len({faces.find(f) for f in range(len(ns))}) == 1:
            V = len({vertices.find(v) for v in range(len(edges))})
            result[K * sum(ns) - V] += 1
    return result


def one_cycle_formula(K, n):
    if n == 1:
        return 0
    return K * (K + 1) // 2 * sum(comb((K + 1) * n - 1, j) * K ** (n - 2 - j) for j in range(n - 1))


checks = []
for K in range(1, 4):
    for ns in [(1,), (2,), (3,), (1, 1), (1, 2), (1, 1, 1)]:
        counts = count(K, ns)
        expected_tree = comb((K + 1) * ns[0], ns[0]) // (K * ns[0] + 1) if len(ns) == 1 else 0
        expected_cycle = one_cycle_formula(K, ns[0]) if len(ns) == 1 else 0
        if len(ns) == 2:
            a, b = ns
            expected_cycle = Fraction(2 * K * a * b, (K + 1) * (a + b)) * comb((K + 1) * a, a) * comb((K + 1) * b, b)
            assert expected_cycle.denominator == 1
            expected_cycle = expected_cycle.numerator
        assert counts[-1] == expected_tree, (K, ns, counts, expected_tree)
        assert counts[0] == expected_cycle, (K, ns, counts, expected_cycle)
        assert min(counts) >= len(ns) - 2
        checks.append(dict(K=K, powers=ns, connected_counts_by_defect=dict(sorted(counts.items())),
                           expected_tree=expected_tree, expected_cycle=expected_cycle))

out = dict(status="finite-evidence-only", method="Literal trace word, raw row/column endpoint quotient, all equal-color perfect matchings; no Lean count formula called.",
           baseline_sha256=hashlib.sha256((ROOT / "website/scripts/manuscript-baseline.tex").read_bytes()).hexdigest(),
           checks=checks)
target = Path(__file__).with_name("combinatorial-small-cases.json")
target.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
print(json.dumps(dict(status="passed", cases=len(checks), connected_matchings=sum(sum(x['connected_counts_by_defect'].values()) for x in checks), report=str(target))))
