"""Exhaust the small designs in observations.md, using only the standard library."""

from itertools import combinations_with_replacement, product
from unittest import TestCase, main


def design(i, releases, total):
    """Pairs (admitted items, releases exercised), both bit masks."""
    full = (1 << i) - 1
    t = total.bit_length()
    for w in range(1 << releases):
        size = w.bit_count()
        s = t - size
        if s < 0:
            continue
        for b in range(1, full):
            if b.bit_count() <= s:
                yield b, w
        if size and total >= ((1 << min(i, s + 1)) - 1) << (size - 1):
            yield full, w


def minimal_differences(i, releases, total):
    """All inclusion-minimal sets of tests separating a pair of accounts."""
    full = (1 << i) - 1
    pairs = list(product(range(1, full + 1), range(1 << releases)))
    tests = [q for q in pairs if q != (full, 0)]
    effects = [[int(bool(g & b) and not (l & w)) for b, w in tests] for g, l in pairs]
    answers = []
    for account in combinations_with_replacement(effects, total):
        result = tuple(map(sum, zip(*account)))
        answers.append(result)
    # A difference set contains exactly the coordinates that one must hit.
    minimal = set()
    for j, a in enumerate(answers):
        for b in answers[:j]:
            diff = frozenset(q for q, x, y in zip(tests, a, b) if x != y)
            if not any(d <= diff for d in minimal):
                minimal = {d for d in minimal if not diff < d}
                minimal.add(diff)
    return minimal


def minima(constraints):
    """All smallest hitting sets, with a branch on a shortest remaining constraint."""
    if not constraints:
        return {frozenset()}
    candidates = set()
    for q in min(constraints, key=len):
        rest = [c for c in constraints if q not in c]
        for tail in minima(rest):
            candidates.add(tail | {q})
    best = min(map(len, candidates))
    return {s for s in candidates if len(s) == best}


class ObservationTests(TestCase):
    def test_minimum(self):
        for i, releases, bound in [(1, 3, 3), (2, 2, 3), (3, 0, 4), (3, 1, 2), (3, 2, 2)]:
            for total in range(bound + 1):
                with self.subTest(items=i, releases=releases, total=total):
                    differences = minimal_differences(i, releases, total)
                    self.assertEqual(minima(differences), {frozenset(design(i, releases, total))})


if __name__ == "__main__":
    main()
