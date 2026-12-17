"""Exhaust the small designs in observations.md, using only the standard library."""

from collections import Counter
from functools import cache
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


def recover(i, releases, total, ask):
    """Recover multiplicities one coordinate at a time, releases first.

    Low bits mark releases a unit survives. High bits mark items that
    do not support it. Only occupied prefixes need to be split.
    """
    full = (1 << i) - 1
    mask = (1 << releases) - 1
    prefixes = {0: total} if total else {}
    for pos in range(releases + i):
        ones = {}
        for p in sorted(prefixes, reverse=True):
            query = p | (1 << pos)
            b, w = query >> releases, query & mask
            if not b:
                count = ask(full, w)
            elif b == full:
                # No unit lacks every supporting item.
                count = 0
            else:
                baseline = sum(n for q, n in prefixes.items() if q & w == w)
                count = baseline - ask(b, w)
            # Every strict superset comes earlier in decreasing mask order.
            ones[p] = count - sum(n for q, n in ones.items() if q & p == p)
        children = {}
        for p, n in prefixes.items():
            if ones[p]:
                children[p | (1 << pos)] = ones[p]
            if n > ones[p]:
                children[p] = n - ones[p]
        prefixes = children
    return {(full ^ (p >> releases), mask ^ (p & mask)): n for p, n in prefixes.items()}


def can_identify(i, releases, total, depth):
    """Independent search over every allowed question at every node."""
    full = (1 << i) - 1
    types = list(product(range(1, full + 1), range(1 << releases)))
    accounts = list(combinations_with_replacement(types, total))
    # Each bit identifies an account. For every question group by answer.
    questions = []
    for b, w in types:
        if (b, w) == (full, 0):
            continue
        groups = [0] * (total + 1)
        for j, account in enumerate(accounts):
            answer = sum(bool(g & b) and not (l & w) for g, l in account)
            groups[answer] |= 1 << j
        questions.append(groups)

    @cache
    def possible(remaining, k):
        size = remaining.bit_count()
        if size <= 1:
            return True
        if size > (total + 1) ** k:
            return False
        limit = min(size - 1, (total + 1) ** (k - 1))
        candidates = []
        for groups in questions:
            parts = [g & remaining for g in groups if g & remaining]
            parts.sort(key=int.bit_count, reverse=True)
            if parts[0].bit_count() <= limit:
                candidates.append(parts)
        # Try balanced questions first and check their hardest branches first.
        candidates.sort(key=lambda parts: parts[0].bit_count())
        return any(all(possible(part, k - 1) for part in parts) for parts in candidates)

    return possible((1 << len(accounts)) - 1, depth)


class ObservationTests(TestCase):
    def test_minimum(self):
        for i, releases, bound in [(1, 3, 3), (2, 2, 3), (3, 0, 4), (3, 1, 2), (3, 2, 2)]:
            for total in range(bound + 1):
                with self.subTest(items=i, releases=releases, total=total):
                    differences = minimal_differences(i, releases, total)
                    self.assertEqual(minima(differences), {frozenset(design(i, releases, total))})

    def test_adaptive(self):
        for i, r, m in [(1, 2, 0), (1, 3, 4), (2, 0, 3), (2, 2, 4), (3, 2, 2)]:
            full = (1 << i) - 1
            types = product(range(1, full + 1), range(1 << r))
            bound = sum(min(1 << p, m) for p in range(i + r - 1))
            bound += min(((1 << (i - 1)) - 1) << r, m)
            for account in combinations_with_replacement(types, m):
                tests = []

                def ask(b, w):
                    tests.append((b, w))
                    return sum(bool(g & b) and not (l & w) for g, l in account)

                self.assertEqual(recover(i, r, m, ask), Counter(account))
                self.assertLessEqual(len(tests), bound)
                self.assertNotIn((full, 0), tests)

    def test_adaptive_minimum(self):
        self.assertFalse(can_identify(3, 2, 2, 8))
        self.assertTrue(can_identify(3, 2, 2, 9))

    def test_parity_account(self):
        """One account forces every informative question on its own path."""
        for i, r in [(1, 3), (3, 0), (3, 2)]:
            full, mask = (1 << i) - 1, (1 << r) - 1
            types = list(product(range(1, full + 1), range(mask + 1)))
            even = {(g, l) for g, l in types if (g.bit_count() + l.bit_count()) % 2 == 0}
            self.assertEqual(len(even), len(types) // 2)
            for b, w in types:
                if (b, w) == (full, 0):
                    continue
                # Flip parity on the support of the isolating difference.
                support = {(g, l) for g, l in types if g | b == full and l | w == mask}
                other = even ^ support
                self.assertEqual(len(other), len(even))
                for a, v in types:
                    hits = {(g, l) for g, l in types if g & a and not (l & v)}
                    self.assertEqual(len(other & hits) != len(even & hits), (a, v) == (b, w))


if __name__ == "__main__":
    main()
