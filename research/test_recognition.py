"""Run from the repository root with python3 research/test_recognition.py."""

from collections import Counter
from itertools import product
from random import Random
from unittest import TestCase, main

from recognition import Table, synthesize


def all_count_laws(table):
    """Independent test of left closure and additivity across bases."""
    if any(table.output[q] for q in table.roots):
        return False
    todo = [table.roots]
    seen = set()
    while todo:
        row = todo.pop()
        if row in seen:
            continue
        seen.add(row)
        duty = [table.output[q] for q in row]
        for b, c in product(range(len(row)), repeat=2):
            if duty[b | c] != duty[b] | duty[c]:
                return False
        for e in table.events:
            todo.append(tuple(table.step[q][e] for q in row))
    # Any prefix from the empty basis, then an identical suffix.
    todo = [(table.roots[0], row[0]) for row in seen]
    pairs = set()
    while todo:
        q, r = todo.pop()
        if (q, r) in pairs:
            continue
        pairs.add((q, r))
        if table.output[q] & ~table.output[r]:
            return False
        todo.extend(zip(table.step[q], table.step[r]))
    return True


def from_charter(rules):
    """Independent simulator. Tokens 0,1,2,3 are g, p, q, duty respectively.

    Each event specifies a grant mask and four transmission masks.
    Include all eight stocks containing g, even unreachable ones.
    """
    def successor(state, grants, sends):
        stock = 1 | (state << 1)
        if not stock & grants:
            return state
        after = 0
        for i, mask in enumerate(sends):
            if stock & (1 << i):
                after |= mask
        return after >> 1

    return Table((0, 1, 2, 3), tuple(s >> 2 for s in range(8)),
                 tuple(tuple(successor(s, *rule) for rule in rules) for s in range(8)))


class RecognitionTests(TestCase):
    def classify(self, table):
        result = 0
        for require_all in (False, True):
            charter = synthesize(table, require_all=require_all)
            if charter is not None:
                self.assertTrue(charter.verifies(table, require_all=require_all), table)
                self.assertEqual(result, int(require_all), table)
                result += 1
        self.assertEqual(result == 2, all_count_laws(table), table)
        return result  # 0 impossible, 1 needs rejection, 2 can count everything

    def test_examples(self):
        # Only the pair generates the duty.
        self.assertEqual(self.classify(Table((0, 0, 0, 1), (0, 0, 1),
                                             ((0,), (2,), (2,)))), 1)
        # Even hidden recognition cannot explain toggling from g alone.
        self.assertEqual(self.classify(Table((0,), (0, 1), ((1,), (0,)))), 0)
        # Same first observation, different futures. Both singletons
        # must count a, but the combined basis never acquires the duty.
        self.assertEqual(self.classify(Table((0, 1, 1, 0), (0, 0, 0, 1),
                                             ((0,), (2,), (3,), (3,)))), 0)
        # Equivalent states must be merged before testing changed responses.
        self.assertEqual(self.classify(Table((0, 0, 0, 1), (0, 0, 1, 0),
                                             ((3,), (2,), (2,), (0,)))), 1)
        # Four independent output bits in the separation in recognition.md.
        # Founders a, b and p have masks 1, 2 and 4.
        after = (0, 4, 10, 14, 0, 5, 11, 15)
        steps = tuple((8 + j,) for j in range(8)) * 2
        self.assertEqual(self.classify(Table(tuple(range(8)), (0,) * 8 + after, steps)), 1)
        self.assertEqual(self.classify(Table((0,), (0,), ((),))), 2)
        self.assertEqual(self.classify(Table((0,), (1,), ((),))), 0)

    def test_known_charters(self):
        rng = Random(625)
        for _ in range(1000):
            rules = [(rng.randrange(16), (rng.randrange(16) | 1, rng.randrange(16),
                                          rng.randrange(16), rng.randrange(16)))
                     for _ in range(2)]
            table = from_charter(rules)
            self.assertGreater(self.classify(table), 0, rules)

    def test_three_states(self):
        counts = Counter()
        for flat in product(range(3), repeat=6):
            steps = tuple(zip(flat[::2], flat[1::2]))
            for roots in product(range(2), repeat=4):
                counts[self.classify(Table(roots, (0, 0, 1), steps))] += 1
        self.assertEqual(counts, {0: 8138, 1: 134, 2: 3392})


if __name__ == "__main__":
    main()
