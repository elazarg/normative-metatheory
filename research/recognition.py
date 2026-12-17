"""Finite decision procedure for the duty model in recognition.md.

A Table has one root per founding basis, indexed by its bit mask (0 is
the permanent token alone). Outputs are bit masks of duties. step[q][e]
is the successor after *attempting* e. No third-party packages required.
"""

from collections import deque
from dataclasses import dataclass
from functools import reduce
from operator import and_, or_


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


@dataclass(frozen=True)
class Table:
    roots: tuple[int, ...]
    output: tuple[int, ...]
    step: tuple[tuple[int, ...], ...]

    def __post_init__(self):
        n = len(self.roots)
        states = range(len(self.output))
        if not n or n & (n - 1) or not states or len(self.step) != len(states):
            raise ValueError("Need 2^k roots and a nonempty state table")
        if any(q not in states for q in self.roots) or any(y < 0 for y in self.output):
            raise ValueError("Invalid root or duty mask")
        for row in self.step:
            if len(row) != len(self.step[0]) or any(q not in states for q in row):
                raise ValueError("Need one successor per event")

    @property
    def events(self):
        return range(len(self.step[0]))

    def residuals(self):
        """Discard the unreachable part and identify equal continuations."""
        reachable = set(self.roots)
        todo = list(reachable)
        while todo:
            for t in self.step[todo.pop()]:
                if t not in reachable:
                    reachable.add(t)
                    todo.append(t)
        color = dict.fromkeys(reachable, 0)
        while True:
            classes = {}
            new = {}
            for q in sorted(reachable):
                signature = (self.output[q], tuple(color[t] for t in self.step[q]))
                new[q] = classes.setdefault(signature, len(classes))
            if new == color:
                return Table(tuple(color[q] for q in self.roots),
                             tuple(y for y, _ in classes), tuple(row for _, row in classes))
            color = new


# A duty token is a single bit. A silent token is a pair (founder, state).
Row = tuple[int, ...]  # inactive nonempty bases have state -1
Token = int | tuple[int, tuple[int, ...]]


@dataclass
class Charter:
    permanent: Token
    founders: dict[int, Token]
    rules: dict[tuple[Token, int], tuple[bool, frozenset[Token]]]

    def stock(self, basis):
        return frozenset([self.permanent, *(self.founders[p] for p in bits(basis))])

    def attempt(self, stock, event):
        """If a single grant fires, transmit every token. Duties here are terminal."""
        rules = [self.rules[t, event] for t in stock if not isinstance(t, int)]
        if any(grant for grant, _ in rules):
            return True, frozenset().union(*(children for _, children in rules))
        return False, stock

    def verifies(self, table, *, require_all=False):
        """Explore the full product of generated stocks and input states."""
        todo = [(self.stock(b), q) for b, q in enumerate(table.roots)]
        seen = set()
        while todo:
            stock, q = todo.pop()
            if (stock, q) in seen:
                continue
            seen.add((stock, q))
            if sum(t for t in stock if isinstance(t, int)) != table.output[q]:
                return False
            for e in table.events:
                counts, after = self.attempt(stock, e)
                if require_all and not counts:
                    return False
                todo.append((after, table.step[q][e]))
        return True


def advance(row, action):
    return tuple(action[q] if q >= 0 else -1 for q in row)


def permanent_actions(table, letters, require_all):
    """Least submonoid closed under extensions changing the permanent residual."""
    root = table.roots[0]
    known = set()
    todo = {tuple(range(len(table.step)))}
    while todo:
        h = todo.pop()
        known.add(h)
        for a in letters:
            if require_all or a[h[root]] != h[root]:
                todo.add(advance(h, a))
        for k in known:
            todo.add(advance(h, k))
            todo.add(advance(k, h))
        todo.difference_update(known)
    return known


def contributions(table: Table, row: Row):
    """Largest safe duty mask for each founder on the active bases."""
    result = {}
    # With 2^k - 1 nonempty bases, the row length is also the full mask.
    for p in bits(len(row)):
        masks = [table.output[q] for b, q in enumerate(row, 1) if b & p and q >= 0]
        result[p] = reduce(and_, masks) if masks else 0
    for b, q in enumerate(row, 1):
        if q >= 0 and reduce(or_, (result[p] for p in bits(b)), 0) != table.output[q]:
            return None
    return result


def choices(row: Row, action):
    # Prefer to count everywhere. A basis dropped here must see a self-loop.
    for mask in range(len(row), -1, -1):
        if all(q < 0 or b & mask or action[q] == q for b, q in enumerate(row, 1)):
            yield mask, tuple(action[q] if q >= 0 and b & mask else -1
                              for b, q in enumerate(row, 1))


def strategy(table, letters, permanent):
    """Generate only rows reachable under candidate choices and forced actions."""
    todo = deque([table.roots[1:]])
    graph = {}
    outputs = {}
    while todo:
        r = todo.popleft()
        if r in graph:
            continue
        outputs[r] = contributions(table, r)
        successors = [{m: s for m, s in choices(r, a)} for a in letters]
        forced = {advance(r, h) for h in permanent}
        graph[r] = (successors, forced)
        if outputs[r] is not None:
            todo.extend(forced)
            for options in successors:
                todo.extend(options.values())

    viable = {r for r in graph if outputs[r] is not None}
    while True:
        keep = {r for r in viable if graph[r][1] <= viable and
                all(any(t in viable for t in options.values()) for options in graph[r][0])}
        if keep == viable:
            break
        viable = keep
    if table.roots[1:] not in viable:
        return None
    return {r: (outputs[r], [next((mask, t) for mask, t in options.items() if t in viable)
                             for options in graph[r][0]]) for r in viable}


def synthesize(data: Table, *, require_all=False) -> Charter | None:
    """Construct a common charter or return None when no charter exists."""
    table = data.residuals()
    if any(table.output[q] for q in table.roots):
        return None
    letters = tuple(zip(*table.step))
    permanent = permanent_actions(table, letters, require_all)
    root = table.roots[0]
    for h in permanent:
        if any(table.output[h[root]] & ~table.output[q] for q in h):
            return None
    policy = strategy(table, letters, permanent)
    if policy is None:
        return None

    start = table.roots[1:]
    g = (0, tuple(range(len(table.step))))
    founders = {p: (p, start) for p in bits(len(start))}
    rules = {}
    for h in permanent:
        for e, a in enumerate(letters):
            k = advance(h, a)
            children = {g} if (0, h) == g else set()
            if k in permanent:
                children.add((0, k))
                children.update(bits(table.output[k[root]]))
            rules[(0, h), e] = (k in permanent, frozenset(children))
    for p in founders:
        for r, (_, options) in policy.items():
            for e, (mask, t) in enumerate(options):
                children = frozenset([(p, t), *bits(policy[t][0][p])])
                rules[(p, r), e] = (bool(mask & p), children)
    return Charter(g, founders, rules)
