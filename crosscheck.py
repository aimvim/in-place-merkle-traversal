"""Independent functional checks. Standard Python 3.10+, no external packages.

A full tree and an expanded calendar serve only as test oracles. Labels are
public toy digests with domain separation by address. No secret, signature or
property of the digest is involved. The Lean theorem concerns the abstract
node machine, not Python allocations or this particular implementation.
"""
from hashlib import sha256
from pathlib import Path
from struct import pack
import csv
import sys


def leaf(i):
    return sha256(b'L' + pack('>Q', i)).digest()


def pair(a, j, left, right):
    return sha256(b'P' + pack('>QI', a, j) + left + right).digest()


def full_tree(h):
    """Bottom up reference, independent of the incremental computation."""
    rows = [[leaf(i) for i in range(1 << h)]]
    for d in range(h):
        row = rows[-1]
        rows.append([pair(i << d, d, row[i], row[i + 1])
                     for i in range(0, len(row), 2)])
    return rows


def table(h, k):
    """Materialize the calendar by recursively removing the LAST w ticks
    of every aligned w-block interval. No binary scan or bypass formula.
    """
    m, blocks = h - 1 - k, 1 << (h - k)
    live = [[(r << k) + q + 1 for q in range(m)] for r in range(blocks)]
    result = {}
    for lane in range(m):
        w = 2 << lane
        merged = []
        for a, b in zip(live[::2], live[1::2]):
            slots = a + b
            assert len(slots) == (m - lane) * w
            for p, n in enumerate(slots[-w:]):
                assert n not in result
                result[n] = lane, p
            merged.append(slots[:-w])
        live = merged
    assert len(result) == m * blocks
    return result


class Trial:
    def __init__(self, h, k, rows, mode):
        self.h, self.k, self.mode = h, k, mode
        self.m, self.n = h - k - 1, 1 << h
        self.b = k - 1
        self.w = 1 << k
        self.rows = rows
        self.jobs = table(h, k)
        self.a = [None] * h
        self.bank = [None] * self.m
        self.l = self.f = 0
        self.tot_l = self.tot_f = self.max_l = self.max_f = 0
        self.low(0, h)
        if mode == "resident":
            self.bank[:] = [self.eval(0)] * self.m
        elif mode in ("stream","packed") and self.m == 1:
            self.bank[0] = self.root(3 * self.w, k)
        self.check(0)
        if mode == "stream":
            self.post(0)

    def eval(self, i):
        assert 0 <= i < self.n
        self.l += 1
        return leaf(i)

    def join(self, a, j, left, right):
        assert 0 <= a and a + (2 << j) <= self.n and a % (2 << j) == 0
        assert left is not None and right is not None
        self.f += 1
        return pair(a, j, left, right)

    def root(self, a, d):
        if d == 0:
            return self.eval(a)
        r = d - 1
        left = self.root(a, r)
        right = self.root(a + (1 << r), r)
        return self.join(a, r, left, right)

    def low(self, n, d):
        for j in reversed(range(d)):
            start = n - (n % (2 << j))
            if not (n & (1 << j)):
                start += 1 << j
            self.a[j] = self.root(start, j)

    def fold(self, n, first, t, acc):
        for j in range(first, t):
            acc = self.join(n - (2 << j), j, self.a[j], acc)
        return acc

    def push(self, n):
        if n not in self.jobs:
            return
        i, p = self.jobs[n]
        j = self.k + i
        end = (n // (2 << j) + 1) * (2 << j)
        start = end + (1 << j) if end < self.n else 0
        acc = self.root(start + (p << self.b), self.b)
        u = 0
        while p & (1 << u):
            a = start + ((p + 1 - (2 << u)) << self.b)
            acc = self.join(a, self.b + u, self.bank[u], acc)
            u += 1
        self.bank[min(i, u)] = acc

    def check(self, n):
        # Check all path elements, then independently use the path to
        # reconstruct the reference root. Exclude verification from costs.
        value = leaf(n)
        for j, s in enumerate(self.a):
            assert s == self.rows[j][(n >> j) ^ 1], (n, j, self.mode)
            left, right = (s, value) if (n >> j) & 1 else (value, s)
            value = pair((n >> (j + 1)) << (j + 1), j, left, right)
        assert value == self.rows[-1][0]

    def post(self, n):
        """Postprocess after output. Poison every discarded slot."""
        nxt = n + 1
        b, k = self.b, self.k
        if self.m <= 1:
            discard = k
            if nxt < self.n and nxt % self.w == 0:
                t = (nxt & -nxt).bit_length() - 1
                self.a[t] = self.fold(nxt, 0, t, self.eval(n))
                if t > k:
                    assert self.m == 1 and t == k + 1
                    self.a[k] = self.bank[0]
        else:
            discard = b
            if nxt % (1 << b) == 0:
                e = b if nxt % self.w else k
                self.a[b] = self.fold(nxt, 0, e, self.eval(n))
        self.a[:discard] = [None] * discard
        assert self.h - discard + self.m == 2 * self.m + (1 if self.m <= 1 else 2)

    def update(self, n):
        k, m, b = self.k, self.m, self.b
        t = (n & -n).bit_length() - 1
        self.l = self.f = 0
        if self.mode == 'strict':
            self.a[t] = self.fold(n, 0, t, self.eval(n - 1))
            self.low(n, t)
            assert (self.l, self.f) == (1 << t, (1 << t) - 1)
        elif self.mode == 'packed':
            if m >= 2 and n in self.jobs:
                self.push(n)
                self.low(n, k)
            else:
                self.a[t] = self.fold(n, 0, t, self.eval(n - 1))
                for j in range(k, t):
                    self.a[j] = self.bank[j - k]
                self.low(n, min(t, k))
        elif self.mode == 'stream' and m <= 1:
            self.low(n, k)
        else:
            d = b if n % self.w else k
            if self.mode == 'resident' and t >= d:
                self.a[t] = self.fold(n, 0, t, self.eval(n - 1))
            if self.mode == 'stream' and t >= k:
                self.a[t] = self.fold(n, k, t, self.a[b])
            for j in range(k, t):
                self.a[j] = self.bank[j - k]
            self.push(n)
            self.low(n, d)
        self.check(n)
        if self.mode == 'stream':
            self.post(n)
        if self.mode == 'packed':
            assert self.l <= (self.w if m <= 1 else self.w + self.w//2 - 1)
        elif self.mode != 'strict':
            assert self.l <= self.w and self.f <= self.w - 1 + m
        self.tot_l += self.l
        self.tot_f += self.f
        self.max_l = max(self.max_l, self.l)
        self.max_f = max(self.max_f, self.f)

    def run(self):
        for n in range(1, self.n):
            self.update(n)
        if self.mode == "strict":
            assert self.tot_l == self.h * (self.n // 2)
            assert self.tot_f == self.tot_l - self.n + 1
        elif self.mode == "packed":
            k, w, m = self.k, self.w, self.m
            assert self.max_l == (w if m <= 1 else w + w//2 - 1)
            assert self.max_f == w-1+m + (0 if m <= 1 else max(0, w//2-1-k))
        elif self.mode == "resident":
            w, n, k, m = self.w, self.n, self.k, self.m
            r = n // w
            assert self.tot_l == (w - 1 + m) * (n // 2) + 2*r - w
            assert self.tot_f == self.tot_l - n*(k-1) + 2*r*(k-2) + 1-m
            assert (self.max_l, self.max_f) == (w, w - 1 + m)
        return self.max_l, self.max_f, self.tot_l, self.tot_f


def main():
    if not __debug__:
        raise RuntimeError("These checks require assertions. Do not use python -O.")
    expected = {}
    for mode, name in [('resident','complete.csv'), ('packed','packed.csv')]:
        cfile = Path(__file__).with_name(name)
        if cfile.exists():
            with cfile.open(encoding="utf-8-sig", newline="") as file:
                for row in csv.DictReader(file):
                    expected[mode, int(row['H']), int(row['k'])] = tuple(
                        int(row[s]) for s in ('max_leaves', 'max_merges', 'total_leaves', 'total_merges'))
    report = csv.writer(sys.stdout, lineterminator='\n')
    report.writerow(('H', 'k', 'mode', 'checks_including_zero', 'max_L', 'max_F', 'total_L', 'total_F'))
    for h in range(1, 11):
        rows = full_tree(h)
        for mode in ['strict', 'resident', 'stream', 'packed']:
            for k in [h - 1] if mode == 'strict' else range(1, h):
                if h - 1 - k >= (1 << k):
                    continue
                trial = Trial(h, k, rows, mode)
                result = trial.run()
                if mode in ('resident', 'packed') and expected:
                    assert expected[mode, h, k] == result
                report.writerow((h, k, mode, 1 << h, *result))


if __name__ == '__main__':
    main()

