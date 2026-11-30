"""Reproduce the finite ternary phase-scrubbing example with Python 3."""

from collections import Counter
from itertools import product


def interval_rows(length):
    for middle in range(length):
        for step in range(1, min(middle, length - 1 - middle) + 1):
            yield middle - step, middle, middle + step


def curvature(values, row):
    left, middle, right = row
    return values[left] + values[right] - 2 * values[middle]


def tagged_input(m, offset=0):
    source = [i * (i - 1) // 2 for i in range(m)]
    source_rows = list(interval_rows(m))
    assert all(curvature(source, row) != 0 for row in source_rows)
    units = [row for row in source_rows if curvature(source, row) == 1]
    assert len(units) == m - 2
    sheared = [value + (4 * m * m) * i for i, value in enumerate(source)]
    band = 9 * m + offset
    core = {
        role * band + 9 * i: 60 * (value - int(role == 2))
        + 6 * role + int(role == 2)
        for role in range(3)
        for i, value in enumerate(sheared)
    }
    wanted = set()
    for x, y, z in units:
        for a, b in ((x, z), (z, x)):
            wanted.add((9 * a, band + 9 * y, 2 * band + 9 * b))
    assert len(wanted) == 2 * len(units)
    return core, wanted


def balanced_residues(n, core):
    residues = [None] * n
    for i, value in core.items():
        residues[i] = value % 3
    for group in range(3):
        indices = list(range(group, n, 3))
        free = [i for i in indices if residues[i] is None]
        counts = Counter(residues[i] for i in indices if residues[i] is not None)
        quota = len(indices) // 3
        assert all(counts[r] <= quota for r in range(3))
        remaining = [r for r in range(3) for _ in range(quota - counts[r])]
        assert len(remaining) == len(free)
        for i, r in zip(free, remaining):
            residues[i] = r
    return residues


def verify_phases(residues):
    n = len(residues)
    for group in range(3):
        assert Counter(residues[group::3]) == {r: n // 9 for r in range(3)}
    for a, b, c in product(range(3), repeat=3):
        count = sum(r == (a * i * i + b * i + c) % 3
                    for i, r in enumerate(residues))
        assert count == n // 3


def integer_extension(core, residues):
    # The new height exceeds three times every earlier absolute height.
    # Whichever role it occupies in a completed triple, the absolute
    # curvature exceeds one. Choosing its prescribed residue costs at most 2.
    values = [None] * len(residues)
    for i, height in core.items():
        assert height % 3 == residues[i]
        values[i] = height
    largest = max(map(abs, core.values()))
    for i, value in enumerate(values):
        if value is None:
            lower = 3 * largest + 3
            values[i] = lower + (residues[i] - lower) % 3
            largest = values[i]
    return values


def check_extension(core, residues, rows, wanted):
    verify_phases(residues)
    values = integer_extension(core, residues)
    actual = Counter()
    units = set()
    for row in rows:
        delta = curvature(values, row)
        assert delta != 0
        if delta == 1:
            units.add(row)
        elif (row[1] - row[0]) % 3:
            actual[delta % 3] += 1
    assert units == wanted
    return [actual[r] for r in range(3)]


def interpolation(residues, rows, target):
    # Each tested row has exactly one free site i=1 (mod 3). Since
    # -2=1 (mod 3), each site contributes a single-column lookup.
    indices = list(range(1, len(residues), 3))
    weights = {i: [0, 0, 0] for i in indices}
    for row in rows:
        i, = [j for j in row if j % 3 == 1]
        other_sum = sum(residues[j] for j in row if j != i)
        weights[i][(target - other_sum) % 3] += 1
    def count(state):
        return sum(weights[i][state[i]] for i in indices)

    shifts = []
    for k in range(3):
        state = residues.copy()
        for i in indices:
            state[i] = (state[i] + k) % 3
        shifts.append((count(state), state))
    assert sum(tally for tally, _ in shifts) == len(rows)
    shifts.sort(key=lambda entry: entry[0])
    low, state = shifts[0]
    high, destination = shifts[-1]
    assert 3 * low <= len(rows) <= 3 * high
    state = state.copy()
    best_error = abs(3 * low - len(rows))
    best = state.copy()
    largest_jump = 0
    tally = low
    for pos, i in enumerate(indices):
        if state[i] == destination[i]:
            continue
        j = next(j for j in indices[pos + 1:] if state[j] == destination[i])
        state[i], state[j] = state[j], state[i]
        updated = count(state)
        largest_jump = max(largest_jump, abs(updated - tally))
        tally = updated
        error = abs(3 * tally - len(rows))
        if error < best_error:
            best_error = error
            best = state.copy()
    assert state == destination
    assert 2 * best_error <= 3 * largest_jump
    return best, low, high, largest_jump


def run(m=8):
    n = 27 * m
    core, wanted = tagged_input(m)
    rows = list(interval_rows(n))
    tested = [row for row in rows if (row[1] - row[0]) % 3]
    assert not wanted.intersection(tested)
    residues = balanced_residues(n, core)
    check_extension(core, residues, rows, wanted)
    print(f"m={m}, full sites={n}, fixed sites={len(core)}, physical rows={len(rows)}")
    print(f"Exactly {len(wanted)} units, two copies of {m-2}; no zero curvatures.")
    print(f"Every index class has {n//9} of each residue; all 27 quadratics agree at {n//3}/{n}.")
    print(f"Tested {len(tested)} genuine nonunit physical rows at spacings not divisible by 3.")
    for target in range(3):
        best, low, high, jump = interpolation(residues, tested, target)
        counts = check_extension(core, best, rows, wanted)
        assert sum(counts) == len(tested)
        assert 2 * abs(3 * counts[target] - len(tested)) <= 3 * jump
        print(f"target={target}, endpoints=({low},{high}), largest swap change={jump}, "
              f"chosen={counts[target]}/{len(tested)}, all residue counts={counts}")
        if m == 8 and target == 0:
            # An exact finite strengthening. Both swaps stay in the free class.
            for i, j in ((1, 130), (133, 169)):
                assert i % 3 == j % 3 == 1 and i not in core and j not in core
                best[i], best[j] = best[j], best[i]
            simultaneous = check_extension(core, best, rows, wanted)
            assert simultaneous == [len(tested) // 3] * 3
            print(f"Two further swaps give one common witness: {simultaneous}.")

    n = 27 * m + 9
    core, wanted = tagged_input(m, offset=1)
    residues = balanced_residues(n, core)
    rows = list(interval_rows(n))
    counts = check_extension(core, residues, rows, wanted)
    assert all((y - x) % 3 == 1 for x, y, z in wanted)
    assert sum(counts) + len(wanted) == sum((y - x) % 3 != 0 for x, y, z in rows)
    print(f"Shifted bands: {n} sites, {len(rows)} physical rows, exactly {len(wanted)} units "
          f"at spacings {sorted({y - x for x, y, z in wanted})}; no zero curvatures.")
    print(f"Every shifted index class has {n//9} of each residue; "
          f"all 27 quadratics agree at {n//3}/{n}.")


if __name__ == "__main__":
    run()
