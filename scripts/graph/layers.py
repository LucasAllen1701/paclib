"""Put the declarations of a library in layers, and give each one a place in the drawing.

The layer of a declaration is 0 if it uses nothing else of the library, and otherwise one more than the highest layer that it uses. So an edge
always goes up, and some skip layers.

Many declarations are not linked to any other. They would hide the links if they were among the rest of layer 0, so they have an area of their own
to the right of the layers.
"""
import collections, graphlib

STEP = 7  # how far apart two neighbours of a layer are, sideways
ROWS = 5  # a layer is drawn in at most this many rows, so that neighbours do not touch
ROW = 15  # the height of a row
GAP = 120  # the space between two layers
APART = 7  # the space between two parts of the graph that are not linked
ALONE = 14  # how far apart two neighbours of the area at the side are, sideways
HEAD = 48  # the space above each group there, for its name
LEAST = 600  # the area at the side may be this high, also if the layers are not


def layers(uses):
    """{name: the names it uses} to {name: layer}."""
    out = {}
    for n in graphlib.TopologicalSorter(uses).static_order():  # raises CycleError if two declarations use each other
        out[n] = 1 + max((out[m] for m in uses[n]), default=-1)
    return out


def components(uses):
    """The parts of the graph that are linked, without the declarations that stand alone. The highest part comes first, then the largest."""
    near = collections.defaultdict(set)
    for n, ms in uses.items():
        for m in ms:
            near[n].add(m)
            near[m].add(n)
    seen, out = set(), []
    for n in uses:
        if n in near and n not in seen:
            part, todo = [], [n]
            seen.add(n)
            while todo:
                part.append(todo.pop())
                new = sorted(near[part[-1]] - seen)
                seen.update(new)
                todo += new
            out.append(part)
    return out, near


def spread(want, step):
    """Places at least `step` apart, in the given order, as near to `want` as possible (least squares, by pooling neighbours)."""
    blocks = []
    for i, w in enumerate(want):
        blocks.append([w - i * step, 1])
        while len(blocks) > 1 and blocks[-2][0] > blocks[-1][0]:
            (a, k), (b, l) = blocks[-2:]
            blocks[-2:] = [[(a * k + b * l) / (k + l), k + l]]
    flat = [v for v, k in blocks for _ in range(k)]
    return [v + i * step for i, v in enumerate(flat)]


def place(uses, layer):
    """{name: (x, y)} for the declarations that are linked to another one, y growing downwards, and the bands [(top, bottom)] by layer."""
    parts, near = components(uses)
    parts.sort(key=lambda p: (-max(layer[n] for n in p), -len(p), min(p)))
    x, order, left = {}, collections.defaultdict(list), 0
    for part in parts:
        rows = collections.defaultdict(list)
        for n in sorted(part):
            rows[layer[n]].append(n)
        for ns in rows.values():
            x.update(zip(ns, spread([0] * len(ns), STEP)))
        for sweep in range(24):  # each layer moves towards what it is linked to, first upwards and then downwards
            for l in sorted(rows, reverse=sweep % 2 == 1):
                mean = {n: sum(x[m] for m in near[n]) / len(near[n]) for n in rows[l]}
                rows[l].sort(key=lambda n: (mean[n], n))
                x.update(zip(rows[l], spread([mean[n] for n in rows[l]], STEP)))
        low, high = min(x[n] for n in part), max(x[n] for n in part)
        for n in part:
            x[n] += left - low
        left += high - low + APART
        for l, ns in rows.items():
            order[l] += ns
    y, bands, bottom = {}, [], 0
    for l in range(max(order, default=-1) + 1):
        k = min(ROWS, len(order[l]))
        for i, n in enumerate(order[l]):
            y[n] = bottom - i % k * ROW
        bands.append((bottom - (k - 1) * ROW, bottom))
        bottom -= (k - 1) * ROW + GAP
    return {n: (round(x[n], 1), y[n]) for n in x}, bands


def place_alone(groups, left, top):
    """{name: (x, y)} for the declarations that are not linked to any other, their area (left, top, right, bottom), and [(group, x, y)] with the
    first place of each group.

    `groups` is {group: [name]}. The groups are blocks below each other, all with the same number of columns, just enough for the area to go from
    `top` down to 0."""
    total = sum(map(len, groups.values()))
    if not total:
        return {}, None, []
    for k in range(1, total + 1):
        rows = sum(-(-len(ns) // k) for ns in groups.values())
        if rows * ROW + (len(groups) + 1) * HEAD <= max(-top, LEAST):
            break
    at, y, heads = {}, top + HEAD, []  # the area has a name too
    for g in sorted(groups):
        y += HEAD
        heads.append((g, left, y))
        for i, n in enumerate(groups[g]):
            at[n] = (round(left + i % k * ALONE, 1), y + i // k * ROW)
        y = max(at[n][1] for n in groups[g]) + ROW
    return at, (left, top, max(x for x, _ in at.values()), y - ROW), heads
