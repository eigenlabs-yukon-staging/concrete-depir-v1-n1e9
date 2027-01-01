#!/usr/bin/env python3
"""Certificate for proof.md Lemma 4.4 (servers): at every matrix point the server tables are full stripes only and
the tensor plan has a single root.

Usage (from this folder):  python3 -I -B layout_check.py ../costs.py > layout_check.log

For every matrix point listed in ../costs.py (rect_point with one axis), it evaluates the point with the package's own
code while recording every table tile handed to the striped layout (CleanLayout.add_tile_class), and asserts:
  - every tile length is a multiple of the block width w (so every stripe is a full stripe: each read is a whole block
    addressed by the chunk mask bits, and the layout builds no in-block selection gates, chunk decoders or flags);
  - the tensor plan of the point has exactly one root (each answer column is one XOR chain over the tiles' words at
    that column, so no pair of read words is combined twice);
  - the lane count k is a multiple of w (the reason for the first item: a matrix tile has k * (chunk rows) columns).
Standard library only; deterministic; prints one JSON line per point and a final {"all_pass": ...} line.
"""
import importlib.util
import json
import sys


def load(path):
    spec = importlib.util.spec_from_file_location('pkg_costs', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    m = load(sys.argv[1])
    tiles = []
    original = m.cc.CleanLayout.add_tile_class

    def recording(self, length, *args, **kwargs):
        tiles.append((length, self.block))
        return original(self, length, *args, **kwargs)

    m.cc.CleanLayout.add_tile_class = recording
    all_pass = True
    for pid, name, args, kwargs in m.POINTS:
        if name != 'rect_point' or len(args[0]) != 1:
            continue
        tiles.clear()
        m.rect_point(*args, **kwargs)
        roots = m.tensor_plan(tuple(args[0]), args[1], False)[0]
        lanes = args[3]
        full = all(length % block == 0 for length, block in tiles)
        ok = bool(tiles) and full and len(roots) == 1 and lanes % m.BLOCK == 0
        all_pass = all_pass and ok
        print(json.dumps(dict(id=pid, lanes=lanes, block=m.BLOCK, tiles=len(tiles),
                              partial_stripe_tiles=sum(1 for length, block in tiles if length % block),
                              roots=len(roots), ok=ok)))
    print(json.dumps(dict(all_pass=all_pass)))
    sys.exit(0 if all_pass else 1)


if __name__ == '__main__':
    main()
