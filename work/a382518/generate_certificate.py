"""Reproduce the finite A382518 certificate using only Python's standard library.

The source rule uses nondegenerate lattice triangles with three distinct
squared edge lengths. Repeated lengths would contradict the source's first
two values. All 50 published terms are checked before emitting the data.

This generator is an exploration/certificate tool, not a substitute for Lean's
kernel check. The full 883-row Lean check was interrupted during an environment
outage; its success must not be inferred from this script.
"""
import json
import math
import sys
from pathlib import Path
sys.set_int_max_str_digits(0)
BOUND = 882
PUBLISHED = [1,1,0,1,2,0,0,1,1,2,0,0,3,0,0,1,3,1,0,2,0,0,0,0,3,
             4,0,0,3,0,0,1,0,4,0,1,3,0,0,2,3,0,0,0,2,0,0,0,1,4]

def enumerate_bins(bound):
    colors = [0] * (bound + 1)
    witnesses = [{} for _ in range(bound + 1)]
    for n in range(1, bound + 1):
        radius = math.isqrt(n)
        lattice = False
        blocked = {}
        for y in range(math.isqrt(n // 2) + 1):
            x = math.isqrt(n - y*y)
            if x*x + y*y != n:
                continue
            lattice = True
            for u in range(x-radius, radius+1):
                for v in range(y-radius, radius+1):
                    p = u*u + v*v
                    q = (u-x)*(u-x) + (v-y)*(v-y)
                    if 0 < p < q < n and x*v != y*u and colors[p] == colors[q]:
                        b = colors[p]
                        if b:
                            blocked.setdefault(b, [u,v,u-x,v-y])
        if lattice:
            b = 1
            while b in blocked:
                b += 1
            colors[n] = b
        witnesses[n] = blocked
    return colors,witnesses

def pack(colors,witnesses):
    rows = words = index = 0
    for n,b in enumerate(colors):
        assert b < 16 and index < 1024
        rows |= (b + (index << 4)) << (14*n)
        for j in range(b):
            coords = witnesses[n][j] if j else [0,0,0,0]
            assert all(-32 <= z < 32 for z in coords)
            word = sum((z+32) << (6*i) for i,z in enumerate(coords))
            words |= word << (24*index)
            index += 1
    return rows,words,index

def independently_check(rows,words,bound):
    color = lambda n: (rows >> (14*n)) % 16
    offset = lambda n: (rows >> (14*n+4)) % 1024
    pairs = rejects = norm_tests = 0
    for n in range(bound+1):
        is_norm = False
        if n:
            for x in range(math.isqrt(n)+1):
                norm_tests += 1
                y = math.isqrt(n-x*x)
                if x*x+y*y == n:
                    is_norm = True
                    break
        b = color(n)
        assert bool(b) == is_norm, ("norm",n)
        if not b:
            continue
        prior = [p for p in range(1,n) if color(p) == b]
        for i,p in enumerate(prior):
            for q in prior[i+1:]:
                pairs += 1
                h = 4*p*q - (p+q-n)**2
                assert not (h > 0 and math.isqrt(h)**2 == h), ("accepted",p,q,n)
        for c in range(1,b):
            rejects += 1
            word = (words >> (24*(offset(n)+c))) % 16777216
            x,y,u,v = [(word >> (6*i)) % 64 - 32 for i in range(4)]
            p,q = x*x+y*y,u*u+v*v
            assert 0 < p < q < n
            assert color(p) == color(q) == c
            assert (x-u)**2+(y-v)**2 == n and x*v-y*u != 0
    return dict(bound=bound,rows=bound+1,coordinateWitnesses=rejects,
                heronPairChecks=pairs,squareRootNormTests=norm_tests)

def lean_data(rows,words):
    return f"""import LatticeCertificate

namespace OMA.LatticeGadget

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Each 14-bit record stores a four-bit color and a ten-bit witness offset. -/
def prefixRowCode : ℕ := {rows}

/-- Each 24-bit record stores four signed coordinates, offset by 32. -/
def prefixWitnessCode : ℕ := {words}

def prefixTable (n : ℕ) : ℕ := (prefixRowCode >>> (14 * n)) % 16

def prefixWitnessOffset (n : ℕ) : ℕ := (prefixRowCode >>> (14 * n + 4)) % 1024

def prefixCoordinate (w i : ℕ) : ℤ := (((w >>> (6 * i)) % 64 : ℕ) : ℤ) - 32

def prefixWitnesses (n b : ℕ) : Point × Point :=
  let w := (prefixWitnessCode >>> (24 * (prefixWitnessOffset n + b))) % 16777216
  ((prefixCoordinate w 0, prefixCoordinate w 1),
   (prefixCoordinate w 2, prefixCoordinate w 3))

end OMA.LatticeGadget
"""

if __name__ == "__main__":
    colors,witnesses = enumerate_bins(BOUND)
    assert colors[1:51] == PUBLISHED
    rows,words,count = pack(colors,witnesses)
    report = independently_check(rows,words,BOUND)
    assert rows % 1000000007 == 452349790
    assert words % 1000000007 == 361193575
    assert count == 990
    assert report["coordinateWitnesses"] == 695
    assert report["heronPairChecks"] == 237590
    assert all(colors[n] != 3 for n in range(0,BOUND+1,2))
    assert [colors[n] for n in (13,36,72,73,85,145)] == [3,1,2,3,3,3]
    Path("LatticePrefixData.lean").write_text(lean_data(rows,words))
    Path("certificate-audit.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report))
