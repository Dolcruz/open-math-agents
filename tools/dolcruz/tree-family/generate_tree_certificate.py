#!/usr/bin/env python3
"""Replay exact tree certificates for A179771 and A179831.

The literal integer/Word stack implementation and the structural tree
implementation are compared independently. Published OEIS values are validation
inputs only. The emitted Lean equality uses decide +kernel; the infinite tail
requires the separately proved symbolic four-step invariant.

Standard library only. This generator performs no network operations.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys

sys.setrecursionlimit(20000)
L = None
def N(a, b):
    return (a, b)
def sz(t):
    return 0 if t is None else 1 + sz(t[0]) + sz(t[1])
def mir(t):
    return L if t is None else N(mir(t[1]), mir(t[0]))
def psi(a, b):
    if a is None:
        return (L, L) if b is None else (L, N(*psi(*b)))
    if a[0] is None:
        return (N(*psi(a[1], b)), L)
    return (N(*psi(*a[0])), N(*psi(a[1], b)))
def phi(t):
    if t is None:
        return N(L, L)
    a, q = t
    return N(phi(q), L) if a is None else N(N(*psi(*a)), phi(q))
def rr(t):
    return mir(phi(t))
def enc(t, acc=1):
    return 2*acc if t is None else enc(t[1], enc(t[0], 2*acc+1))

@dataclass(frozen=True)
class Word:
    bits: int
    width: int

LEAF = Word(0, 1)
def fork(left, right):
    return Word((1 << (left.width+right.width))
                + (left.bits << right.width) + right.bits,
                1+left.width+right.width)

def row_step_literal(value):
    """Literal Word/stack translation: does not call any structural tree code."""
    n, stack = value//2, [fork(LEAF, LEAF)]
    while n > 2:
        digit = n % 4
        if digit == 0:
            stack.insert(0, fork(LEAF, LEAF))
        elif digit == 1 and stack:
            stack[0] = fork(LEAF, stack[0])
        elif digit == 2 and stack:
            stack[0] = fork(stack[0], LEAF)
        elif digit == 3 and len(stack) >= 2:
            stack[:2] = [fork(stack[0], stack[1])]
        n //= 4
    remapped = (stack[0] if stack else LEAF).bits//2
    stack = [LEAF]
    while remapped:
        digit = remapped & 1
        if digit == 0:
            stack.insert(0, LEAF)
        elif len(stack) >= 2:
            stack[:2] = [fork(stack[1], stack[0])]
        remapped >>= 1
    reflected = (stack[0] if stack else LEAF).bits//2
    return 2*((1 << reflected.bit_length()) + reflected)

def T1(a, b, c, d):
    return N(N(L, N(N(L,L), N(N(N(a,b),N(L,L)),N(L,L)))),
             N(L, N(N(N(N(L,L),N(N(L,L),L)),N(c,d)),L)))

def T2(a, b, c, d):
    return N(N(N(L,L), N(N(N(a,b),N(N(L,N(L,L)),L)),L)),
             N(N(L,N(N(N(L,N(N(L,L),L)),N(c,d)),L)),L))

def match(pattern, tree, env=None):
    if env is None:
        env = {}
    if isinstance(pattern, str):
        if pattern in env and env[pattern] != tree:
            return None
        env[pattern] = tree
        return env
    if pattern is None:
        return env if tree is None else None
    if tree is None:
        return None
    env = match(pattern[0], tree[0], env)
    return None if env is None else match(pattern[1], tree[1], env)

@dataclass(frozen=True)
class Config:
    target: str
    seed: int
    stride: int
    row_offset: int
    bit_offset: int
    prefix_length: int
    expected_zeros: int
    last_zero: int
    anchor_step: int
    anchor_tree: object
    invariant_name: str
    invariant_step: int
    invariant_index: int
    size_difference: int
    size_offset: int

CONFIGS = {
    "A179771": Config("A179771",42,4,-1,1,166,107,166,1,
                     N(N(N(L,L),L),L),"T1",670,168,2,9),
    "A179831": Config("A179831",56,4,0,5,164,119,164,0,
                     N(N(L,L),L),"T2",660,165,1,8),
}

def check_equal(name, actual, expected):
    actual, expected = list(actual), list(expected)
    if actual != expected:
        bad = next((i for i,(a,b) in enumerate(zip(actual,expected),1)
                    if a != b), min(len(actual),len(expected))+1)
        raise AssertionError(f"{name}: first mismatch at index {bad}")
    return {"check":name, "terms":len(expected), "passed":True}

def lean_prefix(cfg, values):
    groups = [", ".join("true" if x else "false" for x in values[i:i+14])
              for i in range(0,len(values),14)]
    out = "/- Generated finite certificate; requires the universal tree core. -/\n"
    out += f"def OMA.prefix_{cfg.target.lower()} : List Bool := [\n  "
    out += ",\n  ".join(groups)+"]\n\n"
    if cfg.target == "A179831":
        out += ("set_option maxRecDepth 32000 in\n"
                "set_option maxHeartbeats 2000000 in\n"
                "theorem OMA.prefix_a179831_checked :\n"
                "    OMA.chk OMA.prefix_a179831 (OMA.rrF^[4] OMA.seed56) 1 = true := by\n"
                "  decide +kernel\n")
    return out

def audit(cfg, source, out_dir):
    end_step = max(724, cfg.stride*len(source[cfg.target])+cfg.row_offset,
                   cfg.anchor_step+cfg.invariant_step+80)
    rows = [cfg.seed]
    for _ in range(end_step):
        rows.append(row_step_literal(rows[-1]))
    values = [(rows[cfg.stride*n+cfg.row_offset] >>
               (cfg.stride*n+cfg.bit_offset)) & 1
              for n in range(1,181)]
    published = source[cfg.target]
    checks = [check_equal(cfg.target+" published entry bits",
                          values[:len(published)],published)]
    if cfg.target == "A179831":
        checks.append(check_equal("A179757 published rows",
                      rows[:len(source["A179757"])],map(int,source["A179757"])))
        checks.append(check_equal("A179830 published column",
                      [(rows[n-1]>>(n+4))&1 for n in range(1,len(source["A179830"])+1)],
                      source["A179830"]))
        flat = [int(b) for r in rows for b in bin(r)[2:]]
        for n in range(1,len(source["A179830"])+1):
            pos = (n+2)**2-8
            prior_width = n*n+3*n-4
            assert pos-prior_width == n
            assert rows[n-1].bit_length() == 2*n+4
            assert ((rows[n-1]>>(n+4))&1) == flat[pos-1]
        checks.append({"check":"flattened index to row/bit transport",
                       "terms":len(source["A179830"]),"passed":True})
    tree = cfg.anchor_tree
    invariant = None
    pattern = (T1 if cfg.invariant_name=="T1" else T2)("a","b","c","d")
    for k in range(end_step-cfg.anchor_step+1):
        assert enc(tree) == rows[k+cfg.anchor_step], (cfg.target,k,"tree/stack mismatch")
        if k == cfg.invariant_step:
            found = match(pattern,tree)
            assert found is not None, "invariant shape mismatch"
            x = sz(found["a"])+sz(found["b"])
            p = sz(found["c"])+sz(found["d"])
            assert x == p+cfg.size_difference
            assert p+cfg.size_offset == 2*cfg.invariant_index
            invariant = {
                "name":cfg.invariant_name, "iterate_from_anchor":k,
                "absolute_row_step":k+cfg.anchor_step,
                "index":cfg.invariant_index,
                "subtree_size_sums":{"x1+x2":x,"P1+P2":p},
                "size_difference":cfg.size_difference,"size_offset":cfg.size_offset,
                "shape_and_size_constraints_passed":True,
            }
        tree = rr(tree)
    checks.append({"check":"independent literal stack versus structural tree",
                   "rows":end_step-cfg.anchor_step+1,"passed":True})
    prefix = values[:cfg.prefix_length]
    zeros = [i+1 for i,v in enumerate(prefix) if v==0]
    assert len(zeros)==cfg.expected_zeros and zeros[-1]==cfg.last_zero
    result = {
        "schema":1,"target":cfg.target,
        "parameters":{"seed_row":cfg.seed,"stride":cfg.stride,
                      "row_step_offset":cfg.row_offset,"bit_index_offset":cfg.bit_offset,
                      "first_entry_index":1,"prefix_length":cfg.prefix_length,
                      "tree_anchor_step":cfg.anchor_step},
        "entry_formula":f"testBit(rowStep^[{cfg.stride}*n{cfg.row_offset:+d}] {cfg.seed})"
                        f"({cfg.stride}*n{cfg.bit_offset:+d})",
        "published_checks":checks,"finite_prefix":prefix,
        "zero_positions_in_prefix":zeros,"zero_count":len(zeros),
        "last_zero_in_prefix":zeros[-1],"invariant_base":invariant,
        "limits":"Replay is evidence, not a Lean proof. The infinite tail requires "
                 "the generic four-step invariant and the kernel base equality.",
    }
    (out_dir/(cfg.target+".prefix.lean")).write_text(lean_prefix(cfg,prefix))
    (out_dir/(cfg.target+".audit.json")).write_text(json.dumps(result,indent=2)+"\n")
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target",choices=["all",*CONFIGS],default="all")
    parser.add_argument("--source",type=Path,
                        default=Path(__file__).with_name("source-data.json"))
    parser.add_argument("--output",type=Path,default=Path("generated-tree-certificates"))
    args=parser.parse_args()
    source=json.loads(args.source.read_text())
    args.output.mkdir(parents=True,exist_ok=True)
    for name,cfg in CONFIGS.items():
        if args.target in ("all",name):
            result=audit(cfg,source,args.output)
            print(name,"zeros",result["zero_count"],"last",result["last_zero_in_prefix"],
                  "base",result["invariant_base"]["absolute_row_step"])
    (args.output/"generator-sha256.txt").write_text(
        hashlib.sha256(Path(__file__).read_bytes()).hexdigest()+"\n")

if __name__=="__main__":
    main()
