#!/usr/bin/env python3
"""Instantiate the shared prime-divisor balance proof against a reviewed statement.

The mathematical core is proved for every natural number. This generator only
selects the direction of its pair equivalence; it does not generate conjectures
from numerical data. Every emitted file still requires Lean checking against
the exact merged statement before publication.
"""

import argparse
import json
import re
from pathlib import Path


IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def render(spec, core):
    namespace = spec["namespace"]
    if not IDENTIFIER.fullmatch(namespace):
        raise ValueError("Invalid Lean namespace")
    module = spec["module"]
    if not IDENTIFIER.fullmatch(module):
        raise ValueError("Invalid Lean module")
    orientation = spec["orientation"]
    choices = {
        "greater_composite_iff_lesser_prime": ".1.symm",
        "lesser_prime_iff_greater_composite": ".1",
        "lesser_composite_iff_greater_prime": ".2.symm",
        "greater_prime_iff_lesser_composite": ".2",
    }
    if orientation not in choices:
        raise ValueError("Unknown orientation")
    body = "\n".join(line for line in core.splitlines() if not line.startswith("import "))
    return f"""import {module}
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
{body}

/- The pair predicate must unpack as positivity, coordinate order, equality of
the two total sums, and exclusion of an individually balanced second member. -/
theorem OMA.solution : type_of% @{namespace}.main := by
  intro x y h
  rcases h with ⟨hx, hxy, hsum, hneq⟩
  exact (PrimeDivisorBalance.balancedPair hx (lt_trans hx hxy) hsum hneq){choices[orientation]}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spec", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path,
                        default=Path(__file__).with_name("PrimeDivisorBalance.lean"))
    args = parser.parse_args()
    result = render(json.loads(args.spec.read_text()), args.core.read_text())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(result)


if __name__ == "__main__":
    main()
