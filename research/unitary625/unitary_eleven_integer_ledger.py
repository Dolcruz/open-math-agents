"""Search closed prime prefixes using their exact integer deficit."""

from math import prod

from unitary_eleven_forest import candidates, tail_ratio


def v2(m):
    return (m & -m).bit_length()-1


def search(d, fixed, binary, threes, minimum_a=128, trace=False):
    """The ratio divided by its upper bound is T/L, with T a power of two and L odd."""
    product = prod(p+1 for p in fixed)
    paid = set(binary) | {p for p in fixed if product % p == 0}
    free = tuple(p for p in fixed if p not in paid)
    used_three = 0
    odd = product
    while odd % 3 == 0:
        odd //= 3
        used_three += 1
    capacity = 8 - threes - used_three
    assert capacity >= 0
    available_product = prod(p for p in fixed if product % p)
    t = 1 << (12+v2(product))
    l = 3**(8-used_three)*available_product
    assert t*6561*prod(fixed) == 4096*product*l
    visited = deepest = largest = 0

    def visit(first, t, l, free, budget, prefix):
        nonlocal visited, deepest, largest
        visited += 1
        deepest = max(deepest,len(prefix))
        if trace and visited % 100000 == 0:
            print("prefixes", visited, "current depth",len(prefix),flush=True)
        if l <= t:
            return
        a0 = t.bit_length()-1
        if l == t+1:
            # In this case the prefix itself gives the full divisor-sum
            # identity at exponent a0, even before extending this branch.
            raise ArithmeticError(("exact unitary-perfect candidate",a0,fixed,prefix))
        # A proper extension contributes at least one additional two.
        floor = max(minimum_a, a0+1)
        exponent = floor + (d-floor) % (2*d)
        denominator = 1 << exponent
        left, right = t*(denominator+1), l*denominator
        assert left < right
        first = max(first, t//(l-t)+1)
        cap = tail_ratio(first,free,budget)
        if left*int(cap.p) < right*int(cap.q):
            return
        k = len(free)+budget

        def too_large(m):
            return left*(m+1)**(k+1) < right*(m-1)**k*(m-3)

        last = 2*first
        while not too_large(last):
            last *= 2
        largest = max(largest,last)
        for p, group, j in candidates(free,budget,first,last-1):
            if p in fixed or too_large(p):
                continue
            i = v2(p+1)
            divisor = (p+1) >> i
            assert divisor == 3**j*prod(group) and l % divisor == 0
            available = tuple(q for q in free if q not in group)+(p,)
            visit(p+1, t << i, (l//divisor)*p, available, budget-j, prefix+(p,))

    visit(5,t,l,free,capacity,())
    return visited,deepest,largest


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, choices=(3,5,7,9,11,13))
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    common = [5,11,19,23,31,43,47,61,127]
    cases = {
        3: ([5,11,19], (), 2),
        5: ([5,11,19,31], (11,), 1),
        7: ([5,11,19,43], (43,), 1),
        9: (common, (19,), 3),
        11: (common+[683], (683,), 1),
        13: (common+[683,2731], (2731,), 1),
    }
    print(args.d, search(args.d,*cases[args.d],trace=args.trace), flush=True)
