"""Find and certify the first binomial endpoint for a fixed consecutive product.

The eighteen-term base is Salofe's witness in lefttosolve2/open-math-agents PR 58665.
The nineteenth row is included in the factorization below.
"""
from math import prod

BASE = 70020105129170771310930252
ROWS = [
{2:2,3:1,347:1,11489:1,11461433:1,127699997339:1},
{29:1,137:1,2579517293:1,6832281470059:1},
{2:1,5:3,7:1,51383:1,2279447:1,341614073503:1},
{3:3,11:1,19:1,4201:1,41023:1,144103:1,499642747:1},
{2:3,89:1,6481:1,4036171:1,3759509492579:1},
{829:1,7129:1,390809:1,1051277:1,28837519:1},
{2:1,3:1,13:1,379:1,40639:1,56040433:1,1040026609:1},
{5:1,127:1,150077:1,4814779:1,152601406289:1},
{2:2,107:1,12583:1,95717:1,667103:1,203616431:1},
{3:1,7:1,140729:1,5634166019:1,4205234533:1},
{2:1,163:1,1373:1,10301:1,31055489:1,489009011:1},
{41:1,191:1,5503:1,22907:1,53309:1,1330568599:1},
{2:6,3:2,5:1,35083:1,184157:1,3763096156583:1},
{71:1,79:1,8963:1,407707:1,3416140735031:1},
{2:1,11:1,151:1,157:1,5009:1,9531773:1,2811892771:1},
{3:1,563:1,5351:1,1183993:1,6543483673931:1},
{2:2,7:1,17:1,23:1,293:1,230203:1,227719:1,416399407:1},
{5:1,43:2,47:1,15754457:1,10228561149857:1},
{2:1,3:1,311:1,4817:1,7789946459403533897:1}]


def supply(x, p):
    power = p
    total = 0
    while power <= 2*x:
        total += int(2*(x % power) >= power)
        power *= p
    return total


def next_pass(x, p, demand):
    """Least integer at least x whose base-p doubling produces demand carries."""
    if supply(x, p) >= demand:
        return x
    rest, place = x, 1
    # Each state stores the smallest partial numeral with this incoming carry,
    # capped carry count, and comparison of its low digits with those of x.
    states = {(0, 0, 0): 0}
    while rest or place < p**demand:
        rest, target_digit = divmod(rest, p)
        following = {}
        for (carry, score, relation), value in states.items():
            threshold = (p-carry+1)//2
            # The two decisions are constant between these change points.
            for digit in {0, threshold, target_digit, target_digit+1}:
                if digit >= p:
                    continue
                new_carry = int(digit >= threshold)
                comparison = relation if digit == target_digit else (1 if digit > target_digit else -1)
                key = (new_carry, min(demand, score+new_carry), comparison)
                candidate = value + digit*place
                if key not in following or candidate < following[key]:
                    following[key] = candidate
        states = following
        place *= p
    return min(value for (_, score, relation), value in states.items()
               if relation >= 0 and score == demand)


def window_demand(n, rows):
    demand = {}
    for offset, row in enumerate(rows):
        assert prod(p**a for p, a in row.items()) == n-offset
        for p, a in row.items():
            demand[p] = demand.get(p, 0) + a
    return demand


def first_endpoint(n, demand):
    x = n
    certificate = []
    while True:
        failing = [(p, a) for p, a in demand.items() if supply(x, p) < a]
        if not failing:
            return x, certificate
        y, p, a = max((next_pass(x, p, a), p, a) for p, a in failing)
        assert y > x and supply(y, p) >= a
        certificate.append((x, y, p, a))
        x = y


def check_interval(lo, hi, p):
    """Independently check that p has no carrying cut anywhere in [lo,hi)."""
    q = p
    while q <= 2*(hi-1):
        assert 2*(hi-1) < 2*q*(lo//q) + q
        q *= p


def check_small_cases():
    for p in (2, 3, 5, 7, 11):
        for a in range(1, 5):
            brute = 400
            while supply(brute, p) < a:
                brute += 1
            for x in range(400, -1, -1):
                if supply(x, p) >= a:
                    brute = x
                assert next_pass(x, p, a) == brute
    for p in (3, 5, 7, 11, 13):
        for a in range(1, 5):
            for u in range(1, 40):
                if u % p == 0:
                    continue
                for i in range((p+1)//2):
                    n = p**a*u+i
                    r = a-supply(n, p)
                    if r > 0:
                        assert next_pass(n, p, a)-n == (p**r+1)//2-i


if __name__ == '__main__':
    from sympy import isprime
    demand = window_demand(BASE, ROWS)
    assert len(demand) == 88 and all(isprime(p) for p in demand)
    deficits = [(p, a-supply(BASE, p)) for p, a in demand.items() if supply(BASE, p) < a]
    assert deficits == [(7789946459403533897, 1)]
    x, certificate = first_endpoint(BASE, demand)
    assert x == 70020109024144003450363103 and len(certificate) == 4
    for lo, hi, p, a in certificate:
        assert a == 1 and p in demand
        check_interval(lo, hi, p)
        print("excluded interval", lo, hi, "prime", p)
    print("first endpoint", x, "forward displacement", x-BASE)
    check_small_cases()
    print("digit successor and prime-power displacement verified on small cases")
