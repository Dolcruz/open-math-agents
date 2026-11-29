"""Construct and verify the simultaneous integral congruences for the polynomial lift."""

from math import lcm

import sympy as sp


def construct(length: int, degree: int, order: int):
    """Return A and U(Z) with Z U(Z)^D congruent to j-A(Z-j) at every row."""
    if min(length, degree, order) < 1:
        raise ValueError("length, degree, and order must be positive")
    Z, z, B = sp.symbols("Z z B")
    factors = [(Z - j) ** order for j in range(1, length + 1)]
    modulus = sp.prod(factors)
    lift = sp.Integer(1)
    for j, factor in enumerate(factors, start=1):
        other = sp.cancel(modulus / factor)
        correction = sum(
            sp.binomial(sp.Rational(1, degree), i) * (-B * z / (j + z)) ** i
            for i in range(1, order)
        )
        jet = sp.series(correction / other.subs(Z, j + z), z, 0, order).removeO()
        lift += other * jet.subs(z, Z - j)

    lift = sp.Poly(lift + B * modulus, Z, B, domain=sp.QQ)
    denominator = lcm(*(int(c.q) for c in lift.coeffs()))
    value = 2 * denominator
    U = sp.Poly(lift.as_expr().subs(B, value), Z, domain=sp.ZZ)
    A = value - 1
    H = sp.Poly(Z, Z) * U**degree
    for j, factor in enumerate(factors, start=1):
        debt = sp.Poly(A * (Z - j) - j, Z, domain=sp.ZZ)
        assert (H + debt).rem(sp.Poly(factor, Z)).is_zero
    return A, U


if __name__ == "__main__":
    for length, degree, order in [(2, 2, 3), (3, 3, 4)]:
        A, U = construct(length, degree, order)
        print(f"L={length}, D={degree}, K={order}: A={A}, degree(U)={U.degree()}")
