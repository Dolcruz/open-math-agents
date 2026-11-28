"""Check all remaining cases for a single repeated odd prime above 619."""

from unitary625_small import checked_factors
from unitary_fermat_single import enumerate_factors
from unitary_single_leaves import leaf_budget
from unitary_single_paths import check
from unitary_sparse_replay import sieve


def seed_collision(m,z):
    """Every odd prime other than z forced by a successor is simple."""
    pending = [2**m+1]
    seen = set()
    while pending:
        for p,e in checked_factors(pending.pop()).items():
            if p in (2,z):
                continue
            if e>1 or p in seen:
                return True
            seen.add(p)
            pending.append(p+1)
    return False


def run():
    for z in sieve(1051):
        if z>619:
            assert leaf_budget(z)[0]
    for t,z in enumerate_factors():
        if z==641:
            assert t==5 and seed_collision(2**t,z)
            continue
        if z==65537:
            cases=[(2,True),(4,True),(6,False)]
        elif z==114689:
            cases=[(2,True),(4,False)]
        else:
            cases=[(2,False)]
        counts=[check(z,e,fixed,256)['visited'] for e,fixed in cases]
        print(t,z,counts,flush=True)
        for m in range(2**t,256,2**(t+1)):
            if not seed_collision(m,z):
                print('fixed binary exponent',m,z,
                      [check(z,e,fixed,m,True)['visited'] for e,fixed in cases],flush=True)


if __name__=='__main__':
    run()
