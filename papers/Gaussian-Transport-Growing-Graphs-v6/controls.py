"""Exhaustive small graph controls for Appendix B. No third-party dependencies."""
from fractions import Fraction
from itertools import combinations, product

def check():
    V = range(4)
    edges = list(combinations(V, 2))
    cases = repeated = strict = tight = unscaled_failures = 0
    for mask in range(1 << len(edges)):
        adj = [{i} for i in V]
        for bit, (i, j) in enumerate(edges):
            if (mask >> bit) & 1:
                adj[i].add(j)
                adj[j].add(i)
        D = max(map(len, adj))
        for root in V:
            m = [Fraction(int(i == root)) for i in V]
            for step in range(3):
                nxt = [m[i]+sum(m[j] for j in adj[i])/D for i in V]
                assert sum(nxt) <= 2*sum(m)
                tight += int(sum(nxt) == 2*sum(m))
                unscaled_failures += int(sum(m[i] + sum(m[j] for j in adj[i])
                                             for i in V) > 2*sum(m))
                m = nxt
        for support in range(1,16):
            I = {i for i in V if (support >> i) & 1}
            J = set().union(*(adj[i] for i in I))
            for length in (1,2,3,4):
                actual = [0]*4
                positions = [0]*4
                for a in product(J, repeat=length):
                    repeated += int(len(set(a)) < length)
                    for i in I.union(a):
                        actual[i] += 1
                    for i in I:
                        positions[i] += 1
                    for i in a:
                        positions[i] += 1
                for i in V:
                    # Linear in the nonnegative input vector. Test all basis vectors.
                    bound = (i in I)*len(J)**length + (i in J)*length*len(J)**(length-1)
                    assert actual[i] <= positions[i] == bound
                    strict += int(actual[i] < bound)
                    cases += 1
    assert min(strict,tight,repeated,unscaled_failures) > 0
    print('64 labelled graphs,',cases,'support/length/vertex checks,',strict,'strict')
    print(repeated,'words with repeated letters,',tight,'sharp spreading steps')
    print('Without division by D the factor-two bound fails',unscaled_failures,'times')
if __name__ == '__main__':
    check()
