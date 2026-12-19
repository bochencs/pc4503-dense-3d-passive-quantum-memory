"""Independent finite stress tests. Requires Python >= 3.10 and NumPy.
No candidate imports or data. Run with python3 -B audit_sub_check.py.
These examples test algebra and geometry, not asymptotic stability.
"""
import os
for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"

from fractions import Fraction as Fr
from itertools import product, combinations
from math import prod
from functools import reduce
from operator import xor
import numpy as np


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def bits(s):
    while s:
        yield (s & -s).bit_length() - 1
        s &= s - 1


def components(s, adj):
    """Bit mask of each occupied component, for arbitrary adjacency masks."""
    while s:
        frontier = s & -s
        part = 0
        while frontier:
            part |= frontier
            s &= ~frontier
            frontier = 0
            for v in bits(part):
                frontier |= s & adj[v]
        yield part


def folded():
    # Toric code on a periodic square. Two long runs in x are folded to
    # neighboring z planes. A second fold in y keeps the closing seam short.
    side = 16
    edges = list(product(range(side), range(side), range(2)))
    def idx(x, y, a):
        return 2 * (side * (x % side) + (y % side)) + a
    def place(x, y, a):
        return (2 * min(x, side - 1 - x) + a,
                2 * y if y < side//2 else 2 * (side - y) - 1,
                int(x >= side//2))
    pts = [place(*e) for e in edges]
    def dist(i, j):
        return max(abs(a-b) for a, b in zip(pts[i], pts[j]))
    check(len(set(pts)) == len(edges), "collision")
    rows = []
    for x, y in product(range(side), repeat=2):
        rows.append(("X", [idx(x,y,0), idx(x-1,y,0), idx(x,y,1), idx(x,y-1,1)]))
        rows.append(("Z", [idx(x,y,0), idx(x,y+1,0), idx(x,y,1), idx(x+1,y,1)]))
    check(max(dist(i,j) for _, row in rows for i,j in combinations(row,2)) <= 3,
          "seam stretch")
    touches = [0] * len(edges)
    syn = [[0]*4 for _ in edges]  # labels I, X, Z, Y
    for a, (axis, row) in enumerate(rows):
        for i in row:
            touches[i] |= 1 << a
            syn[i][2 if axis == "X" else 1] |= 1 << a
            syn[i][3] |= 1 << a
    # Test the union of two checks, one on each side of the fold.
    # A transverse gate has length one. Enumerate arbitrary Pauli strings.
    cross = idx(3,3,0), idx(12,3,0)
    check(min(abs(cross[0]//(2*side) - cross[1]//(2*side)),
              side - abs(cross[0]//(2*side) - cross[1]//(2*side))) == 7, "old distance")
    check(dist(*cross) == 1 and not touches[cross[0]] & touches[cross[1]],
          "false cross-fold contact missed")
    for a,b in product((1,2,3), repeat=2):
        check(syn[cross[0]][a] != syn[cross[1]][b], "spurious cancellation")
    tests = split = closed = closed_split = 0
    for first, second in product(range(2), repeat=2):
        pair = [rows[idx(3,3,first)], rows[idx(12,3,second)]]
        q = pair[0][1] + pair[1][1]
        check(max(dist(i,j) for i,j in combinations(q,2)) <= 5, "nonlocal patch")
        adj = [sum(1 << j for j,v in enumerate(q) if touches[u] & touches[v]) for u in q]
        local = {(0,)*8}
        for axis, row in pair:
            label = 1 if axis == "X" else 2
            generator = tuple(label if i in row else 0 for i in q)
            local |= {tuple(x^y for x,y in zip(g,generator)) for g in local}
        for word in product(range(4), repeat=8):
            tests += 1
            supp = sum(1 << i for i, letter in enumerate(word) if letter)
            pieces = list(components(supp, adj))
            split += len(pieces) > 1
            contributions = [syn[u][p] for u,p in zip(q,word)]
            overall = reduce(xor, contributions)
            partial = [reduce(xor, (contributions[i] for i in bits(part))) for part in pieces]
            check(all(not a & b for a,b in combinations(partial,2)), "common syndrome bit")
            check(sum(partial) == overall and (not overall) == (not any(partial)),
                  "shared-check split lost syndrome information")
            if not overall:
                closed += 1
                closed_split += len(pieces)>1
                check(word in local, "undetected extra centralizer")
                for part in pieces:
                    piece = tuple(p if part >> i & 1 else 0 for i,p in enumerate(word))
                    check(piece in local, "local generation failure")
    # Wrong prescription: split the X star into individual physical sites
    # using unit-distance edges only. At least one isolated set has syndrome.
    star = rows[idx(3,3,0)][1]
    naive = [sum(1 << j for j,v in enumerate(star) if dist(u,v)<=1) for u in star]
    bad = [reduce(xor, (syn[star[i]][1] for i in bits(c))) for c in components(15,naive)]
    check(any(bad) and reduce(xor,bad)==0, "negative control was ineffective")
    check(closed == 16 and closed_split == 4, "missing stabilizers")
    print("Folded torus: words, split, centralizer, split centralizer =",
          tests, split, closed, closed_split, " | wrong metric detected")


def signed():
    # Cyclic graph with chords and triangles. Exact activities with a tight
    # one-site budget. Compute Z by enumerating occupied sets, without
    # using the one-site recursion, then check the recursion separately.
    n = 8
    adj = [0]*n
    for i,j in [(i,(i+1)%n) for i in range(n)] + [(0,2),(2,5),(4,7)]:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    masks = range(1<<n)
    families = {s:tuple(components(s,adj)) for s in masks}
    gs = [s for s in masks if len(families[s])==1 and s.bit_count()<=4]
    hood = {}
    for g in gs:
        hood[g] = g
        for i in bits(g):
            hood[g] |= adj[i]
    raw = {g:Fr(1+g%7, 3**g.bit_count()) for g in gs}
    site = [[g for g in gs if g >> i & 1] for i in range(n)]
    scale = 2*max(sum(raw[g] for g in bag) for bag in site)
    count = 0
    worst = Fr(0)
    for mode in range(3):
        z = {g: (-1 if mode==0 or ((g*73+mode*13)%11)<6 else 1) *
             raw[g]/(scale * 2**hood[g].bit_count()) for g in gs}
        check(max(sum(abs(z[g])*2**hood[g].bit_count() for g in bag)
                  for bag in site) == Fr(1,2), "activity budget")
        weight = [prod((z.get(c,0) for c in families[t]),start=Fr(1)) for t in masks]
        Z = [sum(weight[t] for t in masks if not t & ~u) for u in masks]
        check(min(Z)>0, "negative partition")
        for u in masks:
            for i in bits(u):
                rec = Z[u^(1<<i)] + sum(z[g]*Z[u & ~hood[g]] for g in site[i] if not g & ~u)
                check(rec == Z[u], "recursion")
            for d in masks:
                cost = Z[u & ~d]/Z[u]
                check(cost <= 2**d.bit_count(), "deletion")
                worst = max(worst,cost)
                count += 1
    print(f"Signed gas: {len(gs)} polymers, {count} deletion pairs, max ratio {float(worst):.8f}")


def dagger(a):
    return a.conj().T


def err(a):
    return float(np.max(np.abs(a)))


def six_spin():
    # A graph-state stabilizer chain with one missing generator (rank two
    # per syndrome) and an extra, dependent check. Use a non-diagonal H0.
    n, beta = 6, 1.73
    I = np.eye(2,dtype=complex)
    X = np.array([[0,1],[1,0]],complex)
    Z = np.diag([1.,-1.])
    Y = 1j*X@Z
    dim = 2**n
    eye = np.eye(dim,dtype=complex)
    def tensor(factors):
        return reduce(np.kron,factors)
    def site(a,i):
        return tensor([a if k==i else I for k in range(n)])
    x,y,z = [[site(a,i) for i in range(n)] for a in (X,Y,Z)]
    ks = [x[i]@z[i+1]@(z[i-1] if i else eye) for i in range(n-1)]
    ks.append(ks[0]@ks[1])
    H0 = sum((eye-k)/2 for k in ks)
    V = [0.094*x[i]-0.061*y[i]+0.037*z[i] for i in range(n)]
    V[2] += 0.072*y[2]@z[3]
    V[3] += 0.058*x[3]@x[4]
    V[4] -= 0.043*z[4]@y[5]
    check(err(V[2]@V[3]-V[3]@V[2])>1e-4 and err(H0@V[1]-V[1]@H0)>1e-3,
          "perturbations commute")
    phases = np.array([(-1)**((j & (j>>1)).bit_count()) for j in range(dim)])
    basis = phases[:,None]*tensor([(X+Z)/np.sqrt(2)]*n)
    e0 = np.diag(dagger(basis)@H0@basis).real
    check(err(dagger(basis)@H0@basis-np.diag(e0))<1e-12 and
          err(e0[::2]-e0[1::2])<1e-12, "sector basis")
    def support(a):
        return {i for i in range(n) if max(err(a@p-p@a) for p in (x[i],z[i]))>1e-12}
    vs, checks = list(map(support,V)), list(map(support,ks))
    adj = [sum(1<<j for j,b in enumerate(vs) if a&b or any(a&c and b&c for c in checks))
           for a in vs]
    H = H0 + sum(V)
    def expH(h,t):
        en, vec = np.linalg.eigh(h)
        return (vec*np.exp(t*en))@dagger(vec)
    blocks = []
    for m in range(1<<n):
        G = expH(H0+sum(V[i] for i in bits(m)),-beta)
        tab = dagger(basis)@G@basis
        blocks.append(np.stack([tab[j:j+2,j:j+2]*np.exp(beta*e0[j]) for j in range(0,dim,2)]))
    act = [sum((-1)**((m^t).bit_count())*blocks[t] for t in range(m+1) if not t&~m)
           for m in range(1<<n)]
    worst = 0.
    disjoint = 0
    for m in range(1<<n):
        parts = list(components(m,adj))
        if len(parts)>1:
            disjoint += 1
            worst = max(worst,err(act[m]-reduce(np.matmul,(act[c] for c in parts))))
    # Anchors 0 and 1 are disjoint but do share checks.
    naive = err(act[3]-act[1]@act[2])
    check(disjoint>0 and worst<1e-9 and naive>1e-7,"component identity/control")
    print(f"Dyson: {disjoint} disconnected subsets x 32 sectors, max error {worst:.3g}, "
          f"omitted check edge {naive:.3g}")

    # Compute jumps in the physical basis from matrix powers. Cross-check
    # the tanh correction against ZD+DZ=-DB, the KMS adjoint, stationarity,
    # and a wrong-sign control. Test non-Hermitian probes as well.
    rho = expH(H,-beta)
    norm = np.trace(rho).real
    rho /= norm
    D = expH(H,-beta/2)/np.sqrt(norm)
    power = expH(H,-beta/4)
    inv = np.linalg.inv(power)
    energy, U = np.linalg.eigh(H)
    delta = np.subtract.outer(energy,energy)
    rng = np.random.default_rng(4503)
    def probe():
        return (rng.normal(size=H.shape)+1j*rng.normal(size=H.shape))/np.sqrt(dim)
    probes = [(probe(),probe()) for _ in range(4)]
    def inner(a,b):
        return np.vdot(a,D@b@D)
    residual = 0.
    control = 0.
    total = np.zeros_like(H)
    for a in x+y+z:
        jump = power@a@inv
        B = dagger(jump)@jump
        G = U@(0.5j*np.tanh(beta*delta/4)*(dagger(U)@B@U))@dagger(U)
        R = -B/2-1j*G
        def F(x):
            return dagger(jump)@x@jump+dagger(R)@x+x@R
        stat = jump@rho@dagger(jump)+R@rho+rho@dagger(R)
        total += stat
        control = max(control,err(jump@rho@dagger(jump)+dagger(R)@rho+rho@R))
        residual = max(residual,err(jump@D-D@dagger(jump)),err(G-dagger(G)),
                       err(R@D+D@R+D@B),err(F(eye)),err(stat))
        for v,w in probes:
            residual = max(residual,abs(inner(v,F(w))-inner(F(v),w)))
    residual = max(residual,err(total-1j*(H@rho-rho@H)))
    check(residual < 1e-10 and control>1e-6,"KMS identities/control")
    print(f"KMS: 18 jumps, max residual {residual:.3g}, wrong sign stationarity {control:.3g}")


if __name__ == "__main__":
    print("NumPy",np.__version__)
    folded()
    signed()
    six_spin()
    print("PASS")
