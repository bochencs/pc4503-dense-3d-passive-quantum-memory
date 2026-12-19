"""Finite checks supporting the proof. Run with Python 3 and NumPy.

The six-spin example is a test of algebraic identities, not the memory family.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import exp
import numpy as np


def require(test, label):
    if not test:
        raise AssertionError(label)


def scales():
    b = 54 * 10**23
    m = 4002*b
    bound = 10000*m**2
    cylinder = 3*(1+2*72*m*m+2*32*m*m)+2*(72+32)*m
    require(cylinder < bound and bound**2 < b**5, "child count")
    a, h, r, t = Q(19, 20), Q(9, 10), Q(51, 50), Q(1, 50)
    require(h/a < 1-t and r-1 == t, "summable losses")
    require(3*h-2*t-r*Q(5, 2) == Q(11, 100), "concentration")
    print("Exact growth and concentration margins passed.")


def check_erasure():
    # Exhaustive margins over arbitrary, possibly redundant check patterns.
    cases = 0
    for s in range(256):
        for w in range(1, 256):
            if 4*(s & w).bit_count() >= 3*w.bit_count():
                require(2*(s.bit_count()-(s ^ w).bit_count()) >= w.bit_count(),
                        "energy drop")
            else:
                require(4*(w & ~s).bit_count() > w.bit_count(), "safe margin")
            cases += 1
    print("Erasure and decoder inequalities passed for", cases, "pairs.")


def spin_test():
    # Nearest-neighbor parity checks on a periodic ring. Their product is I.
    n, beta, strength = 6, 1.25, 0.08
    size = 2**n
    all_sites = size-1
    ids = np.arange(size)
    syndrome = [x ^ ((x >> 1) | ((x & 1) << (n-1))) for x in range(size)]
    energy = np.array([s.bit_count() for s in syndrome], dtype=float)
    reps = np.arange(size//2)
    pairs = np.column_stack((reps, all_sites ^ reps))
    require(len(set(syndrome)) == size//2, "rank")
    h0 = np.diag(energy).astype(complex)
    flips = []
    terms = []
    for i in range(n):
        angle = (i+1)*0.29
        x = np.zeros_like(h0)
        x[ids ^ (1 << i), ids] = 1
        flips.append(x)
        sign = 1-2*((ids >> i) & 1)
        terms.append(strength*x*np.exp(1j*angle*sign))
    require(np.linalg.norm(h0 @ terms[0]-terms[0] @ h0) > 0.1,
            "noncommuting example")
    blocks = []
    for mask in range(size):
        H = h0.copy()
        for i, term in enumerate(terms):
            if mask & (1 << i):
                H += term
        E, U = np.linalg.eigh(H)
        thermal = (U * np.exp(-beta*E)) @ U.conj().T
        blocks.append(thermal[pairs[:, :, None], pairs[:, None, :]]
                      * np.exp(beta*energy[reps])[:, None, None])
    # Invert the subset sums to isolate exactly the used anchors.
    full = np.stack(blocks)
    act = full.copy()
    for i in range(n):
        for mask in range(size):
            if mask & (1 << i):
                act[mask] -= act[mask ^ (1 << i)]

    def components(mask):
        while mask:
            part = mask & -mask
            while True:
                left = (part << 1) | (part >> (n-1))
                right = (part >> 1) | ((part & 1) << (n-1))
                new = (left | right | part) & mask
                if new == part:
                    break
                part = new
            yield part
            mask ^= part

    total = np.zeros_like(full[0])
    err = 0.0
    for mask in range(size):
        prod = np.broadcast_to(np.eye(2), full[0].shape)
        for part in components(mask):
            prod = prod @ act[part]
        err = max(err, np.max(np.abs(prod-act[mask])))
        total += prod
    err = max(err, np.max(np.abs(total-full[-1])))
    require(err < 1e-9, "component identity")
    # A proper subset cannot implement the global flip.
    require(np.max(np.abs(act[:-1, :, 0, 1])) < 1e-9, "proper-set matrix entries")
    require(np.max(np.abs(act[-1, :, 0, 1])) > 1e-10, "logical contribution")
    log_activity = np.log(np.trace(total, axis1=1, axis2=2).real)
    for i, j in combinations(reps, 2):
        d = (syndrome[i] ^ syndrome[j]).bit_count()
        require(abs(log_activity[i]-log_activity[j]) <= d, "sector ratio")
    print(f"All 64 anchor subsets and 32 sectors passed. Maximum error {err:.3g}")

    # Test the bath in the exact energy basis with off-diagonal input.
    D = np.exp(-beta*E/2)
    omega = E[:, None] - E[None, :]
    worst = 0.0
    for x in flips:
        a = U.conj().T @ x @ U
        jump = np.exp(-beta*omega/4)*a
        b = jump.conj().T @ jump
        g = 0.5j*np.tanh(beta*omega/4)*b
        z = -b/2-1j*g
        for residual in (jump*D - D[:, None]*jump.conj().T,
                         z*D - D[:, None]*z.conj().T,
                         b+z.conj().T+z,
                         g-g.conj().T):
            worst = max(worst, np.max(np.abs(residual)))
    require(worst < 1e-10, "KMS relations")
    print(f"Bath identities passed. Maximum error {worst:.3g}")


def signed_gas():
    # All nonempty intervals of a line, with signed real activities.
    n = 10
    polymers = []
    for start in range(n):
        for length in range(1, n-start+1):
            g = ((1 << length)-1) << start
            hood = (g | (g >> 1) | (g << 1)) & ((1 << n)-1)
            z = (-1)**(start+length)*Q(1, 32)**length
            polymers.append((g, hood, z))
    for i in range(n):
        require(sum(abs(z)*2**h.bit_count() for g, h, z in polymers if g & (1 << i))
                <= Q(1, 2), "activity budget")
    sums = [Q(1)]
    for mask in range(1, 1 << n):
        x = mask & -mask
        value = sums[mask ^ x] + sum(z*sums[mask & ~h] for g, h, z in polymers
                                     if (g & x) and (g & mask) == g)
        require(value > 0, "positivity")
        sums.append(value)
        sub = mask
        while sub:
            require(sums[mask ^ sub] <= value*2**sub.bit_count(), "deletion")
            sub = (sub-1) & mask
    print("Exact signed partition and deletion tests passed on 1024 subsets.")


if __name__ == "__main__":
    scales()
    check_erasure()
    signed_gas()
    spin_test()
