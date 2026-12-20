"""Small-width checks for the two directional costs and the quadratic probes."""
from itertools import permutations, product
import numpy as np


def signed_permutations(n):
    for perm in permutations(range(n)):
        rows = np.eye(n)[list(perm)]
        for signs in product([-1, 1], repeat=n):
            yield rows * np.array(signs)[:, None]


def check_pair(n, r=.5):
    eye, h = np.eye(n), n//2
    diag = np.diag([1.]*h+[r]*h)
    swap = np.roll(eye, h, axis=0)
    j = np.diag([1.]*h+[-1.]*h)
    proj = (eye-j)/2
    a, d, k = .765, .135, .1
    g = (eye+k*j)/n

    def q(m, sign):
        # Fourth moment on the real sphere, including nonsymmetric m.
        moment = (np.trace(m)**2+np.trace(m@m)+np.sum(m*m))/(n*(n+2))
        return a*moment + np.trace((d*eye+sign*k*j)@m@m.T)/n

    ds = []
    for o in signed_permutations(n):
        assert abs(q(o, 1) - q(o, -1)) < 1e-13
        x, y = diag@o, swap@diag@o
        assert np.array_equal(x.T@x, y.T@y)
        ds.append([q(x, b)-q(y, b) for b in [1,-1]])
    vals = np.mean(ds, axis=0)
    assert np.allclose(vals, [k*(1-r*r), -k*(1-r*r)], atol=1e-13, rtol=0)
    turn = swap@j
    assert np.isclose(1-q(turn, 1)/q(eye, 1), .85)
    # Every displacement stays below or at the hinge for these tests.
    step = eye-k*proj
    changes = [np.sum(g*(step-eye)) - (q(step,b)-q(eye,b))/2 for b in (1,-1)]
    assert changes[0] <= 0 and changes[1] >= k*k/4
    print(n, "signed maps", len(ds), "curvature contrasts", vals, "changes in gain", changes)


def check_span(n):
    rng = np.random.default_rng(47107+n)
    dimension = n*n*(n*n+1)//2
    count = 2*dimension+8
    u, v = [np.linalg.qr(rng.normal(size=(count,n,n)))[0] for _ in range(2)]
    # Include both components of O(n).
    u[:, :, 0] *= rng.choice([-1,1],size=(count,1))
    i,j = np.triu_indices(n*n)
    def nullity(lengths):
        z = ((u*lengths)@v.transpose(0,2,1)).reshape(count, n*n)
        return int(dimension-np.linalg.matrix_rank(z[:,i]*z[:,j], tol=1e-10))
    flat = nullity(np.ones(n))
    tilted = nullity(np.r_[1., np.full(n-1,.5)])
    print(n, "sample nullities", flat, tilted)
    assert flat == n*(n+1)-2 and tilted == 0


if __name__ == "__main__":
    for n in (2,4):
        check_pair(n)
    for n in range(2,7):
        check_span(n)
