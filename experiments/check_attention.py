"""Numerical checks of causal attention flow and the predicted spacing law.

Run with Python 3, NumPy and SciPy. No inputs or network access are required.
The script integrates the original ODE in physical time. It does not impose
agreement of the tokens, their limit, or the predicted spacing.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import block_diag
from numpy.linalg import norm

N, M = 7, 2
LAMBDA = 1.0
TIMES = np.arange(0., 47., 2.)
SEED = 20261221
MATRICES = {
    'symmetric': np.diag([0.82, 0.35, -0.4, -0.8]),
    'Jordan': np.array([[.4, .45, 0, 0], [0, .4, .45, 0],
                        [0, 0, .4, 0], [0, 0, 0, -.2]]),
    'rotating': block_diag([[.6, -1.7], [1.7, .6]], [[.6, -3.4], [3.4, .6]]),
}

def generate(seed, n, d):
    rng = np.random.default_rng(seed)
    x = rng.standard_normal((n, d))
    x /= norm(x, axis=1, keepdims=True)
    a = rng.standard_normal((d, d)) / np.sqrt(d)
    return x, a

def solve(x0, a, v, times=TIMES, tol=2.e-13):
    shape = x0.shape
    forbidden = np.triu_indices(len(x0), 1)
    def rhs(t, flat):
        x = flat.reshape(shape)
        logits = x @ a @ x.T
        logits[forbidden] = -np.inf
        p = np.exp(logits - logits.max(axis=1, keepdims=True))
        p /= p.sum(axis=1, keepdims=True)
        h = p @ x @ v.T
        # The division keeps the field tangent off the unit sphere.
        # Integration and roundoff can still change the computed norm.
        return (h - x*((h*x).sum(1)/(x*x).sum(1))[:, None]).ravel()
    result = solve_ivp(rhs, (0., times[-1]), x0.ravel(), method='DOP853',
                       t_eval=times, rtol=tol, atol=tol*.01)
    if not result.success:
        raise RuntimeError(result.message)
    return result.y.T.reshape(len(times), *shape)

def metrics(x, times=TIMES):
    xi = x[0, 0].copy()
    xi[M:] = 0.
    xi /= norm(xi)
    spread = x-x[:, :1]
    reference = spread[:, 1:2]
    base = norm(reference[:, 0], axis=1)
    ratios = norm(spread, axis=2) / base[:, None]
    error = norm(spread - np.arange(x.shape[1])[None, :, None]*reference,
                 axis=2).max(1) / base
    radius = norm(x-xi, axis=2).max(1)
    end = times >= 34
    rate = lambda y: -np.polyfit(times[end], np.log(y[end]), 1)[0]
    return dict(base=base, error=error, ratios=ratios, radius=radius,
                pair_rate=rate(base), radius_rate=rate(radius),
                drift=np.max(np.abs(norm(x, axis=2)-1.)))

def initial_data(triangle):
    """Use exactly the same score matrix and starting points for each block."""
    x0, a = generate(SEED, N, 6)
    if triangle:
        # Three projected directions spaced by 120 degrees rule out
        # every common open half-space in the leading plane.
        angle = 2*np.pi*np.arange(3)/3
        length = norm(x0[:3, :2], axis=1, keepdims=True)
        x0[:3, :2] = length*np.column_stack([np.cos(angle), np.sin(angle)])
        assert norm((x0[:3, :2]/length).sum(axis=0)) < 1.e-14
    return x0, a


def run_cases(triangle):
    for name, b in MATRICES.items():
        v = block_diag(LAMBDA*np.eye(M), b)
        x0, a = initial_data(triangle)
        history = solve(x0, a, v)
        values = metrics(history)
        print(name)
        print('  final ratios to token 1 vs token 2', values['ratios'][-1])
        print('  max unit-norm drift %.3g' % values['drift'])
        print('  estimated exponents (pair, radius) %.7f  %.7f' %
              (values['pair_rate'], values['radius_rate']))
        print('   t     max distance to limit    first pair      profile error')
        for k in (0, 5, 10, 15, 20, 23):
            print('%4d %20.6g %16.6g %18.6g' % (
                TIMES[k], values['radius'][k], values['base'][k], values['error'][k]))
        check = metrics(solve(x0, a, v, tol=5.e-14))
        print('  change in fitted pair rate, tighter tolerance %.3g' %
              abs(values['pair_rate']-check['pair_rate']))
        assert values['drift'] < 1e-9
        assert abs(values['pair_rate']-LAMBDA/2) < .01
        assert values['error'][-1] < .1


def controls():
    """Check the exceptional orbit with incommensurate rotations and a simple-top counterexample."""
    j = np.array([[0., -1.], [1., 0.]])
    v = block_diag(np.eye(2), -np.eye(2)+j, -np.eye(2)+np.sqrt(2.)*j)
    x0 = np.zeros((2, 6))
    x0[0, 0] = 1.
    x0[1, 0] = -.5
    x0[1, [2, 4]] = np.sqrt(3./8.)
    times = np.arange(0., 10.1, .1)
    x = solve(x0, np.zeros_like(v), v, times)
    exact = np.repeat(x0[None, :, :], len(times), axis=0)
    for k, freq in ((2, 1.), (4, np.sqrt(2.))):
        phi = .5*freq*times
        exact[:, 1, k:k+2] = np.sqrt(3./8.)*np.column_stack([np.cos(phi), np.sin(phi)])
    err = np.max(norm(exact-x, axis=2))
    print("  quasiperiodic orbit, maximum sampled error on [0,10] %.3g" % err)
    assert err < 1.e-9

    v = np.diag([1., .4, -.1])
    x0 = np.array([[1., .07, .08], [-1., .11, -.05]])
    x0 /= norm(x0, axis=1, keepdims=True)
    x = solve(x0, 2.*np.eye(3), v)
    gap = norm(x[-1, 1]-x[-1, 0])
    print("  simple leading eigenvalue, final distance %.12f" % gap)
    assert gap > 1.99

if __name__ == '__main__':
    np.set_printoptions(precision=7, suppress=True)
    print("Random initial directions")
    run_cases(False)
    print("First three projected directions form a triangle")
    run_cases(True)
    print('Analytical controls')
    controls()
