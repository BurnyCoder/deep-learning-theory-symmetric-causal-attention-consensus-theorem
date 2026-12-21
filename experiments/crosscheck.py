"""Cross-check the paper's numerical examples and Table 1.

Use a separate, row-by-row implementation of equation (1) with RK45 and
the analytic solutions in §2.2 and guide/01-start.md. The six cases share
the input generator with check_attention.py. Errors are sampled diagnostics,
not rigorous bounds. Run from the repository root with requirements.txt.
"""
from pathlib import Path
import platform
import re

import numpy as np
from numpy.linalg import norm
import scipy
from scipy.integrate import solve_ivp
from scipy.linalg import block_diag, expm
from scipy.stats import linregress

import check_attention as run

ROOT = Path(__file__).resolve().parents[1]


def reference(x0, a, v, times):
    """Use column vectors and the unit-sphere formula without radial division."""
    def derivative(_, flat):
        x = flat.reshape(x0.shape)
        rows = []
        for i, current in enumerate(x):
            prefix = x[:i+1].T
            weights = np.exp(current @ a @ prefix)
            pull = v @ (prefix @ weights) / sum(weights)
            rows.append(pull - (current @ pull) * current)
        return np.array(rows).ravel()

    ode = solve_ivp(derivative, (0., times[-1]), x0.ravel(), method="RK45",
                    rtol=2e-13, atol=2e-15, t_eval=times)
    if not ode.success:
        raise RuntimeError(ode.message)
    return ode.y.T.reshape(len(times), *x0.shape)


def max_distance(x, y):
    return norm(x-y, axis=-1).max()


def check_example():
    # Chapter 1. c' = (1-c²)/2, r = (1-c)/(1+c) = exp(-t).
    t = np.linspace(0., 10., 101)
    r = np.exp(-t)
    exact = np.column_stack(((1-r)/(1+r), 2*np.sqrt(r)/(1+r)))
    result = run.solve(np.eye(2), np.zeros((2, 2)), np.eye(2), times=t)
    error = max_distance(result[:, 1], exact)
    print(f"Two-token solution, maximum sampled error {error:.3g}")
    if error > 1e-10:
        raise ValueError("Chapter 1 example")


def check_cases():
    # Read the displayed table independently of the output formatting in results.txt.
    tex = (ROOT / 'paper/causal-attention.tex').read_text(encoding="utf-8")
    table = re.findall(r"^\s*(Random|Triangle)?\s*&\s*(Symmetric|Jordan|Rotating)"
                       r"\s*&\s*([.\d]+)\s*&\s*([.\d]+)\s*&\s*([.\d]+)\s*&\s*([.\d]+)", tex, re.M)
    if len(table) != 6:
        raise ValueError("Expected six data rows in Table 1")
    t = np.arange(0., 47., 2.)
    np.testing.assert_array_equal(run.TIMES, t)
    for index, (label, block, *printed) in enumerate(table):
        if label != {0: "Random", 3: "Triangle"}.get(index, ""):
            raise ValueError("Unexpected initialization label")
        name, b = list(run.MATRICES.items())[index % 3]
        if name.lower() != block.lower():
            raise ValueError("Unexpected value block")
        v = block_diag(np.eye(2), b)
        start, a = run.initial_data(index >= 3)
        path = run.solve(start, a, v)
        alt = reference(start, a, v, t)
        first = np.array([expm(s*v) @ start[0] for s in t])
        first /= norm(first, axis=1, keepdims=True)
        if index == 3:
            # Figure 1 uses this run. Check its scales and both quoted distances.
            np.testing.assert_allclose([norm(path[-1, 0]-path[-1, 1]), max_distance(path[-1], np.eye(6)[0])],
                                       [5.8e-10, 5.7e-5], rtol=.01, atol=0)
            for x in path[np.isin(t, [10, 20, 46])]:
                d = x-x[0]
                signed = d @ d[1] / (d[1] @ d[1])
                if not np.all((-.2 < signed) & (signed < 6.3)):
                    raise ValueError("Figure 1 would clip signed projections")
        leader_error = max_distance(path[:, 0], first)
        method_error = max_distance(path, alt)
        if max(leader_error, method_error) > 1e-9:
            raise ValueError(f"Trajectory discrepancy in {block}")

        xi = np.r_[start[0, :2] / norm(start[0, :2]), np.zeros(4)]
        pair = np.array([norm(x[1]-x[0]) for x in path])
        radius = np.array([max(norm(row-xi) for row in x) for x in path])

        def rate(y):
            return -linregress(t[-7:], np.log(y[-7:])).slope

        end = path[-1]
        discrepancy = max(norm(x-end[0]-i*(end[1]-end[0])) for i, x in enumerate(end)) / pair[-1]
        prediction = min(.5, 1-max(np.linalg.eigvals(b).real))
        numbers = [rate(pair), rate(radius), prediction, discrepancy]
        for x, expected in zip(numbers, printed):
            unit = 10. ** (-len(expected.split(".")[1]))
            if not np.isfinite(x) or abs(float(expected)-x) > unit/2:
                raise ValueError(f"{block} expected {expected}, computed {x}")
        tighter = run.solve(start, a, v, tol=5e-14)
        change = abs(rate(pair)-rate(norm(tighter[:, 1]-tighter[:, 0], axis=1)))
        drift = abs(norm(path, axis=2)-1).max()
        if drift >= 2e-13 or change >= 2e-7:
            raise ValueError("Check the platform-specific diagnostics reported in §7")
        print(f"{index+1} {block:9}  {leader_error:.3g}  {method_error:.3g}  "
              f"{drift:.3g}  {change:.3g}  OK")


if __name__ == "__main__":
    print(f"Python {platform.python_version()}, NumPy {np.__version__}, SciPy {scipy.__version__}")
    check_example()
    print("Table 1 row, block, leader error, RK45 difference, norm drift, pair rate change, rounding")
    check_cases()
