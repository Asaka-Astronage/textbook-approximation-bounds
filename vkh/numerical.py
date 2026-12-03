"""Physical BVP, grid, and independent-tolerance peak search (double precision)."""
import argparse
import csv
import ctypes
from pathlib import Path

import numpy as np
from scipy.integrate import solve_bvp
from scipy.optimize import brentq, minimize


def phi(z):
    if z < 0.002:
        return 1 + z*z*(1/3 - z*z/45 + 2*z**4/945)
    return z/np.tanh(z)


def frozen(H, q):
    # z stays well conditioned even as E approaches 1+q.
    z = brentq(lambda s: phi(s)-1 + q*((s/H)**2-1), 0, H,
               xtol=1e-15, rtol=9e-16)
    return z, phi(z)


def compute(H, q, tol, return_profile=False):
    z, V = frozen(H, q)
    # The A layer is near 0, the reaction front and the B layer can be near 1.
    grid = np.linspace(0, 1, 45)
    front = 1/(1+q)
    scale = (q/(H*H*(1+q)))**(1/3)
    offsets = scale*np.geomspace(0.01, 15, 22)
    x = np.unique(np.clip(np.r_[grid, grid**4, 1-grid**4,
                                front+offsets, front-offsets], 0, 1))
    x = x[np.r_[True, np.diff(x) > 2e-12]]
    x[-1] = 1.
    if H < 12 and .05 < q < 10:
        x = np.linspace(0, 1, 65)
    if z < 0.001:
        a = 1-x
        ap = -np.ones_like(x)
    else:
        den = -np.expm1(-2*z)
        a = np.exp(-z*x)*(-np.expm1(-2*z*(1-x)))/den
        ap = -z*np.exp(-z*x)*(1+np.exp(-2*z*(1-x)))/den
    b = np.clip((z/H)**2+(a-1+V*x)/q, 0, 1)
    bp = np.maximum((ap+V)/q, 0)
    if H > 3*(1+q) and q < 5:
        b = np.exp(-(2*H/(3*np.sqrt(q)))*(1-x)**1.5)
        bp = H/np.sqrt(q)*np.sqrt(1-x)*b
        a = np.maximum(1-(1+q)*x+q*b, 0)
        ap = np.minimum(-(1+q)+q*bp, 0)

    def f(x, y):
        r = H*H*y[0]*y[2]
        return np.array([y[1], r, y[3], r/q])

    def jac(x, y):
        J = np.zeros((4, 4, x.size))
        J[0, 1] = J[2, 3] = 1
        J[1, 0], J[1, 2] = H*H*y[2], H*H*y[0]
        J[3] = J[1]/q
        return J

    def bc(l, r):
        return np.array([l[0]-1, l[3], r[0], r[2]-1])

    sol = solve_bvp(f, bc, x, np.array([a, ap, b, bp]), fun_jac=jac,
                    tol=tol, max_nodes=18000)
    E = -sol.y[1, 0]
    if not sol.success or min(sol.y[0].min(), sol.y[2].min()) < -max(1e-8, tol):
        raise ValueError((H, q, sol.message, sol.y[0].min(), sol.y[2].min()))
    if return_profile:
        return E, V, (E-V)/E, z, (sol.x, sol.y[0], sol.y[1])
    return E, V, (E-V)/E, z


def peak(tol):
    def obj(v):
        H, q = np.exp(v)
        return -compute(H, q, tol)[2]
    result = minimize(obj, np.log([5., 2.]), method="Nelder-Mead",
                      options=dict(xatol=2e-7, fatol=3e-15))
    assert result.success
    H, q = np.exp(result.x)
    print('peak H, q, E, V, rho, z:', H, q, *compute(H, q, tol), flush=True)


def grid():
    # Include q close to zero as well as the exact upper endpoint requested.
    qs = np.unique(np.r_[1e-8, 1e-6, 1e-4, np.geomspace(.001, 9999, 39), 1, 2, 3, 5])
    hs = np.unique(np.r_[np.geomspace(.01, 1000., 43), 1., 3., 5., 10.])
    lib = ctypes.CDLL(str(Path(".build/grid_certify.so").resolve()))
    certify = lib.grid_certificate
    array = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1, flags="C_CONTIGUOUS")
    certify.argtypes = [ctypes.c_double]*4 + [ctypes.c_int] + [array]*4
    certify.restype = ctypes.c_int
    with Path("grid.csv").open("w", newline="") as dest:
        writer = csv.writer(dest)
        writer.writerow(["Ha", "q", "E", "E_V", "rho", "error_indicator", "method", "E_lo", "E_hi", "V_lo", "V_hi", "rho_lo", "rho_hi"])
        for H in hs:
            for q in qs:
                z, V = frozen(H, q)
                cap = 1+q
                # b(0) <= sech(H/(2 sqrt(2q) Ei)); see the report.
                width = min(cap-V, 2*q*np.exp(-H/(2*np.sqrt(2*q)*cap)))
                if width <= 2e-12*cap:
                    method = "saturation bound"
                    profile = [np.empty(0)]*3
                    E = cap - max(0., width)/2
                    rho = (E-V)/E
                    err = max(0., width)/E + 2e-15
                else:
                    method = "BVP"
                    sol = compute(H, q, 2e-6)
                    E, V, rho, z, profile = compute(H, q, 2e-8, True)
                    err = abs(sol[2]-rho)
                bounds = np.empty(6)
                arrays = [np.ascontiguousarray(col) for col in profile]
                if certify(H,q,E,z,len(arrays[0]),*arrays,bounds) != 0:
                    raise RuntimeError(("invalid certificate", H,q))
                writer.writerow((H, q, E, V, rho, err, method, *bounds))
            dest.flush()
            print('finished Ha', H, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["grid", "peak"])
    mode = parser.parse_args().mode
    if mode == "peak":
        for tol in [1e-7, 2e-10]:
            peak(tol)
    else:
        grid()
