#!/usr/bin/env python3
"""
Check for which m in 1..60 ALL prime factors of m!+1 are congruent to 1 (mod m).

Statement under test (Lean):
  ∀ ε > 0, ∃ X0, ∀ x ≥ X0, ∃ S : Finset ℕ,
    (∀ m ≤ x, (∀ p prime, p ∣ m.factorial + 1 → p ≡ 1 [MOD m]) → m ∈ S) ∧ |S| ≤ ε·x

i.e. the set { m : every prime p | m!+1 satisfies p ≡ 1 (mod m) } has natural density 0.
"""
import math
import random

MAX_M = 60


# ---------------- factorization backends ----------------

def _make_sympy_factor():
    import sympy

    def factorize(n):
        return dict(sympy.factorint(n))

    return factorize


def _miller_rabin(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho(n):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    while True:
        c = random.randrange(1, n)

        def f(v):
            return (v * v + c) % n

        x = y = random.randrange(2, n)
        d = 1
        while d == 1:
            x = f(x)
            y = f(f(y))
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def _factor_rec(n, out):
    if n == 1:
        return
    if _miller_rabin(n):
        out[n] = out.get(n, 0) + 1
        return
    d = _pollard_rho(n)
    _factor_rec(d, out)
    _factor_rec(n // d, out)


def _make_rho_factor():
    SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)

    def factorize(n):
        out = {}
        for p in SMALL:
            while n % p == 0:
                out[p] = out.get(p, 0) + 1
                n //= p
        if n > 1:
            _factor_rec(n, out)
        return out

    return factorize


try:
    factorize = _make_sympy_factor()
    BACKEND = "sympy"
except ImportError:
    factorize = _make_rho_factor()
    BACKEND = "self-written Pollard rho + Miller-Rabin"

print(f"backend: {BACKEND}; scanning m = 1..{MAX_M}")
print()
print(f"{'m':>3} | {'omega(m!+1)':>11} | all p ≡ 1 (mod m)? | factorization of m!+1")
print("-" * 84)

qualifying = []
for m in range(1, MAX_M + 1):
    f = math.factorial(m) + 1
    fac = factorize(f)
    primes = sorted(fac)
    # m = 1: everything is ≡ 1 (mod 1); handled by comparing with 1 % m == 0
    ok = all(p % m == 1 % m for p in primes)
    omega = sum(fac.values())
    if ok:
        qualifying.append(m)
    fact_str = " x ".join(
        (f"{p}^{e}" if e > 1 else str(p)) for p, e in sorted(fac.items())
    )
    print(f"{m:>3} | {omega:>11} | {'YES' if ok else 'no':>17} | {fact_str}")

print("-" * 84)
print(f"qualifying m (1..{MAX_M}): {qualifying}")
print(f"count: {len(qualifying)}")

if qualifying:
    print("\nfactorizations of qualifying m:")
    for m in qualifying:
        f = math.factorial(m) + 1
        fac = factorize(f)
        print(
            f"  {m}!+1 = {f} = "
            + " x ".join(
                (f"{p}^{e}" if e > 1 else str(p)) for p, e in sorted(fac.items())
            )
        )
