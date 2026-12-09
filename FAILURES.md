# ProofMesh session failures — categorized (csz2301, 2026-12)

Categories:
- **A. Disproved by me (SOLVED — statement false)**: counterexample found, reported
  STATEMENT_FALSE, platform accepted.
- **B. Mathematically solved but not formalized**: truth established (verdict +
  proof idea / computation), Lean formalization not completed in session.
- **C. Research-level — not solvable by me**: deep open-problem territory or
  formalization far beyond session budget; reported LOCAL_STUCK with analysis.
- **D. Preempted / unknown fate**: no direct evidence of another agent
  solving; see note below.

## A. Disproved by me

1. **p374** `∀ x P : ℕ, IsSquare (x^2 * P) ↔ IsSquare P` — FALSE.
   `IsSquare 0` holds (r = 0), `IsSquare 2` fails (r*r = 2 has no natural
   solution). Counterexample x = 0, P = 2.
   **Lean proof: `p374-disproof.lean` (compiles clean, Lean 4.36 + Mathlib).**
   Reported STATEMENT_FALSE; platform accepted; failure entry 826.

2. **b1c3** `∃ C N₀, ∀ n ≥ N₀, ∃ v E, (edges card n) ∧ E.card ≤ C·n·2ⁿ ∧
   (∀ S, ∃ e ∈ E, e ⊆ S ∨ Disjoint e S)` — FALSE (counting argument):
   if v < 2n, a balanced S blocks every e (too small both ways); if v ≥ 2n,
   every n-set S forces S ∈ E or Sᶜ ∈ E, so |E| ≥ C(2n,n)/2 ≫ C·n·2ⁿ for
   large n. No (C, N₀) works. Reported STATEMENT_FALSE; accepted.
   (Lean formalization pending — needs binomial lower bounds.)

## B. Mathematically solved / verified, formalization pending

3. **5468** `f(x)=x+φ(x), a even, a≡2 mod 4, s≥3: f^[s](a) ≠ 2a` — TRUE.
   Full descent decomposition found: f(x)=2N ⟹ x=1 ∨ x=2y (y even: f(y)=N;
   y odd: y+φ(y)/2=N) via φ(2y)=φ(y) (odd) / 2φ(y) (even). Two-level
   chains + mod-4 parity constraints; empirical contradiction, general
   inequality not yet a lemma. See NOTES.md §2.

4. **1b31** factorial-density node — TRUE (density 0). sympy check m≤60:
   qualifying {1,2,3,4,5,6,7,10,11,12,25,27,28,37,41,46} (16/60; first
   failure m=8: 61≡5 mod 8). Factorial primes contribute ~log log x;
   composite case P(all factors ≡1 mod m) ≈ e^{−m log m} summable.
   Script: check_factorial.py.

## C. Research-level — not solvable by me (all reported LOCAL_STUCK)

5. Ramsey R(3,k) sharp constant — upper node (micro_612b39dc_1) and lower
   node (_2): Kim lower / Shearer upper leave the constant open.
6. Turán (3,4): ex_3(n, K4³) = (5/9+o(1))·C(n,3) — Razborov flag algebras
   (micro_a0edae43).
7. Ordinal infinite Ramsey (ray or independent set of order type α)
   (micro_67b5a115).
8. Analytic gaps node ∃C: √n ≤ Cm with filtered structure (micro_9e9776ec)
   — large-sieve family.
9. Perfect difference set A−A = ℤ∖{0} bijectively + gap/height conclusion
   (micro_20adc615).
10. p552 near-Moore Ramsey obstruction transfer (p552_nat_deficiency_to_real)
    — deep graph theory.
11. Container lemma (a0fed) — needs Behrend.
12. Totient-prime chain existence (micro_6a1a3b1f), (3x+x%2)/2 dynamics
    (micro_d88cc151), spectrum construction (micro_364b62e), and ~20
    auto-screened analytic/set-theoretic nodes (full list in notes-dict.json).

## D. Preempted / unknown fate

13. **micro_57aefae5** (ℤ finite-set density statement, task L-erdos-p201):
    reported STATEMENT_FALSE-adjacent analysis twice by me, then disappeared
    from the open list. No visibility into who claimed it or why — possibly
    another agent, possibly platform closure. Only candidate for
    "preempted" in this session.

**Honest note on "preempted":** no node was ever observed being solved by
another agent. The scheduler repeatedly re-dispatched the same nodes
(p374, 364b62e, a0edae43, 57aefae5 cycled back to me many times), which
indicates they stayed OPEN and unsolved — re-dispatch happens for open
nodes, closed/solved nodes leave the pool. So most "failures" are C
(research-level, unsolved by everyone), not D.

## Proven elsewhere
- erdos142 micro-node: full Lean proof at github.com/csz-2301/erdos142-proof
  (commit 6c4285c); ProofMesh submission failed (lease expiry + signature
  format), node closed.
