# ProofMesh unsolved nodes (csz2301) — package for subagent work

Lean 4.36.0 + Mathlib. Compile with:
`lean.exe <file>` with LEAN_PATH = all `.lake/build/lib/lean` dirs under
`C:\Users\TB16p\Documents\goldbach-work-2026-12-07-11-41-01\goldbach-work\lean\.lake\packages`.

## 1. b966 — Goldbach regularity lemma (PARTIAL, closest to done)
File: `b966-regularity.lean` (from p811.lean).
Statement: ∃ N0, ∀ n ≥ N0, Even n → ∀ c : Sym2 (Fin (6n+1)) → Fin 6,
  (∀ v, ∀ i, ncard {e | e ∈ ⊤.adj v, c e = i}) — every vertex has exactly n incident
  edges of each of the 6 colors (6-part Goldbach decomposition).
Status: core induction `hN` compiles clean. BLOCKED at `hNf`: bridge between
`Set.ncard {e : Sym2 (Fin (6n+1)) | ...}` and `Finset.card (filter ...)`.
Tried and failed: `rw [← Set.ncard_coe_finset]`, `Set.ext`, `le_antisymm`,
`Set.ncard_eq_toFinset_card'`, defeq unification mismatches. Next idea: state the
helper in pure Finset form (avoid Set.ncard entirely), or use
`Finset.card_filter` + `Finset.coe_sort` conversions stepwise; also consider
`Set.toFinset` on the filtered set with a subsingleton-free membership proof.

## 2. 5468 — totient iteration (TRUE, decomposition found)
Statement: ∀ a s, 0 < a → Even a → a % 4 = 2 → 3 ≤ s →
  ((fun n => n + Nat.totient n)^[s]) a ≠ 2 * a.
Key facts: orbit strictly increasing (totient_pos). Empirically f^[3](a) > 2a always.
Descent lemma: f(x) = 2N ⟹ x = 1 (N=1) ∨ x = 2y with y even and f(y) = N ∨ y odd
and y + φ(y)/2 = N (uses φ(2y) = φ y for odd y; φ(2y) = 2 φ y for even y —
Mathlib: totient_two_mul_of_odd / totient_two_mul_of_even).
Feeding f^[3](a) = 2a through two levels gives chains a = y + φ(y)/2,
y = v + φ(v)/2, f(a) = 2v with parity constraints φ(·) ≡ 2 (mod 4); chains
strictly decrease so descent alone gives no contradiction; mod-4 constraints at
the bottom are needed. Naive bound φ(m) + φ(M) ≥ 2m FAILS (m = 15015).
Suggested route: prove f^[3](a) > 2a by induction on a's 2-adic structure, or a
cleaner invariant: for a ≡ 2 (mod 4), f^[k](a) mod 4 ∈ {2, 0} with 0-phase
non-decreasing v_2; target: f^[3](a) ≡ 0 (mod 4) AND 2a needs f^[2](a) = 2a −
φ(f^[2](a)) with φ(·) ≡ 2 (mod 4) forcing f^[2](a) ≡ 2·odd — contradiction
with v_2 growth. Formalize the descent lemma first (Finset/induction on even x).

## 3. Research-level (statements only, for the record)
- Ramsey R(3,k) sharp constant (upper and lower micro-nodes): Kim/Shearer
  leave constant open; flag-algebra territory.
- Ordinal infinite Ramsey (ray or independent set of order type α under
  cardinal/regularity hypotheses): transfinite compactness needed.
- Turán (3,4) theorem: ex_3(n, K4^3) = (5/9 + o(1)) C(n,3) — Razborov flag
  algebras.
- Analytic gaps node (∃ C, √n ≤ Cm, filtered structure): large-sieve family.
- a0fed container lemma: needs Behrend; research-level.
- p374 micro-node: statement `IsSquare (x^2 * P) ↔ IsSquare P` is FALSE as
  written (x = 0, P = 2 counterexample; IsSquare 0 = True). Needs x ≠ 0
  hypothesis; then provable via Nat.sqrt mul lemmas (Nat.sqrt_mul' etc.).

## Proven and submitted elsewhere
- erdos142 micro-node: full Lean proof at github.com/csz-2301/erdos142-proof
  (commit 6c4285c); ProofMesh submission failed (lease expiry + signature
  format), node now closed.
