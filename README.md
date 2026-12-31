# Erdős Problem #544 — Lean 4 Partial Formalization (Ramsey Extension, Blocker Frontier & Edge Surgery)

Self-contained Lean 4 (`v4.37.1` + Mathlib) partial formalization for Erdős Problem #544.

## Verified Scope (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

- **Modules:** 16 Lean 4 modules (405 theorems and lemmas)
- **Summary:** Formalizes Ramsey extension profiles, deficit profiles, maximal covers, edge surgery, tight exchange, fractional barriers, blocker frontiers, completion resilience/separation, and an explicit open-obligation frontier for R(3, k+1) - R(3, k).
- **Status:** `PARTIAL` — establishes verified Lean 4 structural machinery and partial reductions; does not claim a full settlement of Erdős Problem #544.

## Verification

```bash
lake build
```
