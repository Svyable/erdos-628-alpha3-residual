# Erdős 628 α≤3 residual — exchange obstruction core

Exact label: **conditional formulation / obstruction core only.**
This does not prove Erdős–Lovász–Tihany (4,6) for α(G)≤3, does not import
or certify the external unrefereed (4,4)/(4,5) Lean claims
(Lluis Eriksson, airr.science, 2026-12-08, not peer reviewed), and is not
submission-ready.

## Audit summary (statement level, plain-text only)
External definitions read in `TihanyRamsey.lean` / `GallaiCritical.lean`:
`AlphaLe` = every independent Finset has card ≤ α; `HasClique` = `IsNClique`;
`IsSplittable G s t` = disjoint S,T with induced subgraphs not
(s−1)- / (t−1)-colourable. These match Erdős 628 (disjoint subgraphs;
partition is equivalent by extension). The claimed (4,6) reduction leaves
a 9-vertex-critical (K₆,I₄)-free induced subgraph of order 18 or 19;
(5,5) leaves order 17 with K₅, or (K₅,I₄)-free orders ≥20.
External code was **not built or run** here (execution-risk flag on clone);
no claim about its proof validity is made.

## What is proved here (Lean, first principles)
- `colorable_add_of_partition`: partition additivity of colourability.
- `subfamily_not_colorable`: in a 9-colouring of a non-8-colourable graph,
  any nonempty union of F colour classes is not (|F|−1)-colourable.
- `exchange_obstruction_4_6` / `_6_4`: a non-(4,6)-splittable graph with a
  9-colouring satisfies both vertex-exchange obstructions for every
  4- and 6-subfamily.
- `residual_obstruction_package`: the above + colour classes ≤3 under α≤3,
  for the residual predicate (α≤3, K₆-free, non-8-colourable,
  vertex-deletion 8-colourable, order 18/19).

## Wall
No falsifier found; no proof the residual is empty. CEGIS SAT search for a
9-chromatic (K₆,I₄)-free graph on 18 vertices (fixed independent triple +
K₅, δ≥8, blocking clauses from 8-colourings) did not converge:
386 iterations / 1.15M clauses in 60s, neither UNSAT nor a found graph.
That is computational evidence of difficulty only, not a result.
Next flip: prove some exchange move succeeds (using criticality/K₆-free
structure beyond colouring alone), or exhibit a residual graph.

## QA
`lake build` exit 0 (Lean v4.35.0-rc2, Mathlib v4.35.0-rc2);
`#print axioms` = [propext, Classical.choice, Quot.sound] for the three
headline theorems; `python3 checker.py` passes positive (K₉ obstruction),
negative (K₄+K₆ join splittable), boundary (Paley₁₇+2 cones: α=3, ω=5,
χ=8) and degenerate controls, and refuses `python3 -O`.
