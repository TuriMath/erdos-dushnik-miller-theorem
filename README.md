# Erdős–Dushnik–Miller theorem

Every infinite graph contains either a countably infinite independent set or a clique of the same cardinality as the whole graph (the partition relation `κ → (κ, ℵ₀)²`). The Lean statement holds in every universe.

**Source:** Wikipedia, "Erdős–Dushnik–Miller theorem"; B. Dushnik and E. W. Miller, "Partially ordered sets", Amer. J. Math. 63 (1941) 600–610, Thm 5.22 (credited to Erdős).
**Status:** verified, Tier 3.

## What is checked

`Theorems/ErdosDushnikMiller/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Mathlib has no partition calculus, so everything is proved from cardinal arithmetic and cofinality, by strong induction on the cardinal. **Regular case:** a maximal clique from Zorn's lemma, plus regularity. **Singular case:** either a bounded-degree level set of full size (using a maximal clique count) or a transfinite chain of length `cof κ` built with the induction hypothesis. Non-neighbour dependent choice gives an infinite independent set otherwise.

Main Mathlib lemmas: `zorn_subset`, `Cardinal.mul_lt_of_lt`, `Cardinal.mk_iUnion_le`, `Cardinal.card_iUnion_lt_iff_forall_of_isRegular`, `Cardinal.iSup_lt_of_lt_cof_ord`, `Ordinal.exists_ord_cof_eq`, `Cardinal.IsSingular`, `WellFounded.fix_eq`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
