import Mathlib

/-!
# Erdős–Dushnik–Miller theorem — statement A (Noether)

Source (Wikipedia, "Erdős–Dushnik–Miller theorem", first sentence; Dushnik–Miller 1941, Thm 5.22):
> every infinite graph contains either a countably infinite independent set, or a clique with
> the same cardinality as the whole graph.
-/

universe u

namespace TuriMath.ErdosDushnikMiller.A

open Cardinal

/-- **Erdős–Dushnik–Miller theorem** (graph form, `κ → (κ, ℵ₀)²`).

Mapping from the source quote to the Lean:
* "every … graph" — `∀ (V : Type u) (G : SimpleGraph V)`: a simple undirected graph (no loops,
  no multi-edges) on an arbitrary vertex type, in an arbitrary universe `u`, so no bound on the
  cardinality.
* "infinite" — `Infinite V`: the vertex set is infinite.
* "contains … a countably infinite independent set" — `∃ s : Set V, G.IsIndepSet s ∧ #s = ℵ₀`:
  a set of vertices, no two distinct of which are adjacent, of cardinality exactly `ℵ₀`.
* "either … or" — `∨`, inclusive (issue notes).
* "a clique with the same cardinality as the whole graph" —
  `∃ s : Set V, G.IsClique s ∧ #s = #V`: a set of vertices, every two distinct of which are
  adjacent, whose cardinality equals that of the vertex set.

Choices: `Cardinal.mk` for both sizes (exact equality, not `≤`/`≥`); Mathlib's `IsIndepSet` and
`IsClique` (both quantify over distinct pairs only); the graph form, not an ordered-pair partition
(issue notes). -/
def Statement : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), Infinite V →
    (∃ s : Set V, G.IsIndepSet s ∧ #s = ℵ₀) ∨
    (∃ s : Set V, G.IsClique s ∧ #s = #V)

/-! ## Sanity section

The only hypothesis is `Infinite V` (plus an arbitrary graph `G`). It can hold: -/

/-- The hypotheses can hold together: an infinite vertex type with a graph on it. -/
example : ∃ (V : Type) (_ : SimpleGraph V), Infinite V :=
  ⟨ℕ, ⊥, inferInstance⟩

/-- In every universe too. -/
example : ∃ (V : Type u) (_ : SimpleGraph V), Infinite V :=
  ⟨ULift.{u} ℕ, ⊤, inferInstance⟩

/-- Both conclusion shapes are attainable (so neither disjunct is vacuous): in the empty graph on
`ℕ`, `Set.univ` is a countably infinite independent set. -/
example : ∃ s : Set ℕ, (⊥ : SimpleGraph ℕ).IsIndepSet s ∧ #s = ℵ₀ :=
  ⟨Set.univ, fun _ _ _ _ _ h => h, by simp⟩

/-- … and in the complete graph on `ℕ`, `Set.univ` is a clique of full cardinality. -/
example : ∃ s : Set ℕ, (⊤ : SimpleGraph ℕ).IsClique s ∧ #s = #ℕ :=
  ⟨Set.univ, fun _ _ _ _ h => h, by simp⟩

end TuriMath.ErdosDushnikMiller.A
