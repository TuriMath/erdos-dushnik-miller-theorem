import Mathlib

/-!
# Erdős–Dushnik–Miller theorem: statement B (Gauss)

Source (Wikipedia, "Erdős–Dushnik–Miller theorem", first sentence; Dushnik–Miller 1941, Thm 5.22):

> every infinite graph contains either a countably infinite independent set, or a clique
> with the same cardinality as the whole graph.

This version is deliberately elementary: both "sizes" are phrased as injections rather than
as `Cardinal.mk` equalities.

Mapping, one line per part of the quote:
* "every infinite graph"            ↦ `∀ (V : Type) [Infinite V] (G : SimpleGraph V)`
                                      (simple undirected graph on an infinite vertex type,
                                      of any cardinality in `Type`)
* "a countably infinite independent set"
                                    ↦ `∃ f : ℕ → V, Injective f ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)`
                                      (the image of an injective `ℕ`-sequence: a set of size
                                      exactly `ℵ₀`, no two distinct members adjacent)
* "either … or"                     ↦ `∨` (inclusive)
* "a clique with the same cardinality as the whole graph"
                                    ↦ `∃ g : V → V, Injective g ∧ ∀ x y, x ≠ y → G.Adj (g x) (g y)`
                                      (the image of an injection from the whole vertex type:
                                      a subset of `V` that `V` injects into, so its size equals
                                      `#V`; every two distinct members adjacent)
-/

namespace TuriMath.ErdosDushnikMiller.B

/-- Every infinite simple graph has a countably infinite independent set (the image of an
injective sequence `ℕ → V` with no edges between distinct terms) or a clique of the same
cardinality as the vertex set (the image of an injection `V → V` whose distinct values are
pairwise adjacent). -/
def Statement : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V),
    (∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) ∨
    (∃ g : V → V, Function.Injective g ∧ ∀ x y, x ≠ y → G.Adj (g x) (g y))

/-! ## Sanity section -/

section Sanity

/-- The hypotheses can all hold at once: an infinite vertex type with a graph on it. -/
example : ∃ (V : Type) (_ : Infinite V), Nonempty (SimpleGraph V) :=
  ⟨ℕ, inferInstance, ⟨⊥⟩⟩

/-- Uncountable vertex sets are allowed too. -/
example : ∃ (V : Type) (_ : Infinite V), ¬ Countable V ∧ Nonempty (SimpleGraph V) :=
  ⟨ℝ, inferInstance, fun _ => Cardinal.not_countable_real Set.countable_univ, ⟨⊥⟩⟩

/-- Concrete case 1: the empty graph on `ℕ`. Left disjunct, `f = id`: e.g. 0 and 1 are not
adjacent. -/
example : (∃ f : ℕ → ℕ, Function.Injective f ∧
    ∀ i j, i ≠ j → ¬ (⊥ : SimpleGraph ℕ).Adj (f i) (f j)) :=
  ⟨id, Function.injective_id, fun _ _ _ h => h⟩

/-- Concrete case 2: the complete graph on `ℝ` (uncountable). Right disjunct, `g = id`: a
clique of size `#ℝ`. -/
example : (∃ g : ℝ → ℝ, Function.Injective g ∧
    ∀ x y, x ≠ y → (⊤ : SimpleGraph ℝ).Adj (g x) (g y)) :=
  ⟨id, Function.injective_id, fun _ _ h => h⟩

/-- Concrete case 3: on `ℕ`, join two distinct numbers iff both are even. The odd numbers
`1, 3, 5, …` give the left disjunct: e.g. 3 and 5 are not both even, so not adjacent. -/
def evenGraph : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ Even a ∧ Even b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel evenGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ Even a ∧ Even b))

example : ¬ evenGraph.Adj 3 5 := by decide
example : evenGraph.Adj 2 4 := by decide

example : ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i j, i ≠ j → ¬ evenGraph.Adj (f i) (f j) :=
  ⟨fun i => 2 * i + 1, fun a b h => by simpa using h, fun i _ _ h => by
    obtain ⟨_, he, _⟩ := h
    exact (Nat.not_even_two_mul_add_one i) he⟩

/-- The right disjunct genuinely asks for full size: in `evenGraph` the evens form an infinite
clique, and `n ↦ 2n` injects all of `ℕ` into it. -/
example : ∃ g : ℕ → ℕ, Function.Injective g ∧ ∀ x y, x ≠ y → evenGraph.Adj (g x) (g y) :=
  ⟨fun n => 2 * n, fun a b h => by simpa using h, fun x y hxy =>
    ⟨by simp only; omega, even_two_mul x, even_two_mul y⟩⟩

/-- The left disjunct really needs an infinite set: on a finite type there is no injective
`ℕ`-sequence (so the "countably infinite" part is not vacuous). -/
example : ¬ ∃ f : ℕ → Fin 3, Function.Injective f :=
  fun ⟨_, hf⟩ => not_injective_infinite_finite _ hf

end Sanity

end TuriMath.ErdosDushnikMiller.B
