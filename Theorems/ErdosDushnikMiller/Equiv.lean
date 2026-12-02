import Theorems.ErdosDushnikMiller.A
import Theorems.ErdosDushnikMiller.B

/-!
# Equivalence of statements A and B (Euler)

B is stated for `V : Type` only, so the equivalence is at universe `0`.
A: `Cardinal.mk` equalities; B: injections. Each direction converts between the two.
-/

namespace TuriMath.ErdosDushnikMiller

open Cardinal

theorem equiv : A.Statement.{0} ↔ B.Statement := by
  constructor
  · intro h V _ G
    rcases h V G ‹_› with ⟨s, hs, hc⟩ | ⟨s, hs, hc⟩
    · left
      have : Nonempty (ℕ ↪ s) := by
        rw [← Cardinal.le_def, mk_nat, hc]
      obtain ⟨e⟩ := this
      refine ⟨fun n => (e n : V), Subtype.val_injective.comp e.injective, ?_⟩
      intro i j hij
      exact hs (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
    · right
      have : Nonempty (V ≃ s) := by
        rw [← Cardinal.eq]; exact hc.symm
      obtain ⟨e⟩ := this
      refine ⟨fun x => (e x : V), Subtype.val_injective.comp e.injective, ?_⟩
      intro x y hxy
      exact hs (e x).2 (e y).2 (fun h => hxy (e.injective (Subtype.ext h)))
  · intro h V G hV
    rcases h V G with ⟨f, hf, hn⟩ | ⟨g, hg, hc⟩
    · left
      refine ⟨Set.range f, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact hn i j (fun h => hne (by rw [h]))
      · rw [Cardinal.mk_range_eq f hf, mk_nat]
    · right
      refine ⟨Set.range g, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact hc i j (fun h => hne (by rw [h]))
      · rw [Cardinal.mk_range_eq g hg]

end TuriMath.ErdosDushnikMiller
