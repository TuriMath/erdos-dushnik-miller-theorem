import Mathlib
import Theorems.ErdosDushnikMiller.A

/-!
# Erdős–Dushnik–Miller theorem: proof (Euler)

Proof of `TuriMath.ErdosDushnikMiller.main : A.Statement.{u}` for every universe `u`.

Strategy (strong induction on the infinite cardinal `κ`). Let `B` be a set of size `κ` with no
infinite independent subset, and suppose it has no clique of size `κ`.
* `small_case`: if every vertex of a size-`κ` set `A ⊆ B` has fewer than `κ` non-neighbours in `A`,
  then `A` has a clique of size `κ`. Three cases:
  - `κ` regular (including `ℵ₀`): a maximal clique `C` covers `A` by `C` and the non-neighbours
    of members of `C`; regularity bounds the union (`regular_case`);
  - `κ` singular and some level set `{x | #nonN x < l}` has size `κ`: same maximal-clique count
    (`caseI`);
  - `κ` singular and all level sets are smaller than `κ`: a transfinite chain of length `cof κ`
    of cliques whose non-neighbourhoods stay below `κ`, using the induction hypothesis to
    enlarge at every step (`caseIII`, `chain_exists`, `singular_seq`).
* otherwise every size-`κ` set `A ⊆ B` has a vertex with `κ` non-neighbours in `A`, and dependent
  choice (`exists_indep`) gives an infinite independent set, contradicting the hypothesis.
-/

open Cardinal Set Order Ordinal
universe u


lemma singular_seq {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (g : ι → Cardinal.{u}),
      #ι < κ ∧ (∀ j, g j < κ) ∧ (∀ ν < κ, ∃ j, ν < g j) ∧
      (∀ j : ι, #(Set.Iio j) < κ.ord.cof) := by
  obtain ⟨S, hS, hST⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
  have hcof : Order.cof κ.ord.ToType = κ.ord.cof := Ordinal.cof_toType _
  have hSc : #S = κ.ord.cof := by
    have := congrArg Ordinal.card hST
    rw [Cardinal.card_ord, hcof] at this
    rw [← this]; simp
  have hlt : κ.ord.cof < κ := hκ.cof_ord_lt
  refine ⟨S, inferInstance, inferInstance,
    fun j : S => (Ordinal.typein (α := κ.ord.ToType) (· < ·) j.1).card, hSc ▸ hlt, ?_, ?_, ?_⟩
  · intro j
    exact Cardinal.lt_ord.1 (typein_lt_self (j.1 : κ.ord.ToType))
  · intro ν hν
    have hs : Order.succ ν < κ := hκ.isSuccLimit.succ_lt hν
    have h1 : (Order.succ ν).ord < typeLT κ.ord.ToType := by
      rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.2 hs
    obtain ⟨t, ht⟩ := typein_surj (α := κ.ord.ToType) (· < ·) h1
    obtain ⟨j, hj, htj⟩ := hS t
    refine ⟨⟨j, hj⟩, ?_⟩
    have : (Order.succ ν).ord ≤ Ordinal.typein (α := κ.ord.ToType) (· < ·) j := by
      rw [← ht]
      exact (Ordinal.typein_le_typein (· < ·)).2 (not_lt.2 htj)
    have := Ordinal.card_le_card this
    rw [Cardinal.card_ord] at this
    exact lt_of_lt_of_le (Order.lt_succ ν) this
  · intro j
    have h1 : Ordinal.typein (α := S) (· < ·) j < typeLT S := typein_lt_type _ j
    rw [hST, hcof] at h1
    have h2 := Cardinal.lt_ord.1 h1
    rwa [Ordinal.card_typein] at h2

namespace TuriMath.ErdosDushnikMiller.Pf

variable {V : Type u} (G : SimpleGraph V)

/-- non-neighbours of `x` inside `A` -/
def nonN (A : Set V) (x : V) : Set V := {y | y ∈ A ∧ y ≠ x ∧ ¬ G.Adj x y}

/-- no infinite independent subset of `B` -/
def NoInd (B : Set V) : Prop := ∀ s ⊆ B, G.IsIndepSet s → s.Finite

/-- union of non-neighbours -/
def E (A D : Set V) : Set V := ⋃ c ∈ D, nonN G A c

lemma nonN_subset (A : Set V) (x : V) : nonN G A x ⊆ A := fun _ h => h.1

lemma NoInd.mono {A B : Set V} (h : NoInd G B) (hAB : A ⊆ B) : NoInd G A :=
  fun s hs hi => h s (hs.trans hAB) hi

/-- a maximal clique inside `W ⊆ A` covers `W` with non-neighbours -/
lemma maxclique_cover (A W : Set V) (hW : W ⊆ A) :
    ∃ C ⊆ W, G.IsClique C ∧ W ⊆ C ∪ E G A C := by
  obtain ⟨m, hm⟩ := zorn_subset {C : Set V | C ⊆ W ∧ G.IsClique C} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs => (hc hs).1
    · rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ hxy
      rcases hch.total hs ht with h | h
      · exact (hc ht).2 (h hx) hy hxy
      · exact (hc hs).2 hx (h hy) hxy)
  refine ⟨m, hm.prop.1, hm.prop.2, fun w hw => ?_⟩
  by_cases hwm : w ∈ m
  · exact Or.inl hwm
  · right
    by_contra hcon
    apply hwm
    have : insert w m ⊆ m := by
      apply hm.le_of_ge ⟨insert_subset hw hm.prop.1, ?_⟩ (subset_insert _ _)
      rw [SimpleGraph.isClique_insert]
      refine ⟨hm.prop.2, fun b hb hne => ?_⟩
      by_contra hadj
      apply hcon
      simp only [E, mem_iUnion]
      exact ⟨b, hb, hW hw, hne, fun h => hadj h.symm⟩
    exact this (mem_insert _ _)


lemma card_biUnion_le_of_le {ι α : Type u} (s : Set ι) (t : ι → Set α) (l : Cardinal.{u})
    (h : ∀ i ∈ s, #(t i) ≤ l) : #(⋃ i ∈ s, t i) ≤ #s * l :=
  (mk_biUnion_le t s).trans (mul_le_mul' le_rfl (ciSup_le' fun x => h x x.2))

lemma regular_case {κ : Cardinal.{u}} (hκ : κ.IsRegular) (A : Set V) (hA : #A = κ)
    (hs : ∀ x ∈ A, #(nonN G A x) < κ) : ∃ C ⊆ A, G.IsClique C ∧ #C = κ := by
  obtain ⟨C, hCA, hCl, hcov⟩ := maxclique_cover G A A subset_rfl
  refine ⟨C, hCA, hCl, le_antisymm (hA ▸ mk_le_mk_of_subset hCA) ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hE : #(E G A C) < κ := by
    have : E G A C = ⋃ c : C, nonN G A c := (biUnion_eq_iUnion _ _)
    rw [this, card_iUnion_lt_iff_forall_of_isRegular hκ (by simpa using hlt)]
    exact fun c => hs c (hCA c.2)
  have h1 : #A ≤ #C + #(E G A C) :=
    (mk_le_mk_of_subset (by simpa using hcov)).trans (mk_union_le _ _)
  have := add_lt_of_lt hκ.aleph0_le hlt hE
  rw [hA] at h1
  exact absurd (h1.trans_lt this) (lt_irrefl _)

lemma caseI {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (A : Set V) (l : Cardinal.{u}) (hl : l < κ)
    (hW : #{x | x ∈ A ∧ #(nonN G A x) < l} = κ) : ∃ C ⊆ A, G.IsClique C ∧ #C = κ := by
  set W := {x | x ∈ A ∧ #(nonN G A x) < l} with hWdef
  have hWA : W ⊆ A := fun x hx => hx.1
  obtain ⟨C, hCW, hCl, hcov⟩ := maxclique_cover G A W hWA
  refine ⟨C, hCW.trans hWA, hCl, le_antisymm ?_ ?_⟩
  · exact hW ▸ mk_le_mk_of_subset hCW
  · by_contra hlt
    rw [not_le] at hlt
    have hE : #(E G A C) ≤ #C * l :=
      card_biUnion_le_of_le C _ l fun c hc => (hCW hc).2.le
    have h1 : #W ≤ #C + #(E G A C) := (mk_le_mk_of_subset hcov).trans (mk_union_le _ _)
    have h2 : #C + #(E G A C) < κ :=
      add_lt_of_lt hκ hlt (hE.trans_lt (mul_lt_of_lt hκ hlt hl))
    exact absurd (hW ▸ h1.trans_lt h2) (lt_irrefl _)


/-- dependent choice: if every good set has an element whose non-neighbourhood is good,
there is an infinite independent set inside any good set. -/
lemma exists_indep (Good : Set V → Prop) (hG : ∀ A, Good A → ∃ x ∈ A, Good (nonN G A x))
    (B : Set V) (hB : Good B) : ∃ s ⊆ B, G.IsIndepSet s ∧ s.Infinite := by
  classical
  let X : {A // Good A} → V := fun A => Classical.choose (hG A.1 A.2)
  have hX : ∀ A : {A // Good A}, X A ∈ A.1 ∧ Good (nonN G A.1 (X A)) :=
    fun A => Classical.choose_spec (hG A.1 A.2)
  let a : ℕ → {A // Good A} := fun n =>
    Nat.rec ⟨B, hB⟩ (fun _ A => ⟨nonN G A.1 (X A), (hX A).2⟩) n
  have ha : ∀ n, a (n + 1) = ⟨nonN G (a n).1 (X (a n)), (hX (a n)).2⟩ := fun n => rfl
  have hanti : ∀ n m, n ≤ m → (a m).1 ⊆ (a n).1 := by
    intro n m h
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact (nonN_subset G _ _).trans ih
  let x : ℕ → V := fun n => X (a n)
  have hxa : ∀ n, x n ∈ (a n).1 := fun n => (hX (a n)).1
  have hxB : ∀ n, x n ∈ B := fun n => hanti 0 n (Nat.zero_le _) (hxa n)
  have key : ∀ n m, n < m → x m ≠ x n ∧ ¬ G.Adj (x n) (x m) := by
    intro n m h
    have : x m ∈ (a (n + 1)).1 := hanti (n + 1) m h (hxa m)
    rw [ha] at this
    exact ⟨this.2.1, this.2.2⟩
  have hinj : Function.Injective x := by
    intro n m h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (key n m h').1 h.symm
    · exact (key m n h').1 h
  refine ⟨range x, ?_, ?_, infinite_range_of_injective hinj⟩
  · rintro _ ⟨n, rfl⟩; exact hxB n
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
    have hnm : n ≠ m := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hnm with h' | h'
    · exact (key n m h').2
    · exact fun h => (key m n h').2 h.symm

/-- transfinite recursion producing a chain -/
lemma chain_exists {α ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (T : Set α → Prop)
    (φ : ι → Set α → Prop)
    (hlim : ∀ (j : ι) (F : ι → Set α), (∀ i < j, T (F i)) →
      (∀ i i', i ≤ i' → i' < j → F i ⊆ F i') → T (⋃ i ∈ Set.Iio j, F i))
    (hstep : ∀ j D, T D → ∃ D', D ⊆ D' ∧ T D' ∧ φ j D') :
    ∃ F : ι → Set α, (∀ j, T (F j)) ∧ Monotone F ∧ ∀ j, φ j (F j) := by
  classical
  let step : ι → Set α → Set α := fun j D =>
    if h : T D then Classical.choose (hstep j D h) else D
  let F : ι → Set α := WellFounded.fix (wellFounded_lt (α := ι))
    (fun j rec => step j (⋃ i, ⋃ h : i < j, rec i h))
  have hF : ∀ j, F j = step j (⋃ i, ⋃ _ : i < j, F i) := fun j =>
    WellFounded.fix_eq (wellFounded_lt (α := ι)) _ j
  have main : ∀ j, T (F j) ∧ φ j (F j) ∧ ∀ i < j, F i ⊆ F j := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      have hU : T (⋃ i, ⋃ _ : i < j, F i) := by
        have := hlim j F (fun i hi => (ih i hi).1) (fun i i' hii' hi'j => by
          rcases hii'.eq_or_lt with h | h
          · rw [h]
          · exact (ih i' hi'j).2.2 i h)
        simpa [Set.Iio] using this
      have hs := Classical.choose_spec (hstep j _ hU)
      have hFj : F j = Classical.choose (hstep j _ hU) := by
        rw [hF j]; simp only [step, hU, dite_true]
      rw [hFj]
      refine ⟨hs.2.1, hs.2.2, fun i hi => ?_⟩
      exact fun y hy => hs.1 (mem_iUnion₂.2 ⟨i, hi, hy⟩)
  refine ⟨F, fun j => (main j).1, fun i j hij => ?_, fun j => (main j).2.1⟩
  rcases hij.eq_or_lt with h | h
  · rw [h]
  · exact (main j).2.2 i h


lemma card_biUnion_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {ι α : Type u} (s : Set ι)
    (hs : #s < κ.ord.cof) (t : ι → Set α) (ht : ∀ i ∈ s, #(t i) < κ) :
    #(⋃ i ∈ s, t i) < κ :=
  (mk_biUnion_le t s).trans_lt
    (mul_lt_of_lt hκ (hs.trans_le (Ordinal.cof_ord_le κ))
      (Cardinal.iSup_lt_of_lt_cof_ord hs fun x => ht x x.2))

lemma E_biUnion (A : Set V) {ι : Type u} (s : Set ι) (F : ι → Set V) :
    E G A (⋃ i ∈ s, F i) = ⋃ i ∈ s, E G A (F i) := by
  ext y; simp only [E, mem_iUnion]; constructor
  · rintro ⟨c, ⟨i, hi, hc⟩, hy⟩; exact ⟨i, hi, c, hc, hy⟩
  · rintro ⟨i, hi, c, hc, hy⟩; exact ⟨c, ⟨i, hi, hc⟩, hy⟩

lemma E_union (A D D' : Set V) : E G A (D ∪ D') = E G A D ∪ E G A D' := by
  ext y; simp only [E, mem_iUnion, mem_union]; constructor
  · rintro ⟨c, hc | hc, hy⟩
    · exact Or.inl ⟨c, hc, hy⟩
    · exact Or.inr ⟨c, hc, hy⟩
  · rintro (⟨c, hc, hy⟩ | ⟨c, hc, hy⟩)
    · exact ⟨c, Or.inl hc, hy⟩
    · exact ⟨c, Or.inr hc, hy⟩

lemma caseIII {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (IH : ∀ l < κ, ℵ₀ ≤ l → ∀ B : Set V, #B = l → NoInd G B → ∃ C ⊆ B, G.IsClique C ∧ #C = l)
    (A : Set V) (hA : #A = κ) (hind : NoInd G A) (hs : ∀ x ∈ A, #(nonN G A x) < κ)
    (hW : ∀ l < κ, #{x | x ∈ A ∧ #(nonN G A x) < l} < κ) :
    ∃ C ⊆ A, G.IsClique C ∧ #C = κ := by
  have hκ0 : ℵ₀ ≤ κ := hκ.aleph0_le
  have hκ1 : ℵ₀ < κ := lt_of_le_of_ne hκ0 fun h => hκ.not_isRegular (h ▸ isRegular_aleph0)
  obtain ⟨ι, _, _, g, hιk, hg, hgu, hι⟩ := singular_seq hκ
  let Tm : Set V → Prop := fun D => D ⊆ A ∧ G.IsClique D ∧ #D < κ ∧ #(E G A D) < κ
  let φ : ι → Set V → Prop := fun j D => g j ≤ #D
  have hlim : ∀ (j : ι) (F : ι → Set V), (∀ i < j, Tm (F i)) →
      (∀ i i', i ≤ i' → i' < j → F i ⊆ F i') → Tm (⋃ i ∈ Set.Iio j, F i) := by
    intro j F hT hmono
    refine ⟨iUnion₂_subset fun i hi => (hT i hi).1, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [mem_iUnion] at hx hy
      obtain ⟨i, hi, hxi⟩ := hx
      obtain ⟨i', hi', hyi⟩ := hy
      rcases le_total i i' with h | h
      · exact (hT i' hi').2.1 (hmono i i' h hi' hxi) hyi hxy
      · exact (hT i hi).2.1 hxi (hmono i' i h hi hyi) hxy
    · exact card_biUnion_lt hκ0 _ (hι j) F fun i hi => (hT i hi).2.2.1
    · rw [E_biUnion]
      exact card_biUnion_lt hκ0 _ (hι j) _ fun i hi => (hT i hi).2.2.2
  have hstep : ∀ j D, Tm D → ∃ D', D ⊆ D' ∧ Tm D' ∧ φ j D' := by
    intro j D ⟨hDA, hDcl, hDc, hEc⟩
    set ρ : Cardinal.{u} := #D + #(E G A D) + g j + ℵ₀ with hρ
    have hρκ : ρ < κ :=
      add_lt_of_lt hκ0 (add_lt_of_lt hκ0 (add_lt_of_lt hκ0 hDc hEc) (hg j)) hκ1
    have hρ0 : ℵ₀ ≤ ρ := le_add_self
    have hDE : #(D ∪ E G A D : Set V) ≤ ρ :=
      (mk_union_le _ _).trans (by
        calc #D + #(E G A D) ≤ #D + #(E G A D) + g j := le_self_add
          _ ≤ ρ := le_self_add)
    have hgj : g j ≤ ρ := by
      calc g j ≤ #D + #(E G A D) + g j := le_add_self
        _ ≤ ρ := le_self_add
    -- a level set that is bigger than ρ
    obtain ⟨j', hj'⟩ : ∃ j', ρ < #{x | x ∈ A ∧ #(nonN G A x) < g j'} := by
      by_contra hcon
      push Not at hcon
      have hcov : A ⊆ ⋃ j', {x | x ∈ A ∧ #(nonN G A x) < g j'} := by
        intro x hx
        obtain ⟨j', hj'⟩ := hgu _ (hs x hx)
        exact mem_iUnion.2 ⟨j', hx, hj'⟩
      have h1 : #A ≤ #ι * ρ :=
        (mk_le_mk_of_subset hcov).trans ((mk_iUnion_le _).trans
          (mul_le_mul' le_rfl (ciSup_le' hcon)))
      have h2 : #ι * ρ < κ := mul_lt_of_lt hκ0 hιk hρκ
      rw [hA] at h1
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
    set l := g j' with hl
    set Wl : Set V := {x | x ∈ A ∧ #(nonN G A x) < l} with hWl
    have hWA : Wl ⊆ A := fun x hx => hx.1
    set B' : Set V := Wl \ (D ∪ E G A D) with hB'
    have hB'ρ : ρ < #B' := by
      by_contra hcon
      rw [not_lt] at hcon
      have : #Wl ≤ #B' + #(D ∪ E G A D : Set V) :=
        (mk_le_mk_of_subset (by
          intro x hx
          by_cases h : x ∈ D ∪ E G A D
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)).trans (mk_union_le _ _)
      have h3 : #B' + #(D ∪ E G A D : Set V) ≤ ρ := by
        calc #B' + #(D ∪ E G A D : Set V) ≤ ρ + ρ := add_le_add hcon hDE
          _ = ρ := Cardinal.add_eq_self hρ0
      exact absurd (hj'.trans_le (this.trans h3)) (lt_irrefl _)
    have hB'W : #B' ≤ #Wl := mk_le_mk_of_subset sdiff_subset
    have hB'κ : #B' < κ := hB'W.trans_lt (hW l (hg j'))
    obtain ⟨D0, hD0B, hD0cl, hD0c⟩ := IH #B' hB'κ (hρ0.trans hB'ρ.le) B' rfl
      (hind.mono G (sdiff_subset.trans hWA))
    have hD0W : D0 ⊆ Wl := hD0B.trans sdiff_subset
    have hcross : ∀ x ∈ D, ∀ y ∈ D0, G.Adj x y := by
      intro x hx y hy
      have hyB := hD0B hy
      have hyD : y ∉ D := fun h => hyB.2 (Or.inl h)
      have hyE : y ∉ E G A D := fun h => hyB.2 (Or.inr h)
      by_contra hadj
      apply hyE
      simp only [E, mem_iUnion]
      exact ⟨x, hx, hWA hyB.1, fun h => hyD (h ▸ hx), hadj⟩
    refine ⟨D ∪ D0, subset_union_left, ⟨union_subset hDA (hD0W.trans hWA), ?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hDcl hx hy hxy
      · exact hcross x hx y hy
      · exact (hcross y hy x hx).symm
      · exact hD0cl hx hy hxy
    · exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ0 hDc (hD0c ▸ hB'κ))
    · rw [E_union]
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ0 hEc ?_)
      calc #(E G A D0) ≤ #D0 * l :=
            card_biUnion_le_of_le D0 _ l fun c hc => (hD0W hc).2.le
        _ < κ := mul_lt_of_lt hκ0 (hD0c ▸ hB'κ) (hg j')
    · calc g j ≤ ρ := hgj
        _ ≤ #B' := hB'ρ.le
        _ = #D0 := hD0c.symm
        _ ≤ #(D ∪ D0 : Set V) := mk_le_mk_of_subset subset_union_right
  obtain ⟨F, hFT, hFmono, hFφ⟩ := chain_exists Tm φ hlim hstep
  refine ⟨⋃ j, F j, iUnion_subset fun j => (hFT j).1, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_iUnion] at hx hy
    obtain ⟨i, hxi⟩ := hx
    obtain ⟨i', hyi⟩ := hy
    rcases le_total i i' with h | h
    · exact (hFT i').2.1 (hFmono h hxi) hyi hxy
    · exact (hFT i).2.1 hxi (hFmono h hyi) hxy
  · refine le_antisymm (hA ▸ mk_le_mk_of_subset (iUnion_subset fun j => (hFT j).1)) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨j, hj⟩ := hgu _ hlt
    exact absurd (hj.trans_le ((hFφ j).trans (mk_le_mk_of_subset (subset_iUnion F j))))
      (lt_irrefl _)


lemma small_case {κ : Cardinal.{u}} (hκ0 : ℵ₀ ≤ κ)
    (IH : ∀ l < κ, ℵ₀ ≤ l → ∀ B : Set V, #B = l → NoInd G B → ∃ C ⊆ B, G.IsClique C ∧ #C = l)
    (A : Set V) (hA : #A = κ) (hind : NoInd G A) (hs : ∀ x ∈ A, #(nonN G A x) < κ) :
    ∃ C ⊆ A, G.IsClique C ∧ #C = κ := by
  by_cases hreg : κ.IsRegular
  · exact regular_case G hreg A hA hs
  have hsing : κ.IsSingular := IsSingular.of_not_isRegular hκ0 hreg
  by_cases hI : ∃ l < κ, #{x | x ∈ A ∧ #(nonN G A x) < l} = κ
  · obtain ⟨l, hl, hW⟩ := hI
    exact caseI G hκ0 A l hl hW
  · push Not at hI
    refine caseIII G hsing IH A hA hind hs fun l hl => lt_of_le_of_ne ?_ (hI l hl)
    exact hA ▸ mk_le_mk_of_subset fun x hx => hx.1

theorem key (κ : Cardinal.{u}) :
    ℵ₀ ≤ κ → ∀ B : Set V, #B = κ → NoInd G B → ∃ C ⊆ B, G.IsClique C ∧ #C = κ := by
  induction κ using WellFoundedLT.induction with
  | _ κ IH =>
    intro hκ B hB hind
    by_contra hnone
    push Not at hnone
    have hstep : ∀ A : Set V, (#A = κ ∧ A ⊆ B) → ∃ x ∈ A, (#(nonN G A x) = κ ∧ nonN G A x ⊆ B) := by
      rintro A ⟨hA, hAB⟩
      by_contra hcon
      push Not at hcon
      have hs : ∀ x ∈ A, #(nonN G A x) < κ := by
        intro x hx
        refine lt_of_le_of_ne ?_ fun h => hcon x hx h ((nonN_subset G A x).trans hAB)
        exact hA ▸ mk_le_mk_of_subset (nonN_subset G A x)
      obtain ⟨C, hCA, hCl, hC⟩ := small_case G hκ IH A hA (hind.mono G hAB) hs
      exact hnone C (hCA.trans hAB) hCl hC
    obtain ⟨s, hsB, hsi, hsinf⟩ := exists_indep G (fun A : Set V => #A = κ ∧ A ⊆ B) hstep B ⟨hB, subset_rfl⟩
    exact hsinf (hind s hsB hsi)

end TuriMath.ErdosDushnikMiller.Pf

namespace TuriMath.ErdosDushnikMiller

theorem main : A.Statement.{u} := by
  intro V G hV
  by_cases h : Pf.NoInd G (Set.univ : Set V)
  · right
    obtain ⟨C, -, hC, hcard⟩ := Pf.key G (#V) (Cardinal.infinite_iff.1 hV) Set.univ
      (by simp) h
    exact ⟨C, hC, hcard⟩
  · left
    unfold Pf.NoInd at h
    push Not at h
    obtain ⟨s, -, hsi, hsinf⟩ := h
    have : Infinite s := hsinf.to_subtype
    let e : ℕ ↪ s := Infinite.natEmbedding s
    refine ⟨Set.range (fun n => (e n : V)), ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨m, rfl⟩ := hy
      exact hsi (e n).2 (e m).2 hxy
    · have h := Cardinal.mk_range_eq_of_injective
        (f := fun n => (e n : V)) (Subtype.val_injective.comp e.injective)
      rw [← Cardinal.lift_inj.{u, 0}, h]
      simp

end TuriMath.ErdosDushnikMiller
