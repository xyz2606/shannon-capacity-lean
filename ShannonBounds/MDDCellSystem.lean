/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShannonBounds.MDDSoundness
import ShannonBounds.Defs

/-!
# Expanding an accepted MDD language into graph vertices

Each MDD letter selects one independent base cell.  Cartesian products of
those cells are flattened to functions, i.e. vertices of a strong power.
-/

namespace ShannonBounds
namespace MDDCertificate

open SimpleGraph CellCertificate
open scoped BigOperators

set_option maxRecDepth 100000

universe u

/-- Nested product vertices, in the same head-first order as `Word`. -/
abbrev PowerVertex (V : Type u) : Nat → Type u
  | 0 => PUnit
  | Nat.succ depth => V × PowerVertex V depth

instance powerVertexDecidableEq {V : Type*} [DecidableEq V] (depth : Nat) :
    DecidableEq (PowerVertex V depth) := by
  induction depth with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ depth ih =>
      letI : DecidableEq (PowerVertex V depth) := ih
      exact inferInstanceAs (DecidableEq (V × PowerVertex V depth))

/-- Raw Cartesian cell selected by one word. -/
def wordCell {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (base : CellSystem G Letter) :
    ∀ {depth}, Word depth → Finset (PowerVertex V depth)
  | 0, _ => {PUnit.unit}
  | Nat.succ _, word => base.cell word.1 ×ˢ wordCell base word.2

lemma wordCell_card {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (base : CellSystem G Letter) :
    ∀ {depth} (word : Word depth),
      (wordCell base word).card = wordWeight base.weight word := by
  intro depth
  induction depth with
  | zero => intro word; cases word; simp [wordCell, wordWeight]
  | succ depth ih =>
      intro word
      rcases word with ⟨head, tail⟩
      rw [wordCell, Finset.card_product, base.card_cell, ih]
      rfl

lemma wordCell_disjoint {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (base : CellSystem G Letter) :
    ∀ {depth} {left right : Word depth}, left ≠ right →
      Disjoint (wordCell base left) (wordCell base right) := by
  intro depth
  induction depth with
  | zero =>
      intro left right hne
      exact False.elim (hne (Subsingleton.elim left right))
  | succ depth ih =>
      rintro ⟨leftHead, leftTail⟩ ⟨rightHead, rightTail⟩ hne
      rw [wordCell, wordCell, Finset.disjoint_product]
      by_cases hhead : leftHead = rightHead
      · exact Or.inr (ih fun htail => hne (Prod.ext hhead htail))
      · exact Or.inl (base.disjoint_cell hhead)

/-- Union of all Cartesian cells selected by a word language. -/
def expanded {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (base : CellSystem G Letter)
    {depth : Nat} (selected : Finset (Word depth)) :
    Finset (PowerVertex V depth) := selected.biUnion (wordCell base)

lemma expanded_card {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (base : CellSystem G Letter)
    {depth : Nat} (selected : Finset (Word depth)) :
    (expanded base selected).card =
      ∑ word ∈ selected, wordWeight base.weight word := by
  rw [expanded, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun word _ => wordCell_card base word
  · intro left _ right _ hne
    exact wordCell_disjoint base hne

/-- Flatten a nested tuple to a `Fin depth`-indexed function. -/
def flattenVertex {V : Type u} : ∀ {depth}, PowerVertex V depth → (Fin depth → V)
  | 0, _ => Fin.elim0
  | Nat.succ _, vertex => Fin.cons vertex.1 (flattenVertex vertex.2)

lemma flattenVertex_injective {V : Type u} : ∀ depth,
    Function.Injective (@flattenVertex V depth) := by
  intro depth
  induction depth with
  | zero => intro left right _; exact Subsingleton.elim left right
  | succ depth ih =>
      rintro ⟨leftHead, leftTail⟩ ⟨rightHead, rightTail⟩ heq
      apply Prod.ext
      · exact congrFun heq 0
      · apply ih
        funext index
        exact congrFun heq index.succ

/-- Flattened expansion, now literally a set of strong-power vertices. -/
def flattened {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (base : CellSystem G Letter)
    {depth : Nat} (selected : Finset (Word depth)) : Finset (Fin depth → V) :=
  (expanded base selected).image flattenVertex

lemma flattened_card {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (base : CellSystem G Letter)
    {depth : Nat} (selected : Finset (Word depth)) :
    (flattened base selected).card =
      ∑ word ∈ selected, wordWeight base.weight word := by
  rw [flattened, Finset.card_image_of_injective _ (flattenVertex_injective depth),
    expanded_card]

lemma wordCell_conflict_implies_can {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (base : CellSystem G Letter) : ∀ {depth} {leftWord rightWord : Word depth}
    {left right : PowerVertex V depth},
    left ∈ wordCell base leftWord → right ∈ wordCell base rightWord →
    (∀ index, conflict G (flattenVertex left index) (flattenVertex right index)) →
    wordCan base.canConflict leftWord rightWord = true := by
  intro depth
  induction depth with
  | zero =>
      intro leftWord rightWord left right _ _ _
      cases leftWord
      cases rightWord
      rfl
  | succ depth ih =>
      rintro ⟨leftHead, leftTail⟩ ⟨rightHead, rightTail⟩
        ⟨leftVertex, leftRest⟩ ⟨rightVertex, rightRest⟩
        hleft hright hconflict
      have hleftParts := Finset.mem_product.mp hleft
      have hrightParts := Finset.mem_product.mp hright
      have hhead : base.canConflict leftHead rightHead = true :=
        base.conflict_implies_can hleftParts.1 hrightParts.1 (hconflict 0)
      have htail : wordCan base.canConflict leftTail rightTail = true :=
        ih hleftParts.2 hrightParts.2 fun index => hconflict index.succ
      simp [wordCan, hhead, htail]

lemma eq_of_mem_same_word_of_conflicts {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (base : CellSystem G Letter) : ∀ {depth} {word : Word depth}
    {left right : PowerVertex V depth},
    left ∈ wordCell base word → right ∈ wordCell base word →
    (∀ index, conflict G (flattenVertex left index) (flattenVertex right index)) →
    left = right := by
  intro depth
  induction depth with
  | zero =>
      intro word left right _ _ _
      exact Subsingleton.elim left right
  | succ depth ih =>
      rintro ⟨head, tail⟩ ⟨leftHead, leftTail⟩ ⟨rightHead, rightTail⟩
        hleft hright hconflict
      have hleftParts := Finset.mem_product.mp hleft
      have hrightParts := Finset.mem_product.mp hright
      apply Prod.ext
      · exact base.eq_of_conflict_same hleftParts.1 hrightParts.1 (hconflict 0)
      · exact ih hleftParts.2 hrightParts.2 fun index => hconflict index.succ

lemma flattened_indep {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (base : CellSystem G Letter) {depth : Nat}
    (selected : Finset (Word depth))
    (hpairwise : ∀ left ∈ selected, ∀ right ∈ selected, left ≠ right →
      wordCan base.canConflict left right = false) :
    (strongPower G depth).IsIndepSet (flattened base selected : Set (Fin depth → V)) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro left hleft right hright hne hadj
  rw [flattened, Finset.mem_coe, Finset.mem_image] at hleft hright
  obtain ⟨leftVertex, hleftVertex, rfl⟩ := hleft
  obtain ⟨rightVertex, hrightVertex, rfl⟩ := hright
  rw [expanded, Finset.mem_biUnion] at hleftVertex hrightVertex
  obtain ⟨leftWord, hleftWord, hleftCell⟩ := hleftVertex
  obtain ⟨rightWord, hrightWord, hrightCell⟩ := hrightVertex
  have hconflict : ∀ index,
      conflict G (flattenVertex leftVertex index) (flattenVertex rightVertex index) :=
    hadj.2
  by_cases hword : leftWord = rightWord
  · subst rightWord
    exact hne (congrArg flattenVertex
      (eq_of_mem_same_word_of_conflicts base hleftCell hrightCell hconflict))
  · have hcan := wordCell_conflict_implies_can base hleftCell hrightCell hconflict
    rw [hpairwise leftWord hleftWord rightWord hrightWord hword] at hcan
    exact Bool.false_ne_true hcan

/-- Main generic result: a fully checked MDD certificate supplies a genuine
independent set of the advertised weighted size. -/
theorem exactWeight_le_indepNum {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (base : CellSystem G Letter) {mdd : MDD} {safety : Safety}
    {exactWeight : Nat}
    (mddCheck : mddCheckB base.weight exactWeight mdd = true)
    (safeCheck : safeCheckB base.canConflict mdd safety = true) :
    exactWeight ≤ (strongPower G 44).indepNum := by
  let selected := accepted mdd 44 mdd.root
  have hpairwise := accepted_pairwise mddCheck safeCheck
  have hindep := flattened_indep base selected hpairwise
  have hcard : (flattened base selected).card = exactWeight := by
    rw [flattened_card, ← acceptedWeight, acceptedWeight_root mddCheck]
  rw [← hcard]
  exact hindep.card_le_indepNum

end MDDCertificate
end ShannonBounds
