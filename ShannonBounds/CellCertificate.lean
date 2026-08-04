/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShannonBounds.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite weighted-cell certificates

This file supplies the small trusted kernel used by the refined `C₇` certificate.
A `CellSystem` partitions a finite collection of graph vertices into independent
cells.  Besides the exact cardinality of every cell it stores a conservative
Boolean conflict relation on cell indices.  `productSystem` checks a finite list
of product rows and safely merges raw product cells.  Consequently later levels
of a product tree are checked on tens of cells, rather than by materialising an
astronomically large independent set.

All search-specific facts are kept out of this file.  They enter only as finite
lists and Boolean equalities proved by `native_decide` in the data module.
-/

namespace ShannonBounds
namespace CellCertificate

open scoped BigOperators

variable {V W : Type*}
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Independent, pairwise-disjoint cells with exact weights and a conservative
possible-conflict relation.  The diagonal of `canConflict` is required to be
true because `conflict` is reflexive. -/
structure CellSystem (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (ι : Type*) [DecidableEq ι] where
  cell : ι → Finset V
  weight : ι → Nat
  canConflict : ι → ι → Bool
  card_cell : ∀ i, (cell i).card = weight i
  disjoint_cell : ∀ {i j}, i ≠ j → Disjoint (cell i) (cell j)
  indep_cell : ∀ i, G.IsIndepSet (cell i : Set V)
  canConflict_refl : ∀ i, canConflict i i = true
  conflict_implies_can : ∀ {i j x y}, x ∈ cell i → y ∈ cell j →
    conflict G x y → canConflict i j = true

namespace CellSystem

variable {ι κ ο : Type*}
variable [DecidableEq V] [DecidableRel G.Adj] [DecidableEq ι]

/-- Inside one independent cell, two conflicting vertices must be equal. -/
lemma eq_of_conflict_same (S : CellSystem G ι) {i : ι} {x y : V}
    (hx : x ∈ S.cell i) (hy : y ∈ S.cell i) (hxy : conflict G x y) : x = y := by
  rcases hxy with hxy | hxy
  · exact hxy
  · by_contra hne
    exact S.indep_cell i hx hy hne hxy

/-- The union of cells selected by `s`. -/
def selectedUnion (S : CellSystem G ι) (s : Finset ι) : Finset V :=
  s.biUnion S.cell

/-- Pairwise-disjoint cells give the exact weighted cardinality of their union. -/
lemma card_selectedUnion (S : CellSystem G ι) (s : Finset ι) :
    (S.selectedUnion s).card = ∑ i ∈ s, S.weight i := by
  rw [selectedUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => S.card_cell i
  · intro i hi j hj hij
    exact S.disjoint_cell hij

/-- A cell-index independent set expands to an independent set of vertices. -/
lemma selectedUnion_indep (S : CellSystem G ι) (s : Finset ι)
    (hcheck : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → S.canConflict i j = false) :
    G.IsIndepSet (S.selectedUnion s : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy hxy hadj
  rw [selectedUnion, Finset.mem_coe, Finset.mem_biUnion] at hx hy
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨j, hj, hyj⟩ := hy
  by_cases hij : i = j
  · subst j
    exact hxy (S.eq_of_conflict_same hxi hyj (Or.inr hadj))
  · have htrue := S.conflict_implies_can hxi hyj (Or.inr hadj)
    rw [hcheck i hi j hj hij] at htrue
    exact Bool.false_ne_true htrue

/-- The selected union directly gives a lower bound for the independence number. -/
lemma sum_weight_le_indepNum [Fintype V] (S : CellSystem G ι) (s : Finset ι)
    (hcheck : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → S.canConflict i j = false) :
    (∑ i ∈ s, S.weight i) ≤ G.indepNum := by
  rw [← S.card_selectedUnion s]
  exact SimpleGraph.IsIndepSet.card_le_indepNum (S.selectedUnion_indep s hcheck)

end CellSystem

/-! ## Merging product cells -/

/-- One row of a product certificate: take `left × right` and put it into
output cell `out`. -/
structure ProductRow (ι κ ο : Type*) where
  left : ι
  right : κ
  out : ο
  deriving DecidableEq, BEq, Repr

namespace ProductRow

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ο]

/-- No input pair occurs twice (possibly with two different output labels). -/
def inputsUniqueB (rows : List (ProductRow ι κ ο)) : Bool :=
  rows.all fun a => rows.all fun b =>
    !((a.left == b.left) && (a.right == b.right)) || decide (a = b)

/-- Rows merged into one output cell cannot possibly conflict. -/
def withinIndependentB
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (L : CellSystem G ι) (R : CellSystem H κ)
    (rows : List (ProductRow ι κ ο)) : Bool :=
  rows.all fun a => rows.all fun b =>
    decide (a = b) || !(a.out == b.out) ||
      !(L.canConflict a.left b.left && R.canConflict a.right b.right)

/-- The advertised output relation contains every product of possible input
conflicts. -/
def conflictCoveredB
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (L : CellSystem G ι) (R : CellSystem H κ)
    (rows : List (ProductRow ι κ ο)) (outCan : ο → ο → Bool) : Bool :=
  rows.all fun a => rows.all fun b =>
    !(L.canConflict a.left b.left && R.canConflict a.right b.right) ||
      outCan a.out b.out

lemma inputsUnique_of_check {rows : List (ProductRow ι κ ο)}
    (h : inputsUniqueB rows = true) {a b : ProductRow ι κ ο}
    (ha : a ∈ rows) (hb : b ∈ rows)
    (hab : a.left = b.left ∧ a.right = b.right) : a = b := by
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp [hab.1, hab.2] at hrow
  exact hrow

lemma withinIndependent_of_check
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (L : CellSystem G ι) (R : CellSystem H κ)
    {rows : List (ProductRow ι κ ο)}
    (h : withinIndependentB L R rows = true)
    {a b : ProductRow ι κ ο} (ha : a ∈ rows) (hb : b ∈ rows)
    (hab : a ≠ b) (hout : a.out = b.out) :
    ¬(L.canConflict a.left b.left = true ∧
      R.canConflict a.right b.right = true) := by
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  intro hcan
  simp [hab, hout, hcan.1, hcan.2] at hrow

omit [DecidableEq ο] in
lemma conflictCovered_of_check
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (L : CellSystem G ι) (R : CellSystem H κ)
    {rows : List (ProductRow ι κ ο)} {outCan : ο → ο → Bool}
    (h : conflictCoveredB L R rows outCan = true)
    {a b : ProductRow ι κ ο} (ha : a ∈ rows) (hb : b ∈ rows)
    (hl : L.canConflict a.left b.left = true)
    (hr : R.canConflict a.right b.right = true) : outCan a.out b.out = true := by
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simpa [conflictCoveredB, hl, hr] using hrow

end ProductRow

/-- All finite obligations for one merged product level. -/
structure ProductCertificate
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο]
    (L : CellSystem G ι) (R : CellSystem H κ)
    (rows : List (ProductRow ι κ ο))
    (outWeight : ο → Nat) (outCan : ο → ο → Bool) : Prop where
  rows_nodup : rows.Nodup
  inputs_unique : ProductRow.inputsUniqueB rows = true
  within_independent : ProductRow.withinIndependentB L R rows = true
  conflict_covered : ProductRow.conflictCoveredB L R rows outCan = true
  outCan_refl : ∀ i, outCan i i = true
  weight_eq : ∀ i, outWeight i =
    ∑ row ∈ rows.toFinset.filter (fun row => row.out = i),
      L.weight row.left * R.weight row.right

namespace ProductCertificate

variable [DecidableEq V] [DecidableEq W]
variable [DecidableRel G.Adj] [DecidableRel H.Adj]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ο]

variable (L : CellSystem G ι) (R : CellSystem H κ)
variable (rows : List (ProductRow ι κ ο))
variable (outWeight : ο → Nat) (outCan : ο → ο → Bool)

private def rowsFor (i : ο) : Finset (ProductRow ι κ ο) :=
  rows.toFinset.filter fun row => row.out = i

private def rawCell (row : ProductRow ι κ ο) : Finset (V × W) :=
  L.cell row.left ×ˢ R.cell row.right

private def outCell (i : ο) : Finset (V × W) :=
  (rowsFor rows i).biUnion (rawCell L R)

private lemma mem_rows_of_mem_rowsFor {i : ο} {row : ProductRow ι κ ο}
    (hrow : row ∈ rowsFor rows i) : row ∈ rows := by
  have h := (Finset.mem_filter.mp hrow).1
  exact List.mem_toFinset.mp h

private lemma out_eq_of_mem_rowsFor {i : ο} {row : ProductRow ι κ ο}
    (hrow : row ∈ rowsFor rows i) : row.out = i :=
  (Finset.mem_filter.mp hrow).2

private lemma rawCell_disjoint (cert : ProductCertificate L R rows outWeight outCan)
    {a b : ProductRow ι κ ο} (ha : a ∈ rows) (hb : b ∈ rows) (hab : a ≠ b) :
    Disjoint (rawCell L R a) (rawCell L R b) := by
  have hpairs : a.left ≠ b.left ∨ a.right ≠ b.right := by
    by_cases hleft : a.left = b.left
    · exact Or.inr fun hright =>
        hab (ProductRow.inputsUnique_of_check cert.inputs_unique ha hb ⟨hleft, hright⟩)
    · exact Or.inl hleft
  rw [rawCell, rawCell, Finset.disjoint_product]
  rcases hpairs with hpairs | hpairs
  · exact Or.inl (L.disjoint_cell hpairs)
  · exact Or.inr (R.disjoint_cell hpairs)

private lemma rowsFor_pairwise (cert : ProductCertificate L R rows outWeight outCan) (i : ο) :
    ((rowsFor rows i : Finset (ProductRow ι κ ο)) : Set (ProductRow ι κ ο)).PairwiseDisjoint
      (rawCell L R) := by
  intro a ha b hb hab
  exact rawCell_disjoint L R rows outWeight outCan cert
    (mem_rows_of_mem_rowsFor rows ha) (mem_rows_of_mem_rowsFor rows hb) hab

private lemma outCell_card (cert : ProductCertificate L R rows outWeight outCan) (i : ο) :
    (outCell L R rows i).card = outWeight i := by
  rw [outCell, Finset.card_biUnion (rowsFor_pairwise L R rows outWeight outCan cert i)]
  simp_rw [rawCell, Finset.card_product, L.card_cell, R.card_cell]
  exact (cert.weight_eq i).symm

private lemma outCell_disjoint (cert : ProductCertificate L R rows outWeight outCan)
    {i j : ο} (hij : i ≠ j) :
    Disjoint (outCell L R rows i) (outCell L R rows j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [outCell, Finset.mem_biUnion] at hxi hxj
  obtain ⟨a, ha, hxa⟩ := hxi
  obtain ⟨b, hb, hxb⟩ := hxj
  have hab : a ≠ b := by
    intro hab
    subst b
    exact hij ((out_eq_of_mem_rowsFor rows ha).symm.trans (out_eq_of_mem_rowsFor rows hb))
  exact Finset.disjoint_left.mp
    (rawCell_disjoint L R rows outWeight outCan cert
      (mem_rows_of_mem_rowsFor rows ha) (mem_rows_of_mem_rowsFor rows hb) hab) hxa hxb

private lemma outCell_indep (cert : ProductCertificate L R rows outWeight outCan) (i : ο) :
    (strongProd G H).IsIndepSet (outCell L R rows i : Set (V × W)) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy hxy hadj
  rw [outCell, Finset.mem_coe, Finset.mem_biUnion] at hx hy
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hcoord := conflict_strongProd_iff.mp (Or.inr hadj)
  by_cases hab : a = b
  · subst b
    have hleft : x.1 = y.1 := L.eq_of_conflict_same
      (Finset.mem_product.mp hxa).1 (Finset.mem_product.mp hyb).1 hcoord.1
    have hright : x.2 = y.2 := R.eq_of_conflict_same
      (Finset.mem_product.mp hxa).2 (Finset.mem_product.mp hyb).2 hcoord.2
    exact hxy (Prod.ext hleft hright)
  · have hl := L.conflict_implies_can
      (Finset.mem_product.mp hxa).1 (Finset.mem_product.mp hyb).1 hcoord.1
    have hr := R.conflict_implies_can
      (Finset.mem_product.mp hxa).2 (Finset.mem_product.mp hyb).2 hcoord.2
    exact (ProductRow.withinIndependent_of_check L R cert.within_independent
      (mem_rows_of_mem_rowsFor rows ha) (mem_rows_of_mem_rowsFor rows hb) hab
      ((out_eq_of_mem_rowsFor rows ha).trans (out_eq_of_mem_rowsFor rows hb).symm)) ⟨hl, hr⟩

private lemma outCell_conflict_implies_can
    (cert : ProductCertificate L R rows outWeight outCan)
    {i j : ο} {x y : V × W} (hx : x ∈ outCell L R rows i)
    (hy : y ∈ outCell L R rows j) (hxy : conflict (strongProd G H) x y) :
    outCan i j = true := by
  rw [outCell, Finset.mem_biUnion] at hx hy
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hcoord := conflict_strongProd_iff.mp hxy
  have hl := L.conflict_implies_can
    (Finset.mem_product.mp hxa).1 (Finset.mem_product.mp hyb).1 hcoord.1
  have hr := R.conflict_implies_can
    (Finset.mem_product.mp hxa).2 (Finset.mem_product.mp hyb).2 hcoord.2
  have hout := ProductRow.conflictCovered_of_check L R cert.conflict_covered
    (mem_rows_of_mem_rowsFor rows ha) (mem_rows_of_mem_rowsFor rows hb) hl hr
  rw [out_eq_of_mem_rowsFor rows ha, out_eq_of_mem_rowsFor rows hb] at hout
  exact hout

/-- Soundly merge the raw product cells described by a finite certificate. -/
def build (cert : ProductCertificate L R rows outWeight outCan) :
    CellSystem (strongProd G H) ο where
  cell := outCell L R rows
  weight := outWeight
  canConflict := outCan
  card_cell := outCell_card L R rows outWeight outCan cert
  disjoint_cell := outCell_disjoint L R rows outWeight outCan cert
  indep_cell := outCell_indep L R rows outWeight outCan cert
  canConflict_refl := cert.outCan_refl
  conflict_implies_can := outCell_conflict_implies_can L R rows outWeight outCan cert

end ProductCertificate

/-! ## Unmerged Cartesian products -/

namespace CellSystem

variable [DecidableEq V] [DecidableEq W]
variable [DecidableRel G.Adj] [DecidableRel H.Adj]
variable [DecidableEq ι] [DecidableEq κ]

/-- The direct Cartesian product of two cell systems. -/
def fullProduct (L : CellSystem G ι) (R : CellSystem H κ) :
    CellSystem (strongProd G H) (ι × κ) where
  cell p := L.cell p.1 ×ˢ R.cell p.2
  weight p := L.weight p.1 * R.weight p.2
  canConflict p q := L.canConflict p.1 q.1 && R.canConflict p.2 q.2
  card_cell p := by rw [Finset.card_product, L.card_cell, R.card_cell]
  disjoint_cell := by
    intro p q hpq
    rw [Finset.disjoint_product]
    by_cases hleft : p.1 = q.1
    · exact Or.inr (R.disjoint_cell fun hright => hpq (Prod.ext hleft hright))
    · exact Or.inl (L.disjoint_cell hleft)
  indep_cell := by
    intro p
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy hadj
    have hcoord := conflict_strongProd_iff.mp (Or.inr hadj)
    have hleft : x.1 = y.1 := L.eq_of_conflict_same
      (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1 hcoord.1
    have hright : x.2 = y.2 := R.eq_of_conflict_same
      (Finset.mem_product.mp hx).2 (Finset.mem_product.mp hy).2 hcoord.2
    exact hxy (Prod.ext hleft hright)
  canConflict_refl p := by rw [L.canConflict_refl, R.canConflict_refl]; rfl
  conflict_implies_can := by
    intro p q x y hx hy hxy
    have hcoord := conflict_strongProd_iff.mp hxy
    have hl := L.conflict_implies_can
      (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1 hcoord.1
    have hr := R.conflict_implies_can
      (Finset.mem_product.mp hx).2 (Finset.mem_product.mp hy).2 hcoord.2
    simp [hl, hr]

end CellSystem

end CellCertificate
end ShannonBounds
