/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShannonBounds.ImprovedC7Data
import ShannonBounds.MDDCellSystem
import ShannonBounds.RefinedC7
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# A stronger certified lower bound for the Shannon capacity of `C₇`

The large generated certificate is checked in two compact stages: an MDD proves
the exact weighted cardinality, and a reachable-pair automaton proves that any
two distinct accepted words are nonconfusable.  `MDDCellSystem` turns those
checks into an independent set in the 44th strong power of the 5-coordinate
base graph.  The graph isomorphism below only reindexes the resulting 220
coordinates.
-/

namespace ShannonBounds
namespace ImprovedC7

open SimpleGraph MDDCertificate ImprovedC7Data

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 4000000

/-- A graph isomorphism preserves the reflexive conflict relation. -/
lemma conflict_graphIso_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (left right : V) :
    conflict H (e left) (e right) ↔ conflict G left right := by
  constructor
  · rintro (heq | hadj)
    · exact Or.inl (e.injective heq)
    · exact Or.inr (e.map_rel_iff.mp hadj)
  · rintro (heq | hadj)
    · exact Or.inl (congrArg e heq)
    · exact Or.inr (e.map_rel_iff.mpr hadj)

/-- Apply the five-coordinate base isomorphism in each of 44 blocks, then
uncurry and enumerate the pair of indices. -/
def blockEquiv :
    (Fin 44 → BaseC7.Code) ≃ (Fin (44 * 5) → Fin 7) where
  toFun word index :=
    let pair := finProdFinEquiv.symm index
    RefinedC7.codeEquiv (word pair.1) pair.2
  invFun word block :=
    RefinedC7.codeEquiv.symm (fun coordinate =>
      word (finProdFinEquiv (block, coordinate)))
  left_inv word := by
    funext block
    apply RefinedC7.codeEquiv.injective
    funext coordinate
    simp
  right_inv word := by
    funext index
    simp

@[simp] lemma blockEquiv_pair (word : Fin 44 → BaseC7.Code)
    (block : Fin 44) (coordinate : Fin 5) :
    blockEquiv word (finProdFinEquiv (block, coordinate)) =
      RefinedC7.codeEquiv (word block) coordinate := by
  simp [blockEquiv]

/-- Reindexing 44 blocks of five coordinates gives exactly 220 coordinates. -/
def blockIso : strongPower BaseC7.G5 44 ≃g
    strongPower BaseC7.Cyc7 (44 * 5) where
  toEquiv := blockEquiv
  map_rel_iff' := by
    intro left right
    have hconflict :
        conflict (strongPower BaseC7.Cyc7 (44 * 5))
            (blockEquiv left) (blockEquiv right) ↔
          conflict (strongPower BaseC7.G5 44) left right := by
      rw [conflict_strongPower, conflict_strongPower]
      constructor
      · intro h block
        apply (conflict_graphIso_iff RefinedC7.baseIso _ _).mp
        rw [conflict_strongPower]
        intro coordinate
        change conflict BaseC7.Cyc7
          (RefinedC7.codeEquiv (left block) coordinate)
          (RefinedC7.codeEquiv (right block) coordinate)
        simpa [blockEquiv] using h (finProdFinEquiv (block, coordinate))
      · intro h index
        let pair := finProdFinEquiv.symm index
        have hbase : conflict (strongPower BaseC7.Cyc7 5)
            (RefinedC7.baseIso (left pair.1))
            (RefinedC7.baseIso (right pair.1)) :=
          (conflict_graphIso_iff RefinedC7.baseIso _ _).mpr (h pair.1)
        have hcoordinate := (conflict_strongPower _ _).mp hbase pair.2
        change conflict BaseC7.Cyc7
          (RefinedC7.codeEquiv (left pair.1) pair.2)
          (RefinedC7.codeEquiv (right pair.1) pair.2) at hcoordinate
        change conflict BaseC7.Cyc7
          (RefinedC7.codeEquiv (left index.divNat) index.modNat)
          (RefinedC7.codeEquiv (right index.divNat) index.modNat)
        exact hcoordinate
    constructor
    · intro hadj
      have hne : left ≠ right := fun heq => hadj.1 (congrArg blockEquiv heq)
      rcases hconflict.mp (Or.inr hadj) with heq | hadj'
      · exact absurd heq hne
      · exact hadj'
    · intro hadj
      have hne : blockEquiv left ≠ blockEquiv right := fun heq =>
        hadj.1 (blockEquiv.injective heq)
      rcases hconflict.mpr (Or.inr hadj) with heq | hadj'
      · exact absurd heq hne
      · exact hadj'

/-- The numerical form of the same graph isomorphism. -/
def totalIso : strongPower BaseC7.G5 44 ≃g
    strongPower BaseC7.Cyc7 220 := by
  exact blockIso

/-- The checker actually certifies an integer slightly larger than the one
needed for the requested decimal. -/
theorem alpha_strongPower_ge :
    strongExactWeight ≤ (strongPower BaseC7.Cyc7 220).indepNum := by
  have hbase : strongExactWeight ≤ (strongPower BaseC7.G5 44).indepNum :=
    exactWeight_le_indepNum RefinedC7Data.baseSystem
      mddCertificateCheck safeCertificateCheck
  rw [← SimpleGraph.independenceNumber_iso totalIso]
  exact hbase

/-- Exact integer certificate used for the displayed decimal lower bound. -/
theorem alpha_strongPower_ge_requested :
    requestedExactWeight ≤ (strongPower BaseC7.Cyc7 220).indepNum :=
  requested_le_strong.trans alpha_strongPower_ge

/-- Exact-root form of the stronger lower bound. -/
theorem shannonCapacity_Cyc7_ge :
    ((requestedExactWeight : Nat) : Real) ^ ((1 : Real) / (220 : Nat)) ≤
      shannonCapacity BaseC7.Cyc7 := by
  calc
    ((requestedExactWeight : Nat) : Real) ^ ((1 : Real) / (220 : Nat))
        ≤ (((strongPower BaseC7.Cyc7 220).indepNum : Nat) : Real) ^
            ((1 : Real) / (220 : Nat)) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          exact_mod_cast alpha_strongPower_ge_requested
    _ ≤ shannonCapacity BaseC7.Cyc7 :=
      shannonCapacity_ge_root BaseC7.Cyc7 220 (by norm_num)

/-- Exact-root form stated for Mathlib's standard cycle graph. -/
theorem shannonCapacity_cycleGraph_ge :
    ((requestedExactWeight : Nat) : Real) ^ ((1 : Real) / (220 : Nat)) ≤
      shannonCapacity (cycleGraph 7) := by
  rw [← RefinedC7.Cyc7_eq_cycleGraph]
  exact shannonCapacity_Cyc7_ge

/-- The requested 108-place decimal bound. -/
theorem shannonCapacity_cycleGraph_7_ge :
    (3.258819379708504286502993629685177380491162059796328117312647921886119795170086415981279911357277897897594439 : Real) ≤
      shannonCapacity (cycleGraph 7) :=
  le_trans (by norm_num) <| RefinedC7.decimal_le
    (a :=
      3258819379708504286502993629685177380491162059796328117312647921886119795170086415981279911357277897897594439)
    (b :=
      1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by norm_num) (by norm_num) (by native_decide)
    shannonCapacity_cycleGraph_ge

end ImprovedC7
end ShannonBounds
