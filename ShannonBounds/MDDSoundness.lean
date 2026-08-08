/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShannonBounds.MDDCertificate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/-!
# Mathematical soundness of compact MDD certificates

This module is deliberately independent of the generated `C₇` data.  It turns
the Boolean checks in `MDDCertificate` into a genuine finite independent set
with the advertised weighted cardinality.
-/

namespace ShannonBounds
namespace MDDCertificate

open scoped BigOperators

set_option maxRecDepth 100000

/-- A word is stored head first, matching one MDD transition. -/
abbrev Word : Nat → Type
  | 0 => PUnit
  | Nat.succ depth => Letter × Word depth

instance wordDecidableEq (depth : Nat) : DecidableEq (Word depth) := by
  induction depth with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ depth ih =>
      letI : DecidableEq (Word depth) := ih
      exact inferInstanceAs (DecidableEq (Letter × Word depth))

instance wordFintype (depth : Nat) : Fintype (Word depth) := by
  induction depth with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ depth ih =>
      letI : Fintype (Word depth) := ih
      exact inferInstanceAs (Fintype (Letter × Word depth))

/-- Product weight of a word. -/
def wordWeight (weights : Letter → Nat) : ∀ {depth}, Word depth → Nat
  | 0, _ => 1
  | Nat.succ _, word => weights word.1 * wordWeight weights word.2

/-- Coordinatewise conservative conflict relation. -/
def wordCan (canConflict : Letter → Letter → Bool) :
    ∀ {depth}, Word depth → Word depth → Bool
  | 0, _, _ => true
  | Nat.succ _, left, right =>
      canConflict left.1 right.1 && wordCan canConflict left.2 right.2

/-- All words accepted below an MDD node at a given remaining depth. -/
def accepted (mdd : MDD) : ∀ depth, Nat → Finset (Word depth)
  | 0, index => if index = 1 then {PUnit.unit} else ∅
  | Nat.succ depth, index =>
      (Finset.univ : Finset Letter).biUnion fun letter =>
        {letter} ×ˢ accepted mdd depth (child mdd index letter)

@[simp] lemma mem_accepted_zero {mdd : MDD} {index : Nat} {word : Word 0} :
    word ∈ accepted mdd 0 index ↔ index = 1 := by
  cases word
  constructor
  · intro h
    by_contra hne
    simp [accepted, hne] at h
  · intro h
    subst index
    exact Finset.mem_singleton_self _

@[simp] lemma mem_accepted_succ {mdd : MDD} {depth index : Nat}
    {word : Word (Nat.succ depth)} :
    word ∈ accepted mdd (Nat.succ depth) index ↔
      word.2 ∈ accepted mdd depth (child mdd index word.1) := by
  rcases word with ⟨head, tail⟩
  simp [accepted]

private lemma accepted_fibers_disjoint (mdd : MDD) (depth index : Nat) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset Letter))
      (fun letter => {letter} ×ˢ accepted mdd depth (child mdd index letter)) := by
  intro left _ right _ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro word hleft hright
  have hl : word.1 = left := by
    exact Finset.mem_singleton.mp (Finset.mem_product.mp hleft).1
  have hr : word.1 = right := by
    exact Finset.mem_singleton.mp (Finset.mem_product.mp hright).1
  exact hne (hl.symm.trans hr)

/-- The total weight of the language below a node. -/
def acceptedWeight (mdd : MDD) (weights : Letter → Nat)
    (depth index : Nat) : Nat :=
  ∑ word ∈ accepted mdd depth index, wordWeight weights word

lemma acceptedWeight_zero (mdd : MDD) (weights : Letter → Nat) (index : Nat) :
    acceptedWeight mdd weights 0 index = if index = 1 then 1 else 0 := by
  by_cases h : index = 1 <;> simp [acceptedWeight, accepted, wordWeight, h]

lemma acceptedWeight_succ (mdd : MDD) (weights : Letter → Nat)
    (depth index : Nat) :
    acceptedWeight mdd weights (Nat.succ depth) index =
      ∑ letter : Letter, weights letter *
        acceptedWeight mdd weights depth (child mdd index letter) := by
  rw [acceptedWeight, accepted, Finset.sum_biUnion
    (accepted_fibers_disjoint mdd depth index)]
  simp only [Finset.sum_product, Finset.sum_singleton, wordWeight]
  apply Finset.sum_congr rfl
  intro letter _
  rw [acceptedWeight, Finset.mul_sum]

/-! ## Facts reflected by the MDD checker -/

lemma mddCheck_base {mdd : MDD} {weights : Letter → Nat} {exactWeight : Nat}
    (check : mddCheckB weights exactWeight mdd = true) :
    (nodeAt mdd 0).depth = 0 ∧ storedWeight mdd 0 = 0 ∧
    (∀ letter : Letter, child mdd 0 letter = 0) ∧
    (nodeAt mdd 1).depth = 0 ∧ storedWeight mdd 1 = 1 := by
  simp only [mddCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  exact ⟨check.1.1.1.2.1, check.1.1.1.2.2.1,
    check.1.1.1.2.2.2.2,
    check.1.1.2.1, check.1.1.2.2⟩

lemma mddCheck_size {mdd : MDD} {weights : Letter → Nat} {exactWeight : Nat}
    (check : mddCheckB weights exactWeight mdd = true) : 2 ≤ mdd.nodes.size := by
  simp only [mddCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  exact check.1.1.1.1.2

lemma mddCheck_root {mdd : MDD} {weights : Letter → Nat} {exactWeight : Nat}
    (check : mddCheckB weights exactWeight mdd = true) :
    2 ≤ mdd.root ∧ mdd.root < mdd.nodes.size ∧
      (nodeAt mdd mdd.root).depth = 44 ∧
      storedWeight mdd mdd.root = exactWeight := by
  simp only [mddCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  exact check.2

lemma mddCheck_local {mdd : MDD} {weights : Letter → Nat} {exactWeight : Nat}
    (check : mddCheckB weights exactWeight mdd = true) {index : Nat}
    (hindex : 2 ≤ index) (hbound : index < mdd.nodes.size) :
    localNodeB weights mdd index = true := by
  simp only [mddCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  have hall : (List.range (mdd.nodes.size - 2)).all
      (fun offset => localNodeB weights mdd (offset + 2)) = true := check.1.2
  have hoffset : index - 2 < mdd.nodes.size - 2 := by omega
  have hmember : index - 2 ∈ List.range (mdd.nodes.size - 2) :=
    List.mem_range.mpr hoffset
  have hlocal := List.all_eq_true.mp hall (index - 2) hmember
  have heq : index - 2 + 2 = index := by omega
  simpa only [heq] using hlocal

lemma localNode_shape {mdd : MDD} {weights : Letter → Nat} {index : Nat}
    (check : localNodeB weights mdd index = true) :
    (nodeAt mdd index).children.size = 16 ∧
      1 ≤ (nodeAt mdd index).depth ∧ (nodeAt mdd index).depth ≤ 44 := by
  simp only [localNodeB, Bool.and_eq_true, decide_eq_true_eq] at check
  exact ⟨check.1.1.1, check.1.1.2.1, check.1.1.2.2.1⟩

lemma localNode_child {mdd : MDD} {weights : Letter → Nat} {index : Nat}
    (check : localNodeB weights mdd index = true) (letter : Letter) :
    child mdd index letter < index ∧
      (child mdd index letter = 0 ∨
       (child mdd index letter = 1 ∧ (nodeAt mdd index).depth = 1) ∨
       (2 ≤ child mdd index letter ∧
        (nodeAt mdd (child mdd index letter)).depth + 1 =
          (nodeAt mdd index).depth)) := by
  simp only [localNodeB, Bool.and_eq_true, decide_eq_true_eq] at check
  have hchild := List.all_eq_true.mp check.1.2 letter (List.mem_finRange letter)
  exact of_decide_eq_true hchild

lemma localNode_weight {mdd : MDD} {weights : Letter → Nat} {index : Nat}
    (check : localNodeB weights mdd index = true) :
    storedWeight mdd index =
      ∑ letter : Letter, weights letter *
        storedWeight mdd (child mdd index letter) := by
  simp only [localNodeB, Bool.and_eq_true, decide_eq_true_eq] at check
  exact check.2

lemma acceptedWeight_zero_node {mdd : MDD} {weights : Letter → Nat}
    {exactWeight : Nat} (check : mddCheckB weights exactWeight mdd = true) :
    ∀ depth, acceptedWeight mdd weights depth 0 = 0 := by
  intro depth
  induction depth with
  | zero =>
      rw [acceptedWeight_zero]
      simp
  | succ depth ih =>
      rw [acceptedWeight_succ]
      have hzero := (mddCheck_base check).2.2.1
      simp_rw [hzero, ih, Nat.mul_zero, Finset.sum_const_zero]

/-- Local MDD recurrences imply the exact semantic weight at every valid node. -/
theorem acceptedWeight_eq_stored {mdd : MDD} {weights : Letter → Nat}
    {exactWeight : Nat} (check : mddCheckB weights exactWeight mdd = true)
    {index : Nat} (hbound : index < mdd.nodes.size) :
    acceptedWeight mdd weights (nodeAt mdd index).depth index =
      storedWeight mdd index := by
  induction index using Nat.strong_induction_on with
  | h index ih =>
      by_cases hzero : index = 0
      · subst index
        rw [(mddCheck_base check).1, acceptedWeight_zero_node check]
        exact (mddCheck_base check).2.1.symm
      by_cases hone : index = 1
      · subst index
        rw [(mddCheck_base check).2.2.2.1, acceptedWeight_zero]
        simp
        exact (mddCheck_base check).2.2.2.2.symm
      have htwo : 2 ≤ index := by omega
      have hlocal := mddCheck_local check htwo hbound
      have hpositive : 1 ≤ (nodeAt mdd index).depth :=
        (localNode_shape hlocal).2.1
      obtain ⟨depth, hdepth⟩ : ∃ depth,
          (nodeAt mdd index).depth = Nat.succ depth := by
        exact Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hdepth, acceptedWeight_succ, localNode_weight hlocal]
      apply Finset.sum_congr rfl
      intro letter _
      congr 1
      rcases localNode_child hlocal letter with ⟨hless, hchild⟩
      rcases hchild with hchild | hchild | hchild
      · rw [hchild]
        exact (acceptedWeight_zero_node check depth).trans
          (mddCheck_base check).2.1.symm
      · obtain ⟨hchild, honeDepth⟩ := hchild
        rw [hchild]
        have hdepthZero : depth = 0 := by omega
        subst depth
        rw [acceptedWeight_zero]
        simp
        exact (mddCheck_base check).2.2.2.2.symm
      · obtain ⟨_, hchildDepth⟩ := hchild
        have heq : (nodeAt mdd (child mdd index letter)).depth = depth := by
          omega
        rw [← heq]
        exact ih (child mdd index letter) hless (lt_trans hless hbound)

/-- The root accepted language has exactly the integer advertised to the checker. -/
theorem acceptedWeight_root {mdd : MDD} {weights : Letter → Nat}
    {exactWeight : Nat} (check : mddCheckB weights exactWeight mdd = true) :
    acceptedWeight mdd weights 44 mdd.root = exactWeight := by
  have hroot := mddCheck_root check
  rw [← hroot.2.2.1, acceptedWeight_eq_stored check hroot.2.1,
    hroot.2.2.2]

/-! ## Facts reflected by the safety checker -/

lemma mem_conflictPairs {canConflict : Letter → Letter → Bool}
    (left right : Letter) :
    (left, right) ∈ conflictPairs canConflict ↔ canConflict left right = true := by
  simp [conflictPairs]

lemma safeCheck_symmetric {mdd : MDD} {safety : Safety}
    {canConflict : Letter → Letter → Bool}
    (check : safeCheckB canConflict mdd safety = true) (left right : Letter) :
    canConflict left right = canConflict right left := by
  simp only [safeCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  have hleft := List.all_eq_true.mp check.2 left (List.mem_finRange left)
  have hright := List.all_eq_true.mp hleft right (List.mem_finRange right)
  exact eq_of_beq hright

lemma safeCheck_root {mdd : MDD} {safety : Safety}
    {canConflict : Letter → Letter → Bool}
    (check : safeCheckB canConflict mdd safety = true) :
    stateAt safety (layerStart safety 44) = ⟨mdd.root, mdd.root, false⟩ := by
  simp only [safeCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  exact eq_of_beq check.1.2

lemma safeCheck_root_layer {mdd : MDD} {safety : Safety}
    {canConflict : Letter → Letter → Bool}
    (check : safeCheckB canConflict mdd safety = true) :
    layerEnd safety 44 = layerStart safety 44 + 1 := by
  simp only [safeCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  exact check.1.1.2

lemma safeCheck_step {mdd : MDD} {safety : Safety}
    {canConflict : Letter → Letter → Bool}
    (check : safeCheckB canConflict mdd safety = true)
    {depth index : Nat} (hdepth : depth < 45)
    (hlower : layerStart safety depth ≤ index)
    (hupper : index < layerEnd safety depth) :
    safeStepB canConflict mdd safety depth index (stateAt safety index) = true := by
  simp only [safeCheckB, Bool.and_eq_true, decide_eq_true_eq] at check
  have hallLayers : (List.range 45).all (fun depth =>
      decide (layerStart safety depth ≤ layerEnd safety depth ∧
        layerEnd safety depth ≤ safety.states.size) &&
      layerAllB safety depth (fun index state =>
        stateDepthOKB mdd depth state.left &&
        stateDepthOKB mdd depth state.right &&
        decide (state.left ≤ state.right) &&
        safeStepB canConflict mdd safety depth index state)) = true :=
    check.1.1.1.2
  have hlayer := List.all_eq_true.mp hallLayers depth (List.mem_range.mpr hdepth)
  have hall := (Eq.mp (Bool.and_eq_true _ _) hlayer).2
  simp only [layerAllB] at hall
  have hoffset : index - layerStart safety depth <
      layerEnd safety depth - layerStart safety depth := by omega
  have hentry := List.all_eq_true.mp hall (index - layerStart safety depth)
    (List.mem_range.mpr hoffset)
  have heq : layerStart safety depth +
      (index - layerStart safety depth) = index := by omega
  rw [heq] at hentry
  exact (Eq.mp (Bool.and_eq_true _ _) hentry).2

lemma transition_of_check {mdd : MDD} {safety : Safety}
    {canConflict : Letter → Letter → Bool} {depth index : Nat}
    {state : SafeState} (hdepth : 0 < depth)
    (check : transitionB canConflict mdd safety depth index state = true)
    (leftLetter rightLetter : Letter)
    (hcan : canConflict leftLetter rightLetter = true)
    (hleft : child mdd state.left leftLetter ≠ 0)
    (hright : child mdd state.right rightLetter ≠ 0) :
    ∃ successorIndex,
      layerStart safety (depth - 1) ≤ successorIndex ∧
      successorIndex < layerEnd safety (depth - 1) ∧
      stateAt safety successorIndex =
        canonicalState (child mdd state.left leftLetter)
          (child mdd state.right rightLetter)
          (state.different || decide (leftLetter ≠ rightLetter)) := by
  let pairs := conflictPairs canConflict
  have hmem : (leftLetter, rightLetter) ∈ pairs :=
    (mem_conflictPairs leftLetter rightLetter).2 hcan
  let bit := pairs.idxOf (leftLetter, rightLetter)
  have hbit : bit < pairs.length := List.idxOf_lt_length_iff.mpr hmem
  simp only [transitionB, Bool.and_eq_true, decide_eq_true_eq] at check
  have hrow := List.all_eq_true.mp check.2 bit (List.mem_range.mpr hbit)
  have hpair : pairs[bit]! = (leftLetter, rightLetter) := by
    calc
      pairs[bit]! = pairs[bit] := getElem!_pos pairs bit hbit
      _ = (leftLetter, rightLetter) := by
        simpa [bit] using List.getElem_idxOf hbit
  have hpair' : (conflictPairs canConflict)[bit]! =
      (leftLetter, rightLetter) := hpair
  rw [hpair'] at hrow
  simp [hleft, hright] at hrow
  let successorPosition := transitionStart safety index +
    popcountBefore (transitionMask safety index) bit
  let successorLocal := safety.successors[successorPosition]!
  let successorIndex := layerStart safety (depth - 1) + successorLocal
  refine ⟨successorIndex, by simp [successorIndex], ?_, ?_⟩
  · exact hrow.2.1.2
  · simpa [successorIndex, successorLocal, successorPosition] using hrow.2.2

/-! ## Semantic safety -/

/-- A state is semantically safe when every active conservative transition is
again safe and a terminal state has not seen different letters. -/
def StateSafe (mdd : MDD) (canConflict : Letter → Letter → Bool) :
    ∀ depth : Nat, SafeState → Prop
  | 0, state => state.different = false
  | Nat.succ depth, state =>
      ∀ leftLetter rightLetter,
        canConflict leftLetter rightLetter = true →
        child mdd state.left leftLetter ≠ 0 →
        child mdd state.right rightLetter ≠ 0 →
        StateSafe mdd canConflict depth
          (canonicalState (child mdd state.left leftLetter)
            (child mdd state.right rightLetter)
            (state.different || decide (leftLetter ≠ rightLetter)))

/-- Every state listed in a checked layer is semantically safe. -/
theorem listedState_safe {mdd : MDD} {safety : Safety}
    {canConflict : Letter → Letter → Bool}
    (check : safeCheckB canConflict mdd safety = true) :
    ∀ depth, depth ≤ 44 → ∀ index,
      layerStart safety depth ≤ index → index < layerEnd safety depth →
      StateSafe mdd canConflict depth (stateAt safety index) := by
  intro depth
  induction depth with
  | zero =>
      intro _ index hlower hupper
      have hstep := safeCheck_step check (depth := 0) (index := index)
        (by omega) hlower hupper
      simp [safeStepB] at hstep
      exact hstep.1.1
  | succ depth ih =>
      intro hdepth index hlower hupper
      unfold StateSafe
      intro leftLetter rightLetter hcan hleft hright
      have hstep := safeCheck_step check (depth := Nat.succ depth)
        (index := index) (by omega) hlower hupper
      have htransition : transitionB canConflict mdd safety
          (Nat.succ depth) index (stateAt safety index) = true := by
        simpa [safeStepB] using hstep
      obtain ⟨successorIndex, hlower', hupper', heq⟩ :=
        transition_of_check (depth := Nat.succ depth) (index := index)
          (state := stateAt safety index) (by omega) htransition
          leftLetter rightLetter hcan hleft hright
      have hsafe := ih (by omega) successorIndex
        (by simpa using hlower') (by simpa using hupper')
      rw [heq] at hsafe
      exact hsafe

lemma rootState_safe {mdd : MDD} {safety : Safety}
    {canConflict : Letter → Letter → Bool}
    (check : safeCheckB canConflict mdd safety = true) :
    StateSafe mdd canConflict 44 ⟨mdd.root, mdd.root, false⟩ := by
  have hlisted := listedState_safe check 44 (by omega)
    (layerStart safety 44) (le_refl _)
    (by rw [safeCheck_root_layer check]; omega)
  rw [safeCheck_root check] at hlisted
  exact hlisted

lemma accepted_zero_node_empty {mdd : MDD} {weights : Letter → Nat}
    {exactWeight : Nat} (check : mddCheckB weights exactWeight mdd = true) :
    ∀ depth, accepted mdd depth 0 = ∅ := by
  intro depth
  induction depth with
  | zero => simp [accepted]
  | succ depth ih =>
      rw [accepted]
      have hzero := (mddCheck_base check).2.2.1
      simp_rw [hzero, ih]
      ext word
      simp

lemma wordCan_symmetric {canConflict : Letter → Letter → Bool}
    (hsymmetric : ∀ left right, canConflict left right = canConflict right left) :
    ∀ {depth} (left right : Word depth),
      wordCan canConflict left right = wordCan canConflict right left := by
  intro depth
  induction depth with
  | zero =>
      intro left right
      cases left
      cases right
      rfl
  | succ depth ih =>
      intro left right
      rcases left with ⟨leftHead, leftTail⟩
      rcases right with ⟨rightHead, rightTail⟩
      simp only [wordCan, hsymmetric leftHead rightHead, ih leftTail rightTail]

/-- Semantic safety says that two accepted, coordinatewise-conflicting words
are equal.  Canonical state swaps are handled using symmetry. -/
theorem StateSafe.eq_of_accepted {mdd : MDD} {weights : Letter → Nat}
    {exactWeight : Nat} (mddCheck : mddCheckB weights exactWeight mdd = true)
    {canConflict : Letter → Letter → Bool}
    (hsymmetric : ∀ left right, canConflict left right = canConflict right left) :
    ∀ {depth state} {left right : Word depth},
      StateSafe mdd canConflict depth state →
      left ∈ accepted mdd depth state.left →
      right ∈ accepted mdd depth state.right →
      wordCan canConflict left right = true →
      state.different = false ∧ left = right := by
  intro depth
  induction depth with
  | zero =>
      intro state left right hsafe _ _ _
      constructor
      · exact hsafe
      · cases left
        cases right
        rfl
  | succ depth ih =>
      intro state left right hsafe hleftAccepted hrightAccepted hcan
      rcases left with ⟨leftHead, leftTail⟩
      rcases right with ⟨rightHead, rightTail⟩
      have hcanParts : canConflict leftHead rightHead = true ∧
          wordCan canConflict leftTail rightTail = true := by
        simpa only [wordCan, Bool.and_eq_true] using hcan
      have hleftTail : leftTail ∈ accepted mdd depth
          (child mdd state.left leftHead) := by
        exact mem_accepted_succ.mp hleftAccepted
      have hrightTail : rightTail ∈ accepted mdd depth
          (child mdd state.right rightHead) := by
        exact mem_accepted_succ.mp hrightAccepted
      have hleftNonzero : child mdd state.left leftHead ≠ 0 := by
        intro hzero
        rw [hzero, accepted_zero_node_empty mddCheck depth] at hleftTail
        simpa using hleftTail
      have hrightNonzero : child mdd state.right rightHead ≠ 0 := by
        intro hzero
        rw [hzero, accepted_zero_node_empty mddCheck depth] at hrightTail
        simpa using hrightTail
      have hnext := hsafe leftHead rightHead hcanParts.1
        hleftNonzero hrightNonzero
      let leftNode := child mdd state.left leftHead
      let rightNode := child mdd state.right rightHead
      let nextDifferent := state.different || decide (leftHead ≠ rightHead)
      by_cases horder : leftNode ≤ rightNode
      · have hnext' : StateSafe mdd canConflict depth
            ⟨leftNode, rightNode, nextDifferent⟩ := by
          simpa [canonicalState, leftNode, rightNode, nextDifferent, horder] using hnext
        have hrec := ih hnext'
          (by simpa [leftNode] using hleftTail)
          (by simpa [rightNode] using hrightTail) hcanParts.2
        have hdifferent : state.different = false ∧ leftHead = rightHead := by
          simpa [nextDifferent] using hrec.1
        exact ⟨hdifferent.1, by
          apply Prod.ext
          · exact hdifferent.2
          · exact hrec.2⟩
      · have hnext' : StateSafe mdd canConflict depth
            ⟨rightNode, leftNode, nextDifferent⟩ := by
          simpa [canonicalState, leftNode, rightNode, nextDifferent, horder] using hnext
        have htailCan : wordCan canConflict rightTail leftTail = true := by
          rw [← wordCan_symmetric hsymmetric]
          exact hcanParts.2
        have hrec := ih hnext'
          (by simpa [rightNode] using hrightTail)
          (by simpa [leftNode] using hleftTail) htailCan
        have hdifferent : state.different = false ∧ leftHead = rightHead := by
          simpa [nextDifferent] using hrec.1
        exact ⟨hdifferent.1, by
          apply Prod.ext
          · exact hdifferent.2
          · exact hrec.2.symm⟩

theorem accepted_eq_of_can {mdd : MDD} {safety : Safety}
    {weights : Letter → Nat} {exactWeight : Nat}
    (mddCheck : mddCheckB weights exactWeight mdd = true)
    {canConflict : Letter → Letter → Bool}
    (safeCheck : safeCheckB canConflict mdd safety = true)
    {left right : Word 44}
    (hleft : left ∈ accepted mdd 44 mdd.root)
    (hright : right ∈ accepted mdd 44 mdd.root)
    (hcan : wordCan canConflict left right = true) : left = right := by
  exact (StateSafe.eq_of_accepted mddCheck
    (safeCheck_symmetric safeCheck) (rootState_safe safeCheck)
    hleft hright hcan).2

theorem accepted_pairwise {mdd : MDD} {safety : Safety}
    {weights : Letter → Nat} {exactWeight : Nat}
    (mddCheck : mddCheckB weights exactWeight mdd = true)
    {canConflict : Letter → Letter → Bool}
    (safeCheck : safeCheckB canConflict mdd safety = true) :
    ∀ left ∈ accepted mdd 44 mdd.root,
      ∀ right ∈ accepted mdd 44 mdd.root, left ≠ right →
        wordCan canConflict left right = false := by
  intro left hleft right hright hne
  cases h : wordCan canConflict left right with
  | false => rfl
  | true => exact absurd (accepted_eq_of_can mddCheck safeCheck hleft hright h) hne

end MDDCertificate
end ShannonBounds
