/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShannonBounds.CellCertificate
import Mathlib.Data.Fintype.BigOperators

/-!
# Compact multi-valued decision-diagram certificates

The search result used for the improved `C₇` bound is far too large to print as
a list of words.  This module defines a small, reusable checker for a 16-letter
ordered MDD.  Each node records sixteen children and its exact weighted size.
A second certificate records all reachable pairs of closed-confusable states;
binary search keeps that certificate compact.

The executable checks below are followed by mathematical soundness theorems.
Consequently the large generated data module contains no trusted theorem: it
only proves Boolean equalities by `native_decide`.
-/

namespace ShannonBounds
namespace MDDCertificate

open scoped BigOperators

abbrev Letter := Fin 16

structure Node where
  depth : Nat
  children : Array Nat
  weight : Nat
  deriving Inhabited, Repr

structure SafeState where
  left : Nat
  right : Nat
  different : Bool
  deriving Inhabited, DecidableEq, Repr

structure MDD where
  nodes : Array Node
  root : Nat
  sourceOK : Bool
  deriving Inhabited

structure Safety where
  states : Array SafeState
  offsets : Array Nat
  transitionOffsets : Array Nat
  transitionMasks : Array Nat
  successors : Array Nat
  sourceOK : Bool
  deriving Inhabited

/-! ## Portable decoding -/

private def base64Value (byte : UInt8) : Nat :=
  let n := byte.toNat
  if 65 ≤ n && n ≤ 90 then n - 65
  else if 97 ≤ n && n ≤ 122 then n - 97 + 26
  else if 48 ≤ n && n ≤ 57 then n - 48 + 52
  else if n = 43 then 62
  else if n = 47 then 63
  else 0

/-- Decode the standard padded Base64 used by the generated data file. -/
def decodeBase64 (text : String) : ByteArray := Id.run do
  let input := text.toUTF8
  let mut output := ByteArray.empty
  for group in List.range (input.size / 4) do
    let position := 4 * group
    let a := (input[position]?).getD 61
    let b := (input[position + 1]?).getD 61
    let c := (input[position + 2]?).getD 61
    let d := (input[position + 3]?).getD 61
    let x := base64Value a
    let y := base64Value b
    let z := base64Value c
    let w := base64Value d
    output := output.push (UInt8.ofNat (4 * x + y / 16))
    if c.toNat != 61 then
      output := output.push (UInt8.ofNat (16 * (y % 16) + z / 4))
    if d.toNat != 61 then
      output := output.push (UInt8.ofNat (64 * (z % 4) + w))
  return output

def readByte (bytes : ByteArray) (position : Nat) : Nat :=
  (bytes[position]?).getD 0 |>.toNat

def readNatLE (bytes : ByteArray) (position : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => readByte bytes position + 256 * readNatLE bytes (position + 1) count

def readU32LE (bytes : ByteArray) (position : Nat) : Nat :=
  readNatLE bytes position 4

private def magicB (bytes : ByteArray) (magic : List Nat) : Bool :=
  (List.range magic.length).all fun i =>
    readByte bytes i == magic[i]!

def decodeNode (bytes : ByteArray) (index : Nat) : Node :=
  let position := 16 + 113 * index
  { depth := readByte bytes position
    children := (List.range 16 |>.map fun i =>
      readU32LE bytes (position + 1 + 4 * i)).toArray
    weight := readNatLE bytes (position + 65) 48 }

def decodeState (bytes : ByteArray) (index : Nat) : SafeState :=
  let position := 196 + 9 * index
  { left := readU32LE bytes position
    right := readU32LE bytes (position + 4)
    different := readByte bytes (position + 8) != 0 }

/-- Decode the MDD.  `sourceOK` checks its magic value and exact byte length. -/
def decodeMDD (mddBytes : ByteArray) : MDD :=
  let nodeCount := readU32LE mddBytes 8
  let root := readU32LE mddBytes 12
  let nodes := (List.range nodeCount |>.map (decodeNode mddBytes)).toArray
  let mddMagic := [67, 55, 77, 68, 68, 48, 48, 49] -- `C7MDD001`
  { nodes := nodes
    root := root
    sourceOK := magicB mddBytes mddMagic &&
      mddBytes.size == 16 + 113 * nodeCount }

/-- Decode safe-pair states and their directly indexed transitions. -/
def decodeSafety (safeBytes transitionBytes : ByteArray) : Safety :=
  let stateCount := readU32LE safeBytes 8
  let transitionStateCount := readU32LE transitionBytes 8
  let transitionCount := readU32LE transitionBytes 12
  let offsets := (List.range 46 |>.map fun i => readU32LE safeBytes (12 + 4 * i)).toArray
  let states := (List.range stateCount |>.map (decodeState safeBytes)).toArray
  let transitionOffsets := (List.range (transitionStateCount + 1) |>.map fun i =>
    readU32LE transitionBytes (16 + 4 * i)).toArray
  let maskStart := 16 + 4 * (transitionStateCount + 1)
  let transitionMasks := (List.range transitionStateCount |>.map fun i =>
    readNatLE transitionBytes (maskStart + 8 * i) 8).toArray
  let successorStart := maskStart + 8 * transitionStateCount
  let successors := (List.range transitionCount |>.map fun i =>
    readNatLE transitionBytes (successorStart + 2 * i) 2).toArray
  let safeMagic := [67, 55, 83, 65, 70, 69, 48, 49] -- `C7SAFE01`
  let transitionMagic := [67, 55, 84, 82, 65, 78, 83, 49] -- `C7TRANS1`
  { states := states
    offsets := offsets
    transitionOffsets := transitionOffsets
    transitionMasks := transitionMasks
    successors := successors
    sourceOK := magicB safeBytes safeMagic && magicB transitionBytes transitionMagic &&
      safeBytes.size == 196 + 9 * stateCount &&
      transitionStateCount == stateCount &&
      transitionBytes.size == 16 + 4 * (transitionStateCount + 1) +
        8 * transitionStateCount + 2 * transitionCount }

/-! ## Executable checker -/

def nodeAt (mdd : MDD) (index : Nat) : Node :=
  mdd.nodes[index]!

def child (mdd : MDD) (index : Nat) (letter : Letter) : Nat :=
  (nodeAt mdd index).children[letter.val]!

def storedWeight (mdd : MDD) (index : Nat) : Nat :=
  (nodeAt mdd index).weight

def localNodeB (weights : Letter → Nat)
    (mdd : MDD) (index : Nat) : Bool :=
  let node := nodeAt mdd index
  let shapeOK := decide (
    node.children.size = 16 ∧ 1 ≤ node.depth ∧ node.depth ≤ 44 ∧
    ∃ letter : Letter, child mdd index letter ≠ 0)
  let childrenOK := (List.finRange 16).all fun letter =>
    let next := child mdd index letter
    decide (next < index ∧
      (next = 0 ∨
       (next = 1 ∧ node.depth = 1) ∨
       (2 ≤ next ∧ (nodeAt mdd next).depth + 1 = node.depth)))
  let weightOK := decide (node.weight =
    ∑ letter : Letter, weights letter * storedWeight mdd
      (child mdd index letter))
  shapeOK && childrenOK && weightOK

def mddCheckB (weights : Letter → Nat) (exactWeight : Nat)
    (mdd : MDD) : Bool :=
  mdd.sourceOK &&
  decide (2 ≤ mdd.nodes.size) &&
  decide ((nodeAt mdd 0).depth = 0 ∧ (nodeAt mdd 0).weight = 0 ∧
    (nodeAt mdd 0).children.size = 16 ∧
    ∀ letter : Letter, child mdd 0 letter = 0) &&
  decide ((nodeAt mdd 1).depth = 0 ∧ (nodeAt mdd 1).weight = 1) &&
  (List.range (mdd.nodes.size - 2)).all
    (fun offset => localNodeB weights mdd (offset + 2)) &&
  decide (2 ≤ mdd.root ∧ mdd.root < mdd.nodes.size ∧
    (nodeAt mdd mdd.root).depth = 44 ∧
    storedWeight mdd mdd.root = exactWeight)

def layerStart (safety : Safety) (depth : Nat) : Nat :=
  safety.offsets[depth]!

def layerEnd (safety : Safety) (depth : Nat) : Nat :=
  safety.offsets[depth + 1]!

def stateAt (safety : Safety) (index : Nat) : SafeState :=
  safety.states[index]!

def canonicalState (left right : Nat) (different : Bool) : SafeState :=
  if left ≤ right then ⟨left, right, different⟩ else ⟨right, left, different⟩

def stateDepthOKB (mdd : MDD) (depth index : Nat) : Bool :=
  index != 0 && index < mdd.nodes.size &&
    if index == 1 then depth == 0 else (nodeAt mdd index).depth == depth

def conflictPairs (canConflict : Letter → Letter → Bool) : List (Letter × Letter) :=
  (List.finRange 16).flatMap fun left =>
    (List.finRange 16).filterMap fun right =>
      if canConflict left right then some (left, right) else none

def popcountBefore (mask bits : Nat) : Nat :=
  (List.range bits).foldl (fun count bit =>
    if mask.testBit bit then count + 1 else count) 0

def transitionStart (safety : Safety) (index : Nat) : Nat :=
  safety.transitionOffsets[index]!

def transitionEnd (safety : Safety) (index : Nat) : Nat :=
  safety.transitionOffsets[index + 1]!

def transitionMask (safety : Safety) (index : Nat) : Nat :=
  safety.transitionMasks[index]!

def transitionB (canConflict : Letter → Letter → Bool)
    (mdd : MDD) (safety : Safety) (depth index : Nat) (state : SafeState) : Bool :=
  let pairs := conflictPairs canConflict
  let mask := transitionMask safety index
  decide (transitionEnd safety index - transitionStart safety index =
    popcountBefore mask pairs.length) &&
  (List.range pairs.length).all fun bit =>
    let pair := pairs[bit]!
    let left := child mdd state.left pair.1
    let right := child mdd state.right pair.2
    let active := left != 0 && right != 0
    active == mask.testBit bit &&
      if !active then true
      else
        let successorPosition := transitionStart safety index +
          popcountBefore mask bit
        let successorLocal := safety.successors[successorPosition]!
        let successorIndex := layerStart safety (depth - 1) + successorLocal
        successorPosition < safety.successors.size &&
        successorIndex < layerEnd safety (depth - 1) &&
        stateAt safety successorIndex ==
          canonicalState left right
            (state.different || decide (pair.1 ≠ pair.2))

def safeStepB (canConflict : Letter → Letter → Bool)
    (mdd : MDD) (safety : Safety) (depth index : Nat) (state : SafeState) : Bool :=
  if depth = 0 then
    !state.different && transitionMask safety index == 0 &&
      transitionStart safety index == transitionEnd safety index
  else transitionB canConflict mdd safety depth index state

def layerAllB (safety : Safety) (depth : Nat)
    (predicate : Nat → SafeState → Bool) : Bool :=
  let start := layerStart safety depth
  let finish := layerEnd safety depth
  (List.range (finish - start)).all fun offset =>
    predicate (start + offset) (stateAt safety (start + offset))

def safeCheckB (canConflict : Letter → Letter → Bool)
    (mdd : MDD) (safety : Safety) : Bool :=
  mdd.sourceOK && safety.sourceOK &&
  decide (safety.offsets.size = 46) &&
  decide (safety.transitionOffsets.size = safety.states.size + 1 ∧
    safety.transitionMasks.size = safety.states.size) &&
  decide (layerStart safety 0 = 0 ∧
    layerEnd safety 44 = safety.states.size) &&
  decide (transitionStart safety 0 = 0 ∧
    transitionEnd safety (safety.states.size - 1) = safety.successors.size) &&
  decide ((conflictPairs canConflict).length = 64) &&
  (List.range 45).all (fun depth =>
    decide (layerStart safety depth ≤ layerEnd safety depth ∧
      layerEnd safety depth ≤ safety.states.size) &&
    layerAllB safety depth (fun index state =>
      stateDepthOKB mdd depth state.left &&
      stateDepthOKB mdd depth state.right &&
      decide (state.left ≤ state.right) &&
      safeStepB canConflict mdd safety depth index state)) &&
  decide (layerEnd safety 44 = layerStart safety 44 + 1) &&
  stateAt safety (layerStart safety 44) ==
    ⟨mdd.root, mdd.root, false⟩ &&
  (List.finRange 16).all fun left =>
    (List.finRange 16).all fun right =>
      canConflict left right == canConflict right left

def fullCheckB (weights : Letter → Nat) (canConflict : Letter → Letter → Bool)
    (exactWeight : Nat) (mdd : MDD) (safety : Safety) : Bool :=
  mddCheckB weights exactWeight mdd && safeCheckB canConflict mdd safety

end MDDCertificate
end ShannonBounds
