import Model.HashTranscript
import Proofs.Hybrid

namespace Shrincs.Security

variable [HashSemantics]
open Stateless

def addPath (addr : Nat → Nat → RawAddress) (h i : Nat) (base : Tree α) : List α → Tree α
  | [] => base
  | x :: xs =>
    let parent := packed (.hash (addr (h+1) (i/2)) (i%2 != 0)) [base,.input x]
    addPath addr (h+1) (i/2) parent xs

def sfPath (p : Position) (base : Tree α) : List α → Tree α
  | [] => base
  | x :: xs =>
    let q : Position := ⟨p.height+1,p.index >>> 1⟩
    sfPath q (packed (.hash (sfMerkle q) (!(p.index &&& 1 == 0))) [base,.input x]) xs

def chainTree (k : WotsKey) (m : Tree α) (vs : List α) :=
  packed (.wots k) (m :: vs.map Tree.input)

def forsAddress (s : Site) (h i : Nat) : RawAddress :=
  slMerkle s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32) (by simp)

def forestTrees (s : Site) : List Nat → List α → List (Tree α)
  | i::is, secret::rest =>
    let leaf := packed (.hash (forsAddress s 0 i)) [.input secret]
    addPath (forsAddress s) 0 i leaf (rest.take Params.forsHeight) ::
      forestTrees s is (rest.drop Params.forsHeight)
  | _, _ => []

def hypertree (base : Tree α) (vs : List α) : List Site → Tree α
  | [] => base
  | s::ss =>
    let block := vs.take 44
    let leaf := chainTree (.sl s.position s.keypair.toUInt32) base (block.take 35)
    let root := addPath (fun h i => slMerkle s.position (.xmss h.toUInt32 i.toUInt32) (by simp))
      0 s.keypair leaf (block.drop 35)
    hypertree root (vs.drop 44) ss

def slTree (sel : Selection) (fors ht : List α) :=
  let s := sel.bottom
  let fpk := packed (.hash (slMerkle s.position (.forsRoots s.keypair.toUInt32) (by simp)))
    (forestTrees s sel.indices fors)
  hypertree fpk ht sel.sites

inductive Header where
  | sf (p : Position) (r : Node) (counter : UInt16)
  | sl (r : Node)
  deriving DecidableEq

structure Opening where
  header : Header
  tree : Tree Node
  /-- Compressed WOTS+C word or forest leaf addresses selected by H_msg_sl. -/
  challenge : Node ⊕ List RawAddress

def opening (pk : StatefulPublicKey) (x : Triple) : Option Opening := do
  match ← decodeSignature x.signature with
  | .stateful s =>
    let f ← (boundMessage x.context pk.slRoot x.message).toOption
    let m := messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f
    let w := grindHash evalHash pk.seed s.position m s.counter
    let ds ← wotsDigits w
    guard (s.chains.length == ds.length)
    return ⟨.sf s.position s.randomizer s.counter,
      sfPath s.position (chainTree (.sf s.position) (.input w) s.chains) s.path, .inl w⟩
  | .stateless s =>
    let f ← (boundMessage x.context pk.sfRoot x.message).toOption
    let sel := select pk s.r f
    return ⟨.sl s.r, slTree sel s.fors.val s.ht.val,
      .inr (sel.indices.map (forsAddress sel.bottom 0))⟩

def Header.root : Header → StatefulPublicKey → Node
  | .sf .., pk => pk.sfRoot
  | .sl .., pk => pk.slRoot

def checked (pk : StatefulPublicKey) (x : Triple) := (opening pk x).filter fun o =>
  (o.tree.eval pk.seed).value.val == (o.header.root pk).val

end Shrincs.Security
