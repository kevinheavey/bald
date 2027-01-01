import IcfPrefilter

/-! One repeated hash, one that shares a single counter, and two that collide in both. -/
open Aeneas Aeneas.Std Result bald_icf_prefilter.duplicates
namespace IcfCountersCases

def answers (hashes : List Std.U64) (h : Std.U64) : Option Bool :=
  match (do
      let some c ← Counters.new 4#usize | fail .undef
      let c ← hashes.foldlM Counters.insert c
      Counters.repeated c h).match with
  | .ok r => some r
  | _ => none

def size (n : Std.Usize) : Option (Nat × Nat) :=
  match (Counters.new n).match with
  | .ok (some c) => some (c.mask.val,c.words.val.length)
  | _ => none

def IcfTwice := answers [0x500000003#u64,0x500000003#u64] 0x500000003#u64
def IcfHalf := answers [0x500000003#u64,0x600000003#u64] 0x500000003#u64
def IcfCollide := answers [0x500000035#u64,0x500000015#u64] 0x500000015#u64
def IcfSize := (size 0#usize,size 5#usize)

/-- Both workers read zero before either sets the two first-visit bits. -/
def IcfRace : Option Bool :=
  let once := 5#u64
  match (do
      let a ← bald_icf_prefilter.early.claim 0#u64 once
      let b ← bald_icf_prefilter.early.claim 0#u64 once
      let c ← bald_icf_prefilter.early.repair a once b
      bald_icf_prefilter.early.shared (a ||| b ||| c) once).match with
  | .ok r => some r
  | _ => none

end IcfCountersCases
