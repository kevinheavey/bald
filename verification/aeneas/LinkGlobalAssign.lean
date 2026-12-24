import LinkGlobalTable
import LinkStorageAddress

/-! Feed the bytes decoded at the winning input row to either value
assignment path. A failed read or assignment aborts the replay. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

inductive Mode where
  | general
  | fast (seed : Base)

def value (mode : Mode) (map : Native.SectionMap) (l : Layout) (x : Winning.Row) (s : Binding.Sym)
    (key : Binding.Bytes) : Result (Std.U64 × Std.U64) :=
  if s.shndx.val = shnAbs then do
    let v ← absolute map l x
    ok (v,s.size)
  else
    let ordinary := do
      let v ← sectionValue map l x
      ok (v,s.size)
    match mode with
    | .fast b =>
      if s.shndx.val < 0xff00 ∧ key.val.length < 2^32 then viaFast map b l x key
      else ordinary
    | .general => ordinary

def destination (v size : Std.U64) : Batch.Destination :=
  ⟨v,size,false,none,none,none,false,false,false,false,false,none,none⟩

def fromRow (mode : Mode) (j : Job) (l : Layout) (x : Winning.Row) :
    Result Batch.Destination := do
  let entry ← Binding.rowAt x.bytes x.obj x.index
  match entry with
  | none => fail .panic
  | some (s,key) => do
    let (v,size) ← value mode (Native.mapFor j l) l x s key
    ok (destination v size)

/-- A COMMON winner uses its block and offset. Script assignments
use the plan. All other winners require a physical defining row. -/
def assign (mode : Mode) (r : Request) (j : Job) : Batch.AssignFn := fun l d =>
  if Winning.physical d then
    match Winning.locate r d with
    | none => fail .panic
    | some x => fromRow mode j l x
  else if d.sectionId % LinkIndex.stride = inputCommon then do
    let v ← Storage.address (Native.mapFor j l) l d.sectionId
    ok (destination v (scalar d.size))
  else ok (Batch.translated l d)

theorem ordinaryValue (mode : Mode) {x : Winning.Row} {l : Layout}
    {map : Native.SectionMap} (valid : map.Valid l)
    {s : Binding.Sym} {key : Binding.Bytes} {sec : Nat} (h : Input x s key)
    (ord : Ordinary l x s sec) :
    ∃ v, value mode map l x s key = ok (v,s.size) ∧ v.val = base l x sec + s.value.val := by
  obtain ⟨_,notAbs,tag⟩ := ord.field.physical ord.positive (Nat.lt_trans ord.slot ord.inside)
  change s.shndx.val ≠ shnAbs at notAbs
  obtain ⟨v,eq,addr⟩ := sectionValue_ok valid h ord
  cases mode with
  | general => exact ⟨v, by simp [value,notAbs,eq], addr⟩
  | fast b =>
    by_cases use : s.shndx.val < 0xff00 ∧ key.val.length < 2^32
    · have same : s.shndx.val = sec := by omega
      subst sec
      obtain ⟨u,fast,found⟩ := fastPath b valid h ord use.1 use.2
      exact ⟨u,by simp only [value,ite_eq_right notAbs,ite_eq_left use,fast],found⟩
    · exact ⟨v,by simp only [value,ite_eq_right notAbs,ite_eq_right use,eq]; simp,addr⟩

private theorem encode (v : Std.U64) : (scalar v.val : Std.U64) = v := by
  apply UScalar.eq_of_val_eq
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt v.hmax)

theorem assigned (mode : Mode) {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r) :
    Batch.resolvesTo (assign mode r j) j l := by
  intro a k d live named win
  by_cases raw : Winning.physical d
  · obtain ⟨x,s,key,atRow,h,size,either⟩ := recovered ready image host live named win raw
    have answer : ∃ v, value mode (Native.mapFor j l) l x s key = ok (v,s.size) ∧ target l d = v.val := by
      rcases either with ⟨abs,eq⟩ | ⟨sec,ord,eq⟩
      · exact ⟨s.value, by simp [value,abs,fixed _ l h abs], eq⟩
      · obtain ⟨v,got,addr⟩ := ordinaryValue mode (Native.valid ready image) h ord
        exact ⟨v,got,eq.trans addr.symm⟩
    obtain ⟨v,found,eq⟩ := answer
    simp [assign,fromRow,raw,atRow,h.read.rowAt_ok,found,destination,Batch.translated,eq,← size,encode]
  · by_cases kind : d.sectionId % LinkIndex.stride = inputCommon
    · simp [assign,raw,kind,Storage.target_ok ready image live named win kind,destination,Batch.translated]
    · simp [assign,raw,kind]

end LinkReference.GlobalValue
