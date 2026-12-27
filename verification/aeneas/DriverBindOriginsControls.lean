import DriverBindOriginsWalk
import SymbolStepCases
import ResolveNames
import InputName

/-! Two x86-64 objects spelling x at different string offsets and different
symbol indices. Vary only the second symbol's section or its COMDAT mask. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases
namespace LinkReference.Equivalence.DriverBindOrigins.Controls
open DriverProductionDuplicate (strongRows Located position)
open bald_input_types (ObjectFile)

section
variable {σ τ : Type} [bald_resolve_walk.Foreign σ] [bald_output_apply_types.Foreign τ]
  {us : List (BaldStage.Parsed τ)} {u : BaldStage.Parsed τ}
  {x : bald_output_apply_types.bald_elf_abi.Sym} {f j : Nat}
  {i : Inputs (σ := σ)} {on : bald_resolve_walk.Contents}

/-- Even a perfect spelling and number match cannot turn SHN_UNDEF
into a located definition in the same parsed file. -/
theorem reference (fileAt : us[f]? = some u) (symAt : u.file.symbols.val[j]? = some x)
    (undef : x.st_shndx.val = 0) (id : Nat) : ¬Located us i on id f j := by
  rintro ⟨_,_,_,_,_,_,_,u',_,y,fileAt',_,_,symAt',_,pos,_⟩
  cases Option.some.inj (fileAt'.symm.trans fileAt)
  cases Option.some.inj (symAt'.symm.trans symAt)
  omega

/-- Exclude the original position from strongRows for every number.
The bounds prevent a different visit aliasing the same u32 coordinates. -/
theorem reference_absent {v : ObjectFile (σ := σ)}
    (fileAt : i.files.val[f]? = some v) (same : Carried v u.file)
    (symAt : u.file.symbols.val[j]? = some x) (undef : x.st_shndx.val = 0)
    (fits : ∀ p ∈ places on i.files.val.length,
      p.1 < 2^32 ∧ (on.at_ p.1 p.2).symbol.val < 2^32) (id : Nat) :
    (f,j) ∉ strongRows i on id := by
  rw [same.symbols,List.getElem?_map,Option.map_eq_some_iff] at symAt
  obtain ⟨y,read,rfl⟩ := symAt
  change y.st_shndx.val = 0 at undef
  intro mem
  obtain ⟨o,keep,source⟩ := List.mem_map.mp mem
  obtain ⟨seen,strong⟩ := List.mem_filter.mp keep
  obtain ⟨p,here,visit⟩ := List.mem_filterMap.mp seen
  obtain ⟨sf,sj⟩ := fits p (List.mem_filter.mp here).1
  unfold bald_resolve_walk.row at visit
  cases vf : i.files.val[p.1]? with
  | none => simp [vf] at visit
  | some w =>
    cases wx : w.symbols.val[(on.at_ p.1 p.2).symbol.val]? with
    | none => simp [vf,wx] at visit
    | some z =>
      simp only [vf,wx,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at visit
      subst o
      change ((BitVec.ofNat 32 p.1).toNat,(BitVec.ofNat 32 (on.at_ p.1 p.2).symbol.val).toNat) = _ at source
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sf,Nat.mod_eq_of_lt sj] at source
      cases source
      cases Option.some.inj (vf.symm.trans fileAt)
      cases Option.some.inj (wx.symm.trans read)
      simp [Visit.strong,Visit.live,undef] at strong

#print axioms reference
#print axioms reference_absent
end

private def object (second : Bool) (sectionId : Std.U16) : ObjectFile (σ := Unit) :=
  let z : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
  let x := { symbol 16#u8 with st_name := if second then 2#u32 else 1#u32, st_shndx := sectionId }
  { file (if second then 2#u32 else 1#u32) x with
    symbols := if second then list [z,z,x] (by simp) else list [z,x] (by simp)
    first_global := if second then 2#usize else 1#usize
    sections := list [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
      ⟨0#u32,1#u32,2#u64,0#u64,0#u64,0#u64,0#u32,0#u32,1#u64,0#u64⟩]
    strtab := if second then list [0#u8,0#u8,120#u8,0#u8] else list [0#u8,120#u8,0#u8] }

private def inputs (sectionId : Std.U16) (masked : Bool) : Inputs (σ := Unit) :=
  ⟨list [object false 1#u16,object true sectionId] (by simp),
   list [none,some (.from [false,masked] (by scalar_tac))] (by simp),⟨false,false⟩⟩

private def contents (a b : Occurrence) : bald_resolve_walk.Contents :=
  ⟨fun _ => (0,1),fun f _ => if f = 0 then a else b,fun _ => false⟩

private def both := contents ⟨1#usize,7#u32,false⟩ ⟨2#usize,7#u32,false⟩

theorem rows :
    strongRows (inputs 1#u16 false) both 7 = [(0,1),(1,2)] ∧
    strongRows (inputs 0#u16 false) both 7 = [(0,1)] ∧
    strongRows (inputs 1#u16 true) both 7 = [(0,1)] := by
  exact ⟨rfl,rfl,rfl⟩

theorem rejected {τ : Type} [bald_output_apply_types.Foreign τ] (us : List (BaldStage.Parsed τ)) :
    ¬Located us (inputs 0#u16 false) both 7 1 2 ∧
    ¬Located us (inputs 1#u16 true) both 7 1 2 := by
  constructor <;> intro h
  · have m := h.member
    rw [rows.2.1] at m
    simp at m
  · have m := h.member
    rw [rows.2.2] at m
    simp at m

/-- Single global row per file. Read each spelling from its own
string table, using the translated hash and length as the key. -/
private def offers (i : Inputs (σ := Unit)) :
    bald_resolve_names.number.Symbols (Std.Usize × List Std.U32) where
  enter t f := ok ((0#usize,1#usize),f,t.2)
  identity t _ := do
    let v ← Slice.index_usize i.files t.1
    let x ← Slice.index_usize v.symbols v.first_global
    let (s,_,c) ← bald_input_name.c_str_hash2 (Array.repeat 1026#usize 1#u64) v.strtab x.st_name
    ok (some (c,UScalar.cast .U32 s.len))
  number t _ k := ok (t.1,t.2 ++ [k])

private def numbers : bald_resolve_names.number.Numbers (List ((Std.U64 × Std.U32) × Std.U32)) where
  find_or_add t c len keyed added := match t.find? (·.1 == (c,len)) with
    | some x => ok (x.2,t,added)
    | none => do
      let k ← keyed + added
      let more ← added + 1#u32
      ok (k,t ++ [((c,len),k)],more)

private def assigned (i : Inputs (σ := Unit)) : Option (Nat × List Std.U32) := do
  let (added,(_,ids),_) ← got (bald_resolve_names.number.number_names (offers i) numbers
    (0#usize,[]) [] 2#usize 7#u32)
  return (added.val,ids)

/-- An extra x changes just the length and bytes at the second symbol.
The first and second numbers must now differ. -/
private def longer : Inputs (σ := Unit) :=
  let second := { object true 1#u16 with strtab := list [0#u8,0#u8,120#u8,120#u8,0#u8] }
  { inputs 1#u16 false with files := list [object false 1#u16,second] (by simp) }

#guard assigned longer == some (2,[7#u32,8#u32])

/-- Put the assigned number in each original Occ's high half. Each
test slot accepts only the expected store of 10 + 7. -/
private def regionNames (i : Inputs (σ := Unit)) (a b : Std.U32) : Option (region.Names (σ := Unit)) := do
  let offsets := Std.Array.make 17#usize (0#u32 :: List.replicate 16 1#u32) (by simp)
  let first ← i.files.val[0]?
  let second ← i.files.val[1]?
  let entries (v : ObjectFile (σ := Unit)) (k : Std.U32) : Option (Slice bald_resolve_occ.Occ) := do
    let hi ← got ((UScalar.cast .U64 k) <<< 32#i32)
    return list [⟨UScalar.cast .U32 v.first_global,1#u32,(hi,id)⟩] (by simp)
  let left ← entries first a
  let right ← entries second b
  let slot := list [(0#u32,fun _ : Std.U32 => 17#u32)]
  return ⟨i.files,list [(left,offsets),(right,offsets)] (by simp),list [],list [],list [],
    list [(slot,first.first_global),(slot,second.first_global)] (by simp)⟩

private def occurrence (d : Region Unit) (f : Std.Usize) : Option Occurrence := do
  guard (d.span f.val = (0,1) ∧ d.place (f.val,0) = (f.val,0))
  guard (d.stored d.entries (f.val,0) = some 7)
  let h ← hereOf d.names f.val
  let text ← got (d.names.name f h 0#usize)
  guard (text.val = [120#u8])
  got (d.names.number h d.base 0#usize)

/-- A successful control goes through the same region accesses used
by the general bridge. -/
private theorem reaches {d : Region Unit} {f : Std.Usize} {o : Occurrence}
    (ran : occurrence d f = some o) :
    d.Ready (f.val,0) ∧ nameAt d.walk (d.place (f.val,0)) = 7 := by
  simp only [occurrence,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
  obtain ⟨_,spot,_,assigned,h,here,_,_,_,_,num⟩ := ran
  have guard_ok {p : Prop} [Decidable p] {x : Unit} (test : guard p = some x) : p := by
    by_contra no
    simp [guard,no] at test
  have ready : d.Ready (f.val,0) := by
    refine ⟨h,0#usize,o,here,?_,?_⟩
    · rw [(guard_ok spot).2]; rfl
    · unfold got at num
      rw [← Result.match.isOk]
      revert num
      cases (d.names.number h d.base 0#usize).match <;> simp
  obtain ⟨_,_,_,hit,_⟩ := d.numbered ready (guard_ok assigned)
  exact ⟨ready,hit⟩

#print axioms reaches

/-- Seven reserved numbers. The unkeyed x gets one new number and the
table walks both visits, including references and lost sections. -/
private def run (sectionId : Std.U16) (masked : Bool) :
    Option (Nat × List Nat × List (Nat × Nat) × List Nat) := do
  let i := inputs sectionId masked
  let (added,ids) ← assigned i
  let [a,b] := ids | none
  let ns ← regionNames i a b
  let d : Region Unit := ⟨ns,0#usize,10#u32,false⟩
  let first ← occurrence d 0#usize
  let second ← occurrence d 1#usize
  let on := contents first second
  let t := bald_resolve_walk.table d.names d.shard d.base false d.exclude
  let (init,_) ← got (bald_resolve_shard_state.first_uses.FirstUses.new
    (T := bald_resolve_types.Global (σ := Unit)) (list (List.replicate 8 none)))
  let start := Walk.mk ⟨list [],list [],0#usize⟩ init.cells init.ready
  let (_,_,_,hits) ← got (walk_shard t reports i start (list [])
    ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ [])
  return (added,ids.map (·.val),strongRows i on 7,hits)

#guard run 1#u16 false == some (1,[7,7],[(0,1),(1,2)],[1])
#guard run 0#u16 false == some (1,[7,7],[(0,1)],[])
#guard run 1#u16 true == some (1,[7,7],[(0,1)],[])

#print axioms rows
#print axioms rejected
end LinkReference.Equivalence.DriverBindOrigins.Controls
