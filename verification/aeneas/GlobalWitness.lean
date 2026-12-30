import GlobalStage

/-! The hypotheses of `GlobalStage.chosen` and `GlobalStage.taken` can hold together: one object defines `_start` and takes the address of
`_end`, which the linker defines. -/
open Aeneas Aeneas.Std Result
namespace GlobalWitness
open LinkObjects LinkResolve LinkReference LinkPlan BaldStage
open bald_output_apply_types
set_option maxRecDepth 16384

/-- The bytes of the object, eight in each number. `_start` is a `ret` with the address of `_end` behind it. -/
def words : List Nat := [
  0x10102464c457f,0,0x1003e0001,0,0,232,0x4000000000,0x5000600400000,195,0,0,0,0,0x1001000000001,0,0,0x1000000008,0,0,
  0x74726174735f00,0x646e655f,1,0x200000001,0,0x6261746d79732e00,0x6261747274732e00,0x7472747368732e00,0x616c65722e006261,
  0x747865742e,0,0,0,0,0,0,0,0,0x100000020,6,0,64,9,0,1,0,0x40000001b,64,0,168,24,0x100000003,8,24,0x200000001,0,0,80,72,
  0x100000004,8,24,0x300000009,0,0,152,13,0,1,0,0x300000011,0,0,192,38,0,1,0]

def object : ByteArray := ⟨(words.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w / 256^i)).toArray⟩

def ending : SymbolName := ⟨LinkReserved.ascii "_end",by decide,by decide,by decide⟩

def demand : Equivalence.Demand := ⟨.ordinary,{regular := [object]},false,[0]⟩

/-- The options with the value that Bald gives `_end`. -/
def options : LinkOptions := {definitions := [⟨ending,0x402009,none⟩]}

def decoded : Input × List Part × List Absolute := match decodeWith [object] [] options .reference with | .ok x => x | .error _ => ⟨⟨[],[],.gnu⟩,[],[]⟩
def info : Relr.Elf.Objects.FileInfo := match Relr.Elf.Objects.readInfoAs 8 1 object with | .ok f => f | .error _ => ⟨#[],0,#[]⟩

theorem decodes : decodeWith [object] [] options .reference = .ok (decoded.1,decoded.2.1,decoded.2.2) := by
  have good : (decodeWith [object] [] options .reference).isOk = true := by decide +kernel
  unfold decoded
  split
  · assumption
  · rename_i h; rw [h] at good; cases good

theorem reads : Relr.Elf.Objects.readInfoAs 8 1 object = .ok info := by
  have good : (Relr.Elf.Objects.readInfoAs 8 1 object).isOk = true := by decide +kernel
  unfold info
  split
  · assumption
  · rename_i h; rw [h] at good; cases good

def start : List Nat := LinkReserved.ascii "_start"

/-! ## What the reference makes of it -/

theorem symbols : info.symbols.toList.map (fun s => (s.name,s.binding)) = [([],0),(start,1),(ending.bytes,1)] := by decide +kernel
theorem start_wins : oracle decoded.1 (key start) = some ⟨key start,1,0,1,0,0,none⟩ := by decide +kernel
theorem end_wins : oracle decoded.1 (key ending.bytes) = some ⟨key ending.bytes,0,0x402009,1,0,0,none⟩ := by decide +kernel
theorem parts : decoded.2.1.map (·.block.id) = [1] := by decide +kernel
theorem plain : ∀ o ∈ select decoded.1, o.linkonce.entries = [] := by decide +kernel
theorem keeps : discarded decoded.1 = [] := by decide +kernel

/-! ## What Bald makes of it -/

instance : Foreign Unit := ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

def letters (n : List Nat) (small : n.length ≤ 16 := by decide) : Slice Std.U8 :=
  .from (n.map fun c => UScalar.ofNatCore (c % 256) (Nat.mod_lt _ (by decide))) (by simp; scalar_tac)

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact Array.repeat _ 0#u32 | exact "" | exact id | constructor!)

def file : bald_input_types.ObjectFile (σ := Unit) :=
  { (by blank : bald_input_types.ObjectFile (σ := Unit)) with
    symbols := .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩] (by scalar_tac), first_global := 1#usize }

def global (n : Slice Std.U8) (d : bald_resolve_types.Definition) : bald_resolve_types.Global (σ := Unit) :=
  { (by blank : bald_resolve_types.Global (σ := Unit)) with «name» := n, «def» := d }

def files : List (Parsed Unit) := [⟨file,fun _ => []⟩]
def match_ : Match := ⟨[0],none,fun _ s => s,fun _ s => s⟩

/-- Bald binds the first name to the symbol 1 of the file, and defines the second itself. -/
def binding : Binding Unit :=
  ⟨[global (letters start) (.Section ⟨0#u32,1#u32⟩),global (letters ending.bytes) .LinkerDefined],[[0#u32,1#u32]],fun _ _ => false⟩

/-- The values of the two globals after the loop. -/
def finals : List bald_layout_assign_values.bald_input_types.SymbolValue := [0x401000#u64,0x402009#u64]

def places : Addresses :=
  { outputs := [], segments := [], page := 4096, tls := none, index := none, headers := 0, finish := 0
    values := fun _ s => if s = 1 then 0x401000 else 0x402009, entry := 0x401000 }

private theorem row {s : Relr.Elf.Objects.Symbol} {k : Nat} (at_ : info.symbols[k]? = some s) (global_ : s.binding ≠ 0) :
    k = 1 ∧ s.name = start ∨ k = 2 ∧ s.name = ending.bytes := by
  have all := symbols
  have here : (info.symbols.toList.map fun s => (s.name,s.binding))[k]? = some (s.name,s.binding) := by
    rw [List.getElem?_map,Array.getElem?_toList,at_]; rfl
  rw [all] at here
  match k with
  | 0 => simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at here; exact absurd here.2.symm global_
  | 1 => simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at here; exact .inl ⟨rfl,here.1.symm⟩
  | 2 => simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at here; exact .inr ⟨rfl,here.1.symm⟩
  | k + 3 => simp at here

/-- The symbols of the only file. -/
private theorem uses {f k : Nat} {s : Relr.Elf.Objects.Symbol} (use : SameUse demand [object] match_ f k s) :
    f = 0 ∧ info.symbols[k]? = some s := by
  obtain ⟨files,old,new,a,g,n,⟨ms,group,rfl⟩,raw,slot,at_,_,readg,_,row⟩ := use.intro
  cases group
  match f with
  | 0 =>
    simp only [match_,List.getElem?_cons_zero,Option.some.injEq] at slot
    subst slot
    simp only [demand,List.append_nil,List.getElem?_cons_zero,Option.some.injEq] at at_
    subst at_
    cases reads.symm.trans readg
    exact ⟨rfl,row⟩
  | f + 1 => simp at raw

theorem used {k : Nat} {s : Relr.Elf.Objects.Symbol} (at_ : info.symbols[k]? = some s) : SameUse demand [object] match_ 0 k s :=
  ⟨⟨[object],object,object,info,info,0,⟨[],rfl,rfl⟩,rfl,rfl,rfl,reads,reads,(Array.getElem?_eq_some_iff.mp at_).choose,at_⟩⟩

theorem read : Decoded demand options decoded.1 decoded.2.1 := ⟨⟨[],decoded.2.2,rfl,decodes⟩⟩

private theorem named {n : Slice Std.U8} {d x} (h : bald_resolve_types.Global.impl.name (global n d) = ok x) : x = n := by
  have h : (ok n : Result (Slice Std.U8)) = ok x := h
  simp only [Result.ok.injEq] at h
  exact h.symm

private theorem number : bald_input_types.ObjectFile.sym_shndx file 1#usize = ok 1#u32 := by
  have at_ : file.symbols.index_usize 1#usize = ok ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩ := by simp [Slice.index_usize,file]
  unfold bald_input_types.ObjectFile.sym_shndx
  rw [at_]
  simp [bald_elf_types.SHN_XINDEX]
  rfl

theorem bound : Bound demand [object] files match_ binding options decoded.1 decoded.2.1 where
  names f k s use global_ := by
    obtain ⟨rfl,at_⟩ := uses use
    rcases row at_ global_ with ⟨rfl,named⟩ | ⟨rfl,named⟩
    · refine ⟨_,rfl,.inl ⟨_,by rw [named]; exact start_wins,_,_,1#usize,1#u32,rfl,rfl,rfl,number,rfl,.inl ⟨rfl,rfl⟩⟩⟩
    · refine ⟨_,rfl,.inl ?_⟩
      show ∀ t, oracle decoded.1 (key s.name) = some t → ∀ p ∈ decoded.2.1, p.block.id ≠ t.sectionId
      intro t win p mem own
      rw [named,end_wins] at win
      cases win
      have := List.mem_map_of_mem (f := fun p : Part => p.block.id) mem
      rw [parts,own] at this
      simp at this
  undefined _ g mem weak := by
    simp only [binding,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rcases weak with h | h <;> cases h
  own n is t win := by
    refine .inr fun p mem at_ => ?_
    obtain ⟨g,here,def_,x,named_,rfl⟩ := is
    simp only [binding,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl
    · cases def_
    · obtain rfl := named named_
      rw [show (letters ending.bytes).val.map (·.val) = ending.bytes by decide +kernel,end_wins] at win
      cases win
      have := List.mem_map_of_mem (f := fun p : Part => p.block.id) mem
      rw [parts,at_] at this
      simp at this
  groups f sec _ _ := by rw [keeps]; simp [binding]

theorem interned : GlobalStage.Interned demand [object] files match_ binding where
  once j k g h x y a c e e' same := by
    have get {j : Nat} {g} (a : binding.globals[j]? = some g) :
        j = 0 ∧ g = global (letters start) (.Section ⟨0#u32,1#u32⟩) ∨ j = 1 ∧ g = global (letters ending.bytes) .LinkerDefined := by
      match j with
      | 0 => cases a; exact .inl ⟨rfl,rfl⟩
      | 1 => cases a; exact .inr ⟨rfl,rfl⟩
      | j + 2 => simp [binding] at a
    rcases get a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases get c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first
      | rfl
      | (obtain rfl := GlobalWitness.named e
         obtain rfl := GlobalWitness.named e'
         exact absurd same (by decide +kernel))
  spelt f k s g use global_ found := by
    obtain ⟨rfl,at_⟩ := uses use
    rcases row at_ global_ with ⟨rfl,named⟩ | ⟨rfl,named⟩
    · cases found; exact ⟨_,rfl,by rw [named]; decide +kernel⟩
    · cases found; exact ⟨_,rfl,by rw [named]; decide +kernel⟩

private theorem taken_ : ∀ f k (n : Nat) g v, binding.of files f k = some g → binding.globals[n]? = some g → finals[n]? = some v →
    places.values f k = v.val := by
  intro f k n g v found at_ new
  match f with
  | f + 1 => simp [Binding.of,files] at found
  | 0 =>
    match k with
    | 0 => cases found
    | 1 =>
      cases found
      match n with
      | 0 => cases new; rfl
      | 1 => cases at_
      | n + 2 => simp [binding] at at_
    | 2 =>
      cases found
      match n with
      | 0 => cases at_
      | 1 => cases new; rfl
      | n + 2 => simp [binding] at at_
    | k + 3 => simp [Binding.of,files,file,binding] at found

private theorem symbol {k : Nat} {n : List Nat} (h : (info.symbols.toList.map fun s => (s.name,s.binding))[k]? = some (n,1)) :
    ∃ s, info.symbols[k]? = some s ∧ s.name = n ∧ s.binding ≠ 0 := by
  rw [List.getElem?_map,Array.getElem?_toList] at h
  obtain ⟨s,at_,eq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s,at_,congrArg Prod.fst eq,by rw [show s.binding = 1 from congrArg Prod.snd eq]; decide⟩

theorem follows : ∀ p ∈ decoded.2.1, p.block.linkOrder = none := by decide +kernel

/-- **The program starts at `_start`.** All hypotheses of `GlobalStage.taken` hold. -/
theorem started : places.entry = places.values 0 1 := by
  obtain ⟨s,at_,named,global_⟩ := symbol (k := 1) (n := start) (by rw [symbols]; rfl)
  obtain ⟨p,mp,own⟩ : ∃ p ∈ decoded.2.1, p.block.id = 1 := by
    have : 1 ∈ decoded.2.1.map (·.block.id) := by rw [parts]; exact List.mem_singleton.mpr rfl
    exact List.mem_map.mp this
  refine GlobalStage.taken bound interned (news := finals) (spelling := start) ⟨0,_,_,rfl,rfl,⟨_,rfl,by decide +kernel⟩,fun _ _ _ => rfl⟩
    taken_ (used at_) global_ named (by rw [named]; exact start_wins) mp own ?_
  rintro (lost | ⟨-,-,none_⟩)
  · generalize (⟨key start,1,0,1,0,0,none⟩ : Defn).sectionId = id at lost
    cases lost with
    | group h => rw [keeps] at h; cases h
    | follower mq link => rw [follows _ mq] at link; cases link
    | orphan mq link => rw [follows _ mq] at link; cases link
  · exact none_ p mp own

/-- **`_end` has Bald's value in the reference too.** All hypotheses of `GlobalStage.chosen` hold. -/
theorem ended : places.values 0 2 = 0x402009 := by
  obtain ⟨s,at_,named,global_⟩ := symbol (k := 2) (n := ending.bytes) (by rw [symbols]; rfl)
  refine GlobalStage.chosen (used := fun _ => True) read (fun n _ own win => ?_) plain (by decide) interned (fun f k s u use found => ?_)
    (fun f k s u use _ found made x mem same => ?_) 0 2 s _ _ (used at_) trivial rfl rfl (by rw [named]; exact end_wins)
  · obtain ⟨g,mem,made,x,called,rfl⟩ := own
    simp only [binding,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · cases made
    · obtain rfl := GlobalWitness.named called
      exact ⟨_,List.mem_singleton.mpr rfl,by decide +kernel⟩
  · obtain ⟨rfl,at_⟩ := uses use
    intro zero
    have here : (info.symbols.toList.map fun s => (s.name,s.binding))[k]? = some (s.name,s.binding) := by
      rw [List.getElem?_map,Array.getElem?_toList,at_]; rfl
    rw [symbols,zero] at here
    match k with
    | 0 => cases found
    | 1 => simp at here
    | 2 => simp at here
    | k + 3 => simp at here
  · obtain ⟨rfl,at_⟩ := uses use
    cases List.mem_singleton.mp mem
    match k with
    | 0 => cases found
    | 1 => cases found; cases made
    | 2 => rfl
    | k + 3 => simp [Binding.of,files,file,binding] at found

/-! ## Values for Bald's own names -/

/-- The linker defines `_end`, at first with the value zero. -/
def choice : Named.Choice := {symbols := [⟨ending,.memoryEnd⟩]}

theorem given : (choice.request demand.request).options.definitions = [⟨ending,0,none⟩] := rfl

/-- **The reference can give `_end` the value that Bald gives it.** All hypotheses of `GlobalStage.values_exist` and `GlobalStage.valued` hold. -/
theorem revalued : ∃ v, (∀ k, v k < 2^64) ∧ v (key ending.bytes) = 0x402009 ∧
    GlobalStage.Valued demand [object] files match_ binding places ((choice.give v fun _ => 0).request demand.request).options fun _ => True := by
  have global_ (f k s u) (use : SameUse demand [object] match_ f k s) (found : binding.of files f k = some u) : s.binding ≠ 0 := by
    obtain ⟨rfl,at_⟩ := uses use
    intro zero
    have here : (info.symbols.toList.map fun s => (s.name,s.binding))[k]? = some (s.name,s.binding) := by
      rw [List.getElem?_map,Array.getElem?_toList,at_]; rfl
    rw [symbols,zero] at here
    match k with
    | 0 => cases found
    | 1 => simp at here
    | 2 => simp at here
    | k + 3 => simp at here
  obtain ⟨v,leaves,small,own⟩ := GlobalStage.values_exist (used := fun _ => True) interned (c := choice) (news := finals) (Nat.le_refl _) taken_ global_
    (by rw [given]; exact List.nodup_singleton _) (by rw [given]; decide) (fun _ no => nomatch no)
  obtain ⟨s,at_,named,_⟩ := symbol (k := 2) (n := ending.bytes) (by rw [symbols]; rfl)
  exact ⟨v,small,named ▸ own 0 2 s _ (used at_) trivial rfl rfl,GlobalStage.valued leaves own⟩

#print axioms revalued
#print axioms started
#print axioms ended
end GlobalWitness
