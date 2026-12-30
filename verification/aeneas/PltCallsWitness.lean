import PltCalls
import CoreLinkSplit

/-! A file for which all hypotheses of `PltCalls.delivers` hold: a program that calls the function `f` of a library through the only entry of its PLT, with lazy
binding. It has 600 bytes, one segment for code and one for data, a dynamic section, and a word of the GOT with the address of `f`. Its code
calls `f` and then loads its address. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline
open PltWriter SystemLink SystemLink.Meaning
open SystemLink.Stages (four distance head through)
namespace PltCallsWitness
open private parse from SystemLinkAudit

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,0,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,1,0,0,0,0,0,0,128,1,0,0,0,0,0,0,0,16,0,0,0,0,0,0,1,0,0,0,6,0,0,0,128,1,0,0,0,0,0,0,128,17,0,0,0,0,0,0,128,17,0,0,
  0,0,0,0,216,0,0,0,0,0,0,0,216,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,128,1,0,0,0,0,0,0,128,17,0,0,0,0,0,0,128,17,0,0,0,0,0,0,176,0,0,0,0,0,0,0,176,0,0,
  0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,0,0,0,0,0,0,80,18,0,0,0,0,0,0,
  6,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,72,18,0,0,0,0,0,0,7,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,255,53,226,16,0,0,255,37,228,16,0,0,144,144,144,144,255,37,226,16,0,0,104,0,0,
  0,0,233,224,255,255,255,232,235,255,255,255,72,139,5,212,16,0,0,195,144,144,144,5,0,0,0,0,0,0,0,24,1,0,0,0,0,0,0,6,0,0,0,0,0,0,0,232,0,0,0,0,0,0,0,10,0,0,0,0,0,
  0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,48,18,0,0,0,0,0,0,2,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,56,1,0,0,0,0,0,0,7,0,0,
  0,0,0,0,0,32,1,0,0,0,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,102,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  let still := fun (a n : Nat) => (v.writes bytes).all fun w => w.1+w.2 ≤ a || a+n ≤ w.1
  let writable := fun (a n : Nat) => v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz
  v.offset bytes 336 32 == some 336 && (v.allows 5 336 32 && !writable 336 32 && still 336 32) && v.offset bytes 0x1230 32 == some 560 && v.offset bytes 312 24 == some 312 &&
    v.offset bytes 0x1238 16 == some 568 &&
    v.tags.lookup 23 == some 312 && v.tags.lookup 2 == some 24 && v.tags.lookup 3 == some 0x1230 && (v.segments.any fun s => s.kind == 2 && s.vaddr == 0x1180) && !v.eager &&
    v.symbol bytes 1 == some ⟨[102],false,0,none,none⟩ && v.writes bytes == [(0x1250,8),(0x1248,8),(0x1238,16)] && v.machine == .x86 &&
    v.offset bytes 368 16 == some 368 && v.allows 5 368 16 && !writable 368 16 && v.entries == [⟨0x1250,6,1,0⟩,⟨0x1248,7,1,0⟩] &&
    v.allows 2 0x1248 16 && v.tags.lookup 20 == some 7 && v.tags.lookup 0x6ffffff9 == none &&
    (v.kind == 3 && v.tags.lookup 12 == none && v.tags.lookup 13 == none && (v.segments.find? (·.kind == 0x6474e552)).isNone && (v.access.filter (·.1.kind == 0x6474e553)).isEmpty)

theorem opens : ∃ f, File.open bytes none = .ok f ∧ facts f.view = true := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 none = .ok w ∧ w.writes bytes = [(0x1250,8),(0x1248,8),(0x1238,16)] ∧
      (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧ facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    have : (match parse bytes .x86 none with
      | .error _ => false
      | .ok w => w.writes bytes == [(0x1250,8),(0x1248,8),(0x1238,16)] && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) &&
          facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true := by decide +kernel
    split at this
    · cases this
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at this
      exact ⟨w,ok,this.1.1,by simp [this.1.2],this.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = #[(0x1238,16),(0x1248,8),(0x1250,8)] := by
      unfold View.spans
      rw [writes]
      simp [List.mergeSort]
    rw [this]; decide
  have read : View.read bytes .x86 none = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order]; rfl⟩
  cases h : File.open bytes none with
  | error =>
    unfold File.open at h
    split at h
    · cases h
    · rename_i e; rw [read] at e; cases e
  | ok f =>
    refine ⟨f,rfl,?_⟩
    unfold File.open at h
    split at h
    · rename_i e; rw [read] at e; cases e; cases h; exact all
    · cases h

def function : SharedSymbol := ⟨"f",none,false,1,2,0,true,false,0x1000,1,false,1,false⟩
def library : SharedFile := ⟨"libf.so",.x86,"libf.so",[],#[function],[],[],none,0,false,[]⟩
def asked : Global := ⟨"f",.shared 0 0,false,true,true,false,false,0,false⟩
/-- `call f@PLT`, `mov f@GOTPCREL(%rip), %rax`, `ret`. -/
def code : Contribution := ⟨1,".text",1,6,16,16,0,0,⟨#[0xe8,0,0,0,0,0x48,0x8b,0x05,0,0,0,0,0xc3,0x90,0x90,0x90]⟩,
  #[{offset := 1, code := 4, symbol := 1, addend := -4},{offset := 8, code := 42, symbol := 1, addend := -4}]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,code], symbols := #[default,⟨"f",1,0,0,.undefined,0,0,0⟩], comdats := [], groups := [], features := 0,
                            markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,some 0]], globals := #[asked], libraries := #[library]}

/-- The program asks for `f`, which its library defines. -/
def program : Selection := {options := default, atoms := #[⟨0,code⟩], link := ⟨resolved,#[1]⟩}

/-- The code is at 368. -/
def places : Places := {count := 2, base := ({} : Std.HashMap Section Nat).insert (0,1) 368}

theorem kind : program.plan.kind 0 = 2 := by decide +kernel
theorem bound_ : program.plan.dynamic 0 = true ∧ (program.link.place 0 != .missing) = true := by decide +kernel
/-- It asks for no version. -/
theorem version : (⟨program,places,f⟩ : Case).version 0 = none := rfl

theorem plain : splitVersion "f" = ("f",none) := by
  have : "f".splitOn "@" = ["f"] := by
    unfold String.splitOn
    rw [ite_eq_right (by decide),String.splitOnAux,ite_eq_right (by decide),ite_eq_right (by decide),String.splitOnAux,ite_eq_left (by decide)]
    decide +kernel
  simp [splitVersion,this]

/-- Its only entry, at address 0x160, jumps through the word at 0x1248. -/
def table : plt.Plt := ⟨⟨336#u64,336#usize⟩,none,⟨0x1230#u64,560#usize⟩,⟨312#u64,312#usize⟩,0x1180#u64,false⟩

/-- The symbol of each entry. -/
def numbered : core.ops.function.Fn Unit Std.Usize Std.U32 := ⟨⟨⟨fun _ _ => ok 1#u32⟩,fun _ _ => ok (1#u32,())⟩,fun _ _ => ok 1#u32⟩

/-- What the writer puts into the file. -/
def written_ : List Piece := [(560,eight 0x1180),(336,head 336 0x1230 [0x90,0x90,0x90,0x90]),
  (352,through [] 352 0x1248 ([0x68] ++ four 0 ++ [0xe9] ++ distance 368 336)),(584,eight 358),(312,rowBytes false 0x1248 1 0)]

theorem all : (starts table ++ (List.range 1).flatMap fun i => pieces false table 1 i) = written_ := by
  simp [starts,pieces,table,rowSize,written_]

theorem equal : ∀ q < 600, 312 ≤ q ∧ q < 368 ∨ 560 ≤ q ∧ q < 592 → stored[q]? = (written_.foldl store (List.replicate 600 0))[q]? := by decide +kernel

theorem length : stored.length = (written_.foldl store (List.replicate 600 0)).length := by decide +kernel

theorem same : ∀ q (h : q < stored.length), Relr.Elf.bytes bytes q = stored[q] := by decide +kernel

theorem a : (336#u64 : Std.U64).val = 336 := rfl
theorem b : (0x1230#u64 : Std.U64).val = 0x1230 := rfl
theorem d : (312#u64 : Std.U64).val = 312 := rfl
theorem e : (336#usize : Std.Usize).val = 336 := by simp
theorem f : (560#usize : Std.Usize).val = 560 := by simp
theorem g : (312#usize : Std.Usize).val = 312 := by simp
theorem one : (1#usize : Std.Usize).val = 1 := by simp

/-- The program and the file. -/
def case (f : File) : Case := ⟨program,places,f⟩

/-- **The file meets all hypotheses of `delivers`**, so a call to 0x160 runs `f`. -/
theorem calls {f : File} (opened : File.open bytes none = .ok f) (facts_ : facts f.view = true) : (case f).calls 0x160 0 false = true := by
  have own : f.bytes = bytes := by
    unfold File.open at opened
    split at opened <;> cases opened
    rfl
  obtain ⟨b,v,read,spans,spanned⟩ := f
  cases own
  simp only [facts,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at facts_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨code,still⟩,got⟩,rows⟩,empty⟩,list⟩,size'⟩,start⟩,dynamic⟩,lazy_⟩,symbol⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := facts_
  let c : Case := ⟨program,places,⟨bytes,v,read,spans,spanned⟩⟩
  change c.calls 0x160 0 false = true
  obtain ⟨inst,stores⟩ := stores_slice
  let out : Slice Std.U8 := Slice.from (List.replicate 600 0#u8) (by rw [List.length_replicate]; scalar_tac)
  have zeros : out.val.map (·.val) = List.replicate 600 0 := by
    show List.map _ (Slice.from _ _).val = _
    simp only [Slice.from_val,List.map_replicate]
    rfl
  have fits : Fits false table 1 600 := by
    refine ⟨by decide,by scalar_tac,?_,nofun,?_,?_⟩ <;> simp only [table,a,b,e,f,g,rowSize] <;> omega
  have apart : Apart false table 1 := by
    refine ⟨?_,?_,?_,nofun⟩ <;> simp only [table,e,f,g,rowSize] <;> omega
  have named : ∀ i : Std.Usize, i.val < (1#usize : Std.Usize).val → ∃ v, numbered.call () i = ok v ∧ v.val = (fun _ => 1) i.val := fun _ _ => ⟨_,rfl,rfl⟩
  have size : (out.val.map (·.val)).length = 600 := by rw [zeros,List.length_replicate]
  obtain ⟨o,run,is⟩ := written (call := numbered) (symbols := ()) (symbol := fun _ => 1) stores table 1#usize out (by rw [size,one]; exact fits) named
  obtain ⟨o',run',ends⟩ := PltCalls.delivers (call := numbered) (symbols := ()) (symbol := fun _ => 1) stores table 1#usize out (by rw [size,one]; exact fits) (by rw [one]; exact apart) named
  obtain rfl : o = o' := by simpa using run.symm.trans run'
  rw [one,zeros,all] at is
  have loaded : Loaded c table 1 stored := by
    refine PltCalls.loaded_of same code ?_ ?_ nofun got rows (by decide)
    · unfold Case.constant
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact still
    · unfold Reaches
      simp only [table,a,b]
      omega
  have told : PltCalls.Told c table 1 := by
    refine ⟨list,⟨24,size',by decide,fun j le lt => by omega⟩,.inr ⟨start,?_,?_⟩⟩
    · have at_ : c.near (table.got.address.val+8) (List.replicate 16 0).length = some 568 := empty
      unfold Case.has
      rw [at_,Option.any_some]
      exact (by decide +kernel : ((List.range (List.replicate 16 0).length).map (fun i => Relr.Elf.bytes bytes (568+i)) == List.replicate 16 0) = true)
    · obtain ⟨s,mem,is⟩ := List.any_eq_true.mp dynamic
      simp only [Bool.and_eq_true,beq_iff_eq] at is
      exact ⟨s,mem,is.1,is.2⟩
  have there : called table 0 = 0x160 := by simp only [called,table,a]
  rw [← there]
  refine ends c none stored opened ?_ (fun q own => ?_) (by rw [one]; exact loaded) (by rw [one]; exact told) 0 (by rw [one]; decide) 0 false ?_ ?_ nofun
  · rw [is]; exact length
  · rw [is]
    unfold PltCalls.Own at own
    simp only [one,table,e,f,g,reduceCtorEq,false_and,exists_false,false_or] at own
    exact equal q (by omega) (by omega)
  · unfold Case.indirect
    rw [show c.plan.kind 0 = 2 from kind]
    rfl
  · unfold Case.finds Case.asks Case.dynamic
    rw [show c.view.symbol c.bytes 1 = _ from symbol,Option.any_some,show c.label 0 = "f" from rfl,plain,show c.version 0 = none from version,
      show c.plan.dynamic 0 = true from bound_.1,show (c.place 0 != .missing) = true from bound_.2]
    simp only [show letters "f" = [102] from by decide +kernel]
    rfl

/-- Such a file exists, and its loader binds `f` at the first call. -/
theorem example_calls : ∃ c : Case, File.open c.bytes none = .ok c.file ∧ c.view.eager = false ∧ c.link.source.globals[0]!.name = "f" ∧ c.calls 0x160 0 false = true := by
  obtain ⟨f,opened,all⟩ := opens
  have own : f.bytes = bytes := by
    unfold File.open at opened
    split at opened <;> cases opened
    rfl
  have late : f.view.eager = false := by
    unfold facts at all
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at all
    exact all.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨case f,by rw [show (case f).bytes = bytes from own]; exact opened,late,rfl,calls opened all⟩

#print axioms example_calls
end PltCallsWitness
