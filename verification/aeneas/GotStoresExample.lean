import GotStores
import CoreLinkSplit
import GotApart

/-! A program with all that the theorems of `GotStores` about whole files ask for. It has 224 bytes, one segment with data and one for the block of thread-local variables. The GOT starts
at 0x10b8: the address of the number `x`, the distance of the variable `t` from the thread pointer, and a pair for `t`. -/
open Aeneas Aeneas.Std Result bald_output_content_tables bald_output_content_tables.bald_got_key
open SystemLink SystemLink.Meaning SystemLink.Stages GotStores
namespace GotStoresExample
open private parse from SystemLinkAudit

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,2,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,
  0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,224,0,0,0,0,0,0,0,224,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,7,0,0,0,4,0,0,0,176,0,0,0,0,0,0,0,176,16,0,0,0,0,0,0,176,16,0,0,0,0,0,0,8,
  0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,216,16,0,0,0,0,0,0,248,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-! ## What Bald knows -/

instance : Foreign Unit := by constructor <;> exact Unit
instance : Calls Unit := ⟨fun _ _ => fail .panic,fun _ _ _ _ => ok none,fun _ _ _ _ => ok none,fun _ _ _ _ => ok (.Ok none),fun _ => fail .panic,fun _ => fail .panic⟩

/-- Any value. -/
syntax "fill" : tactic
macro_rules | `(tactic| fill) => `(tactic| repeat' (first | exact () | exact none | exact false | exact [] | exact 0#usize | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact Slice.from [] (by simp) | exact alloc.vec.Vec.new _ | constructor!))

def called : bald_resolve_types.Global (σ := Unit) := {(by fill : bald_resolve_types.Global (σ := Unit)) with «def» := .LinkerDefined}

/-- `x` is at 0x10d8, and `t` at 0x10b0. -/
def names : bald_resolve_types.Resolution (σ := Unit) := {(by fill : bald_resolve_types.Resolution (σ := Unit)) with
  globals := .from [called,called] (by scalar_tac)
  values := .from [0x10d8#u64,0x10b0#u64] (by scalar_tac)}

def slots : Slots Unit where
  table := by fill
  files := .from [] (by simp)
  symbols := .from [] (by simp)
  resolution := names
  flags := .from [0#u8,0#u8] (by scalar_tac)
  placements := .from [] (by simp)
  merged := (.from [] (by simp),.from [] (by simp))
  tags := none
  filled := none
  module := ⟨false,false,0x10b0#u64,0x10b8#u64,0#u64⟩

theorem x_at : Address slots 0x10d8#u64 (.Global 0#u32) := ⟨called,by simp [slots,names],by simp [called],by simp [slots,names,bald_resolve_types.GlobalValues.get,bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref]⟩
theorem t_at : Address slots 0x10b0#u64 (.Global 1#u32) := ⟨called,by simp [slots,names],by simp [called],by simp [slots,names,bald_resolve_types.GlobalValues.get,bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref]⟩
theorem t_is : Is slots (.Own 0x10b0#u64) (.Global 1#u32) := ⟨0#u8,by simp [slots],by rw [ite_eq_right (by decide)]; exact ⟨called,by simp [slots,names],_,rfl,t_at⟩⟩

/-! ## The program and its file -/

def data (index : Nat) (title : String) (flags first : Nat) : Contribution := ⟨index,title,1,flags,8,8,0,0,⟨#[first.toUInt8,0,0,0,0,0,0,0]⟩,#[]⟩
def object : ObjectFile := {path := "a.o", machine := .x86, flags := 0, sections := #[default,data 1 ".data" 3 9,data 2 ".tdata" 0x403 7], symbols := #[default,⟨"x",1,1,0,.inside 1,0,8,0⟩,⟨"t",1,6,0,.inside 2,0,8,0⟩],
                            comdats := [], groups := [], features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[]}
def resolved : Resolved := {files := #[object], names := #[#[none,some 0,some 1]], globals := #[{«name» := "x", owner := .regular 0 1},{«name» := "t", owner := .regular 0 2}], libraries := #[]}
def program : Selection := {options := default, atoms := #[⟨0,data 1 ".data" 3 9⟩,⟨0,data 2 ".tdata" 0x403 7⟩], link := ⟨resolved,#[2]⟩}
def places : Places := {count := 0, base := (({} : Std.HashMap Section Nat).insert (0,1) 0x10d8).insert (0,2) 0x10b0}
def case (f : File) : Case := ⟨program,places,f⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  v.machine == .x86 && v.kind == 2 && v.entries == [] && v.writes bytes == [] && v.template == some (0x10b0,8,8,8) &&
    v.offset bytes 0x10b8 8 == some 184 && v.offset bytes 0x10c0 8 == some 192 && v.offset bytes 0x10c8 8 == some 200 && v.offset bytes 0x10d0 8 == some 208

/-- The kernel reads the file. Only the order of the places that the loader writes is left. -/
theorem opened {b : ByteArray} {startup : Option (Nat × Nat)} {facts : View → Bool} {ws : List (Nat × Nat)}
    (reads : (match parse b .x86 startup with
      | .error _ => false
      | .ok w => w.writes b == ws && (Relr.Mapping.layoutOk w.segments b.size && w.machine == .x86) && facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true)
    (order : ∀ w : View, w.writes b = ws → Compare.ordered (w.spans b) = true) : ∃ f, File.open b startup = .ok f ∧ f.bytes = b ∧ facts f.view = true := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse b .x86 startup = .ok w ∧ w.writes b = ws ∧ (Relr.Mapping.layoutOk w.segments b.size && w.machine == .x86) = true ∧
      facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    split at reads
    · cases reads
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at reads
      exact ⟨w,ok,reads.1.1,by simp [reads.1.2],reads.2⟩
  have read : View.read b .x86 startup = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order w writes]; rfl⟩
  cases h : File.open b startup with
  | error =>
    unfold File.open at h
    split at h
    · cases h
    · rename_i e; rw [read] at e; cases e
  | ok f =>
    refine ⟨f,rfl,?_⟩
    unfold File.open at h
    split at h
    · rename_i e; rw [read] at e; cases e; cases h; exact ⟨rfl,all⟩
    · cases h

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ f.bytes = bytes ∧ facts f.view = true :=
  opened (ws := []) (by decide +kernel) fun w none_ => by
    have : w.spans bytes = #[] := by unfold View.spans; rw [none_]; simp
    rw [this]; decide

/-- **The words of the file hold what they are for**, and they are the numbers that Bald stores for these entries. -/
theorem example_words : ∃ c : Case, File.open c.bytes (some (0,0)) = .ok c.file ∧ Program slots c ∧ Put slots c (.Addr (.Global 0#u32)) 0x10b8 ∧ Put slots c (.TpOff (.Global 1#u32)) 0x10c0 ∧
    Put slots c (.TlsIndex (.Global 1#u32)) 0x10c8 ∧ Spots.holds c .address 0 0x10b8 = true ∧ Spots.holds c .threadOffset 1 0x10c0 = true ∧ Spots.holds c .general 1 0x10c8 = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨machine,kind⟩,entries⟩,writes⟩,block⟩,p0⟩,p1⟩,p2⟩,p3⟩ := all
  have stays {a p n : Nat} (at_ : f.view.offset bytes a 8 = some p) (is : Relr.Elf.number bytes p 8 = n) : GotWords.Stays (case f) a n := by
    refine ⟨GotWords.unlisted (c := case f) (by rw [show (case f).view.entries = [] from entries]; exact nofun),?_,?_⟩
    · unfold Case.number Case.near
      rw [show (case f).bytes = bytes from own,show (case f).view.offset bytes a 8 = some p from at_,Option.map_some,is]
    · unfold File.still
      rw [show (case f).file.view.writes (case f).file.bytes = [] by rw [show (case f).file.bytes = bytes from own]; exact writes]
      rfl
  have program_ : Program slots (case f) := by
    have : (case f).block = (0x10b0,0x10b8) := by unfold Case.block; rw [show (case f).view.template = _ from block]; decide
    exact ⟨machine,rfl,rfl,rfl,by rw [this]; rfl,by rw [this]; rfl,rfl⟩
  have x_put : Put slots (case f) (.Addr (.Global 0#u32)) 0x10b8 := put_of (address (entry := .Addr (.Global 0#u32)) (merged := none) trivial (by rfl) rfl x_at rfl (fun h => (h rfl).elim) (fun _ => rfl)) (by rintro _ ⟨⟩; exact stays p0 (by decide +kernel)) nofun
  have t_put : Put slots (case f) (.TpOff (.Global 1#u32)) 0x10c0 := put_of (offset (entry := .TpOff (.Global 1#u32)) trivial (by rfl) t_is rfl (w := .Stored (core.num.U64.wrapping_sub 0x10b0#u64 0x10b8#u64))
    (by simp [bald_got_types.words.Module.thread_offset,slots,lift])) (by rintro _ ⟨⟩; exact stays p1 (by decide +kernel)) nofun
  have pair_put : Put slots (case f) (.TlsIndex (.Global 1#u32)) 0x10c8 := put_of (pair t_is (x := .Stored 1#u64) (y := .Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub 0x10b0#u64 0x10b0#u64) 0#u64))
    (by simp [bald_got_types.words.Module.index,bald_got_types.words.Module.number,slots,lift])) (by rintro _ ⟨⟩; exact stays p2 (by decide +kernel))
    (by rintro _ ⟨⟩; exact stays p3 (by decide +kernel))
  have stands {k n a : Nat} (is : (k,n,a) ∈ [(0,1,0x10d8),(1,2,0x10b0)]) : (case f).stands k a 0 true = true := by
    have fixed : ∀ x ∈ [(0,1,0x10d8),(1,2,0x10b0)], program.link.place x.1 = .inside 0 x.2.1 0 ∧ program.plan.dynamic x.1 = false ∧ program.plan.kind x.1 ≠ 10 ∧
        Case.mergeable resolved.files[0]!.sections[x.2.1]! = false := by decide +kernel
    obtain ⟨place,still,plain,whole⟩ := fixed _ is
    have home : (case f).home (0,n) 0 = some a := by
      simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at is
      rcases is with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp [Case.home,case,places,Std.HashMap.getElem_insert]
    unfold Case.stands Case.dynamic Case.indirect
    rw [show (case f).place k = _ from place,show (case f).plan.dynamic k = false from still]
    simp only [show (case f).link.source.files[0]! = resolved.files[0]! from rfl,whole,home,show ((case f).plan.kind k == 10) = false from beq_eq_false_iff_ne.mpr plain]
    simp
  have x_stands := stands (k := 0) (n := 1) (a := 0x10d8) (by decide)
  have t_owns : (case f).owns 1 0x10b0 0 = true := by
    unfold Case.owns
    rw [show (case f).place 1 = .inside 0 2 0 from rfl,show (case f).view.template = _ from block]
    exact stands (k := 1) (n := 2) (a := 0x10b0) (by decide)
  exact ⟨case f,by rw [show (case f).bytes = bytes from own]; exact opened,program_,x_put,t_put,pair_put,
    address_held rfl x_at rfl x_put machine kind x_stands nofun,offset_held program_ t_is t_owns t_put,pair_held program_ t_is t_owns pair_put⟩

/-! ## The variables and the GOT

The template of `t` ends where the GOT starts, and `x` begins where it ends. -/

theorem present (f : File) : (case f).present = [(0,0x10d8),(1,0x10b0)] := by
  have x : (case f).places.base[((0,1) : Section)]? = some 0x10d8 := by simp [case,places,Std.HashMap.getElem_insert]
  have t : (case f).places.base[((0,2) : Section)]? = some 0x10b0 := by simp [case,places]
  unfold Case.present
  rw [show (case f).program.atoms.size = 2 from rfl,show List.range 2 = [0,1] from rfl]
  refine (List.filterMap_cons_some (b := (0,0x10d8)) ?_).trans (congrArg _ ((List.filterMap_cons_some (b := (1,0x10b0)) ?_).trans rfl))
  · change Option.map _ ((case f).places.base[((0,1) : Section)]?) = _; rw [x]; rfl
  · change Option.map _ ((case f).places.base[((0,2) : Section)]?) = _; rw [t]; rfl

/-- **No word of this GOT is a variable of the program**, although one lies on each side. -/
theorem example_apart (f : File) : ∀ w, 0x10b8 ≤ w ∧ w+8 ≤ 0x10d8 → (case f).foreign w = true := by
  intro w inside
  refine GotApart.foreign_in inside fun i base here _ _ _ => ?_
  rw [present] at here
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at here
  rcases here with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr (by decide)
  · have size : ((case f).data 1).size = 8 := by
      change (if _ then _ else if _ then data 2 ".tdata" 0x403 7 else data 2 ".tdata" 0x403 7).size = 8
      split
      · rfl
      · split <;> rfl
    exact .inl (by rw [size])

#print axioms example_words
#print axioms example_apart
end GotStoresExample
