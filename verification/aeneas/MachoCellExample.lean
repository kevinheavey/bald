import RunForward
import MachoStubLoop
import MachoSelectorStub

/-! Cells and stubs for an import, name 3, and for a weak definition, name 7, which also has a cell of the object's own symbol. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_link_image bald_macho_link_image.bald_macho_stubs RunForward
open MachoBytes (raw splice)
namespace MachoCellExample
open MachoCellPlaces MachoStubLoop

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨slice l h⟩

def none_ : Table Std.U32 := fun _ => none
def own : bald_macho_ids.InputSymbolId := ⟨0#u32,2#u32⟩

theorem cells : ∃ x, addresses.place_owned none_ ⟨[]⟩ (slice [3#u32,7#u32,7#u32],slice [none,none,some own]) (0x8000#u64,8#u64) = ok x := by
  set_option maxRecDepth 100000 in
  forward [slice,own]

def imports (got : Table Std.U32) : bald_macho_core.Imports := ⟨none_,none_,⟨[]⟩,none_,none_,got,fun n => decide (n = 3#u32),none_,none_,⟨[]⟩,⟨[]⟩⟩

theorem stubs {got : Table Std.U32} : ∃ x, addresses.place_stubs (imports got) (slice [3#u32,7#u32]) (0x1000#u64,12#u64) (imports got).names = ok x := by
  set_option maxRecDepth 100000 in
  forward [slice,imports]

theorem threads : ∃ t, addresses.place_names none_ (slice [3#u32,7#u32]) (0x9000#u64,8#u64) = ok t := by
  set_option maxRecDepth 100000 in
  forward [slice]

/-- The import's cell is in the global offset table, and that of the weak definition is one of this image's own. -/
def filled : bald_macho_core.Imports := { imports (fun n => if n = 3#u32 then some 0x8000#u64 else none) with local_got := fun n => if n = 7#u32 then some 0x8008#u64 else none }
def section_ : bald_macho_core.OutSec := ⟨"","",0#u32,2#u32,⟨24#u64,0#u64⟩,0x1000#u64,4#u32,false,0#u32,0#u32,vec []⟩

theorem encoded {out : Slice Std.U8} (long : out.val.length = 40) {field : Std.Usize} {at_ slot : Std.U64} (room : field.val + 12 ≤ 40)
    (v : at_.val = 0x1000 ∧ slot.val = 0x8000 ∨ at_.val = 0x100c ∧ slot.val = 0x8008) :
    ∃ after, encode_stub out .Arm64 field at_ slot = ok (some (),after) ∧ after.val.length = 40 := by
  obtain ⟨r,after,run,held⟩ := MachoStubTable.import_arm64 out field at_ slot (by rw [long]; exact room) (by omega) (by omega) (by omega)
  have code : ∃ c, MachoLink.Tables.stub .arm64 at_.val slot.val = .ok c := by
    rcases v with ⟨v,s⟩ | ⟨v,s⟩ <;> rw [v,s] <;> exact ⟨_,rfl⟩
  obtain ⟨c,code⟩ := code
  rw [code] at held
  have size : c.length = MachoLink.Tables.stubSize .arm64 := by simpa using (MachoLink.Tables.readStub_holds code (MachoLink.Tables.holds_file c)).1
  change c.length = 12 at size
  refine ⟨after,by rw [run,held.1],?_⟩
  have := congrArg List.length held.2
  rwa [MachoBytes.splice_length (by rw [MachoBytes.raw_length,size,long]; exact room),MachoBytes.raw_length,MachoBytes.raw_length,long] at this

def out : Slice Std.U8 := slice (List.replicate 40 0#u8)

theorem multiple {n m : Nat} {hn hm} (h : n * m ≤ 4294967295) : Std.Usize.wrapping_mul (num .Usize n hn) (num .Usize m hm) = num .Usize (n * m) (below_two h) := by
  obtain ⟨z,-,run,is⟩ := Straight.timesSize (num .Usize n hn) (num .Usize m hm) (by rw [UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq]; exact fits h)
  rw [run]
  exact UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq])

theorem written : ∃ out', image.write_stubs out .Arm64 (some 0#u32,0x1000#u64) 12#usize (slice [3#u32,7#u32]) filled (slice [section_]) = ok (.Ok (),out') := by
  obtain ⟨one,first,long⟩ := encoded (out := out) (by simp [out,slice,Slice.from_val]) (field := 4#usize) (at_ := 0x1000#u64) (slot := 0x8000#u64) (by decide) (.inl ⟨rfl,rfl⟩)
  obtain ⟨two,second,-⟩ := encoded long (field := 16#usize) (at_ := 0x100c#u64) (slot := 0x8008#u64) (by decide) (.inr ⟨rfl,rfl⟩)
  set_option maxRecDepth 100000 in
  forward [slice,filled,imports,section_,vec,first,second,multiple]

theorem two : (slice [3#u32,7#u32]).val = [3#u32,7#u32] := Slice.from_val _ _

/-- The object's own symbol gets the third cell, the weak definition the second stub, and the second thread-local cell. -/
theorem places : (∃ x, addresses.place_owned none_ ⟨[]⟩ (slice [3#u32,7#u32,7#u32],slice [none,none,some own]) (0x8000#u64,8#u64) = ok x ∧
      ∃ a, both x.1 x.2 (.inr own) = some a ∧ a.val = 0x8010) ∧
    (∃ t w, addresses.place_stubs (imports none_) (slice [3#u32,7#u32]) (0x1000#u64,12#u64) (imports none_).names = ok { imports none_ with stub := t, weak_stub := w } ∧
      ∃ a, w 7#u32 = some a ∧ a.val = 0x100c) ∧
    ∃ t, addresses.place_names none_ (slice [3#u32,7#u32]) (0x9000#u64,8#u64) = ok t ∧ ∃ a, t 7#u32 = some a ∧ a.val = 0x9008 := by
  have three : (slice [3#u32,7#u32,7#u32]).val = [3#u32,7#u32,7#u32] := Slice.from_val _ _
  have owners : (slice [none,none,some own]).val = [none,none,some own] := Slice.from_val _ _
  obtain ⟨x,run⟩ := cells
  obtain ⟨y,run'⟩ := stubs (got := none_)
  obtain ⟨t,run''⟩ := threads
  have x_ := owned_placed (by rw [three,owners]; rfl) (by rw [three,owners]; simp [key]) (by rw [three]; decide) _ run
  obtain ⟨s,w,rfl,s_,w_⟩ := stubs_placed (by rw [two]; decide) (by rw [two]; decide) _ run'
  have t_ := names_placed (by rw [two]; decide) (by rw [two]; decide) _ run''
  rw [three,owners] at x_
  rw [two] at s_ w_ t_
  refine ⟨⟨x,run,x_.placed 2 (by decide) _ rfl⟩,⟨s,w,run',?_⟩,t,run'',t_.placed 1 (by decide) _ rfl⟩
  rw [w_,ite_eq_left (by decide)]
  exact s_.placed 1 (by decide) _ rfl

/-- The file has the two stubs from offset 4 on, one for each cell. -/
theorem wrote : ∃ out' bytes, image.write_stubs out .Arm64 (some 0#u32,0x1000#u64) 12#usize (slice [3#u32,7#u32]) filled (slice [section_]) = ok (.Ok (),out') ∧
    MachoLink.Tables.writeStubs .arm64 0x1000 [0x8000,0x8008] = .ok bytes ∧ raw out'.val = splice (raw out.val) 4 bytes := by
  obtain ⟨out',run⟩ := written
  have first : cell filled 3#u32 = some 0x8000#u64 := rfl
  have second : cell filled 7#u32 = some 0x8008#u64 := rfl
  obtain ⟨slots,bytes,long,each,made,-,is⟩ := stubs_written (.inl ⟨rfl,rfl⟩) (s := section_) (Slice.from_val _ _ ▸ rfl) rfl (by rw [two]; decide)
    (by rw [two]; simp [out,slice,Slice.from_val,section_]; decide) (by
      rw [two]
      simp only [List.forall_mem_cons,first,second]
      exact ⟨by rintro _ ⟨⟩; decide,by rintro _ ⟨⟩; decide,nofun⟩) _ run rfl
  rw [two] at long each
  obtain ⟨a,at_,sa⟩ := each 0 _ rfl
  obtain ⟨b,at',sb⟩ := each 1 _ rfl
  rw [first] at at_
  rw [second] at at'
  cases at_; cases at'
  match slots,long with
  | [x,y],_ =>
    cases sa; cases sb
    exact ⟨out',bytes,run,made,is⟩

/-- The two stubs of a selector: the one with the dispatcher's cell, and the one that branches to the dispatcher. -/
theorem selectors :
    (∃ after, write_objc_stub out 8#usize 0x1000#u64 0x8000#u64 0x8008#u64 = ok after ∧ raw after.val =
      splice (raw out.val) 8 ([0xf0000021,0xf9400021,0xf0000030,0xf9400610,0xd61f0200,0xd4200020,0xd4200020,0xd4200020].flatMap (MachoLink.Tables.le 4))) ∧
    ∃ after, encode_objc_stub_small out 4#usize 0x1000#u64 0x8000#u64 0x2000#u64 = ok (.Ok (),after) ∧ raw after.val =
      splice (raw out.val) 4 ([0xf0000021,0xf9400021,0x140003fe].flatMap (MachoLink.Tables.le 4)) := by
  have long : out.val.length = 40 := by simp [out,slice,Slice.from_val]
  obtain ⟨after,a,b,c,d,run,is,a_,b_,c_,d_⟩ := MachoSelectorStub.selector_arm64 out 8#usize 0x1000#u64 0x8000#u64 0x8008#u64 (by rw [long]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r,after',run',held⟩ := MachoSelectorStub.selector_small out 4#usize 0x1000#u64 0x8000#u64 0x2000#u64 (by rw [long]; decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [show MachoSelectorStub.compact _ _ _ = .ok [0xf0000021,0xf9400021,0x140003fe] from rfl] at held
  refine ⟨⟨after,run,?_⟩,after',by rw [run',held.1],held.2⟩
  obtain rfl := a_ 0xf0000021 rfl
  obtain rfl := c_ 0xf0000030 rfl
  obtain rfl : 0xf9400021 = b := Except.ok.inj ((show _ = _ from rfl : _ = Except.ok 0xf9400021).symm.trans b_)
  obtain rfl : 0xf9400610 = d := Except.ok.inj ((show _ = _ from rfl : _ = Except.ok 0xf9400610).symm.trans d_)
  exact is

#print axioms places
#print axioms wrote
#print axioms selectors

end MachoCellExample
