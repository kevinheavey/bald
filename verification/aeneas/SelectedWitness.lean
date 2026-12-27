import SeatedRows
import DynamicRowsCases

/-! One import, one copied variable and one absolute export. The rows themselves supply the
bytes of the strings, as in `SystemLink.SymbolRows.file_exists`. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_entry (Records)
open DynamicRowsCases (World record anyGlobal)
open WrittenSymbols (Tables Sym)
open SystemLink.Stages (LoadedTables Wanted)
open SystemLink.SymbolRows (SelectionRows file_exists Numbered Row)
open SeatedRows
namespace SelectedWitness

def syms : List Sym :=
  [⟨28#u32,18#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨48#u32,17#u8,0#u8,1#u16,8192#u64,4#u64⟩,
    ⟨72#u32,17#u8,0#u8,0xfff1#u16,4096#u64,8#u64⟩]

def raw := ClaimedSymbols.empty :: syms.map ClaimedSymbols.seen
def strings : List Std.U8 := raw.flatMap fun r => r.bytes.map fun n => ⟨BitVec.ofNat 8 n⟩

def old : Tables := { ExportTable.small with
  dynstr := .from strings (by rw [show strings.length = 96 by decide]; scalar_tac)
  dynsyms := .from [0#u32,1#u32,2#u32] (by simp; scalar_tac)
  name_offsets := .from [28#u32,48#u32,72#u32] (by simp; scalar_tac)
  aliases := .from [] (by simp)
  map := .Sparse ⟨[(0#u32,1#u32),(1#u32,2#u32),(2#u32,3#u32)]⟩ }

def data_ : Records (σ := World) := { record with
  dynamic := { record.dynamic with dynsyms := old.dynsyms, dynsym_name_offs := old.name_offsets, dynstr := .from strings (by rw [show strings.length = 96 by decide]; scalar_tac) }
  resolution := { record.resolution with
    globals := .from [{ anyGlobal with «def» := .Dynamic 0#u32 2#u8 4#u64 false },
      { anyGlobal with «def» := .Dynamic 1#u32 1#u8 4#u64 false },
      { anyGlobal with «def» := .Absolute 4096#u64 8#u64 1#u8 false }] (by simp; scalar_tac) }
  copy_addresses := ⟨[(1#u32,(8192#u64,1#u16,false))]⟩ }

def texts : List (List Nat) := [[18],[48],[72]]
def picks : SelectionRows :=
  ⟨[(2,⟨[72],none,1,0,1,8,false,4096,false,true⟩)],[(1,⟨[48],none,false,1,4,8192⟩)],[(0,⟨[18],none,false,0,false⟩)]⟩

theorem given : ExportTable.Given old false where
  first := by simp [old,ExportTable.small,ExportRows.symbol]
  offsets := rfl
  hashes := .inl rfl
  versions := .inl rfl
  once := by simp [old]
  rows := by
    intro i g at_i
    match i, at_i with
    | 0, h => obtain rfl : 0#u32 = g := by simpa [old] using h
              exact ⟨1#u32,rfl,rfl⟩
    | 1, h => obtain rfl : 1#u32 = g := by simpa [old] using h
              exact ⟨2#u32,rfl,rfl⟩
    | 2, h => obtain rfl : 2#u32 = g := by simpa [old] using h
              exact ⟨3#u32,rfl,rfl⟩
  small := by simp [old]

theorem chosen {t : LoadedTables} (own : t.view.own = []) (versions : t.view.versions = []) :
    Selected data_ old texts t picks where
  covers := by
    intro k
    simp [SelectionRows.keys,picks,SeatedSymbols.count,old]
    omega
  offers := by
    intro k o mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact selected_fixed (id := 2#u32) (g := { anyGlobal with «def» := .Absolute 4096#u64 8#u64 1#u8 false })
      ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl⟩ rfl (by decide) rfl rfl rfl rfl rfl rfl
      (by simp [Numbered,old,ExportTable.small,own,versions])
  copies := by
    intro k o mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact selected_copied (id := 1#u32) (g := { anyGlobal with «def» := .Dynamic 1#u32 1#u8 4#u64 false })
      (addr := 8192#u64) (shndx := 1#u16) (own := false)
      ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl⟩ rfl rfl (by decide) (by simp [anyGlobal]) (by decide) (by decide)
      rfl rfl rfl (by rw [versions]; rfl) (by rw [own]; rfl) (fun _ => .inl rfl)
      (by simp [version,old,ExportTable.small])
  asks := by
    intro k o mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact selected_imported (id := 0#u32) (g := { anyGlobal with «def» := .Dynamic 0#u32 2#u8 4#u64 false })
      ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl⟩ rfl rfl (by simp [anyGlobal]) (by decide) rfl rfl rfl rfl (by rw [versions]; rfl)

/-- With recording off, a successful ordinary call returns precisely the six fields of
`Records.at`. There are no aliases in this link. -/
def maker : bald_output_dyn_symbols.MakeRows Unit Unit where
  of_alias _ _ := fail .panic
  ordinary _ position _ slots := do
    let entry ← Records.at data_ position
    match entry with
    | .Ok s => ok (.Ok ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩,slots)
    | .Err _ => fail .panic

theorem ordinary_call : ∀ position index o o' s, maker.ordinary () position index o = ok (.Ok s,o') →
    ∃ s', Records.at data_ position = ok (.Ok s') ∧ Like s s' := by
  intro position index o o' s made
  unfold maker at made
  obtain ⟨x,ran,ret⟩ := PartialLoop.bound made
  cases x with
  | Err _ => simp at ret
  | Ok sym =>
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at ret
    rw [← ret.1]
    exact ⟨sym,ran,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sample_reads : WrittenSymbols.Reads maker old () (Entry data_) := reads_of_at rfl rfl ordinary_call

def initial : Slice Sym := Slice.from syms.reverse (by simp [syms]; scalar_tac)
def aliases : Slice WrittenSymbols.Written := Slice.from [] (by simp)
def jobs : Slice (core.result.Result (alloc.vec.Vec Unit) bald_output_dyn_symbols.anyhow.Error) :=
  Slice.from [.Ok (.new Unit)] (by simp; scalar_tac)

def fill := bald_output_dyn_symbols.fill_runs maker .alone initial aliases () jobs

/-- Replay both translated functions. The proofs of the preconditions above are separate
from this executable test. -/
def replay : Option (List Nat) := do
  let .ok sorted := (bald_layout_dyn_gnu_order.order .alone old false false).match | none
  let .ok (out,runs) := fill.match | none
  let [.Ok _] := runs.val | none
  guard (sorted.dynsyms.val == old.dynsyms.val && sorted.name_offsets.val == old.name_offsets.val)
  return (out.val.map ClaimedSymbols.seen).flatMap Row.bytes

#guard replay = some ((syms.map ClaimedSymbols.seen).flatMap Row.bytes)

#print axioms sample_reads
#print axioms given
#print axioms chosen
theorem together : ∃ t, ClaimedSymbols.Filed t syms strings old.versym.val ∧
    Selected data_ old texts t picks ∧ SpelledNames.Spelled strings (ExportTable.names old) texts := by
  obtain ⟨t,file,⟨tag_,mapped,has⟩,-,own,versions⟩ := file_exists raw (by decide) (by decide)
  have bytes : strings.map UScalar.val = raw.flatMap Row.bytes := by decide
  refine ⟨t,⟨file.machine,file.layout,by simpa [raw] using file.symbols,
    ⟨0,0,tag_,mapped,by rw [bytes]; exact has⟩,.inl ⟨rfl,?_⟩⟩,chosen own versions,⟨rfl,?_⟩⟩
  · rcases file.versions with ⟨-,none_⟩ | ⟨len,-⟩
    · exact none_
    · simp [raw] at len
  · intro i p text off name_
    match i, off, name_ with
    | 0, h, e =>
      obtain rfl : 28#u32 = p := by simpa [ExportTable.names,old] using h
      obtain rfl : [18] = text := by simpa [texts] using e
      exact ⟨(strings.drop 30).map UScalar.val,by decide,by decide⟩
    | 1, h, e =>
      obtain rfl : 48#u32 = p := by simpa [ExportTable.names,old] using h
      obtain rfl : [48] = text := by simpa [texts] using e
      exact ⟨(strings.drop 50).map UScalar.val,by decide,by decide⟩
    | 2, h, e =>
      obtain rfl : 72#u32 = p := by simpa [ExportTable.names,old] using h
      obtain rfl : [72] = text := by simpa [texts] using e
      exact ⟨(strings.drop 74).map UScalar.val,by decide,by decide⟩

def wanted : Wanted := { (default : Wanted) with
  offers := picks.exports.map Prod.snd, copies := picks.copies.map Prod.snd, requests := picks.requests.map Prod.snd }

/-- Link the replay to the five conditions. Only the outcomes of the two Rust calls are
premises. The table, text, numbering, resolution and selection obligations hold together. -/
theorem replay_right (sort : bald_layout_dyn_gnu_order.order .alone old false false = ok old)
    {out} (filled : fill = ok out) (written : out.1.val = syms)
    (fine : ∀ x ∈ out.2.val, ∃ slots, x = .Ok slots) :
    ∃ t, SystemLink.SymbolRows.SymbolsRight wanted ⟨[3],[2],[1],4⟩ t := by
  obtain ⟨t,file,selected_,spelled⟩ := together
  have run : Run wanted (picks.rows (number old old) (SeatedSymbols.count old)) t := by
    refine Run.made (inst := maker) (r := data_) given sort spelled .alone initial aliases () jobs
      ?_ rfl rfl ordinary_call ?_ ?_ ?_ ⟨rfl,rfl,rfl⟩ out filled fine ?_ selected_
    · exact .nil
    · simp [maker]
    · simp [initial,syms,SeatedSymbols.count,old]
    · simp [jobs,initial,syms]
    · rw [written]
      exact file
  have eq : picks.rows (number old old) (SeatedSymbols.count old) = (⟨[3],[2],[1],4⟩ : SystemLink.Stages.Rows) := rfl
  rw [eq] at run
  exact ⟨t,from_run run⟩

#print axioms replay_right
#print axioms together
end SelectedWitness
