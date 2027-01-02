import DriverSymbolMetadata
import DriverHeaderRowsBase

/-! Small, inhabited calls of both the branch and the reduction. The
test layout's abstract global field is interpreted using new. -/
open Aeneas Aeneas.Std
namespace DriverSymbolMetadata.Controls
open DriverHeaderRows.Controls DriverHeaderTail DriverProductionExtent

def sym (nm : Slice Std.U8) : Sym :=
  (⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,nm)

def empty : Slice Sym := .new _
def nameless := sym (.new _)
def start := sym (.from [95#u8,115#u8,116#u8,97#u8,114#u8,116#u8] (by scalar_tac))
def foo := sym (.from [102#u8,111#u8,111#u8] (by scalar_tac))
def entries : Slice Sym := .from [start,foo] (by scalar_tac)

def layout : HeaderHandover.Layout (σ := Unit) :=
  { base with symbols := {base.symbols with symtab := {base.symbols.symtab with
      local_chunks := ⟨.from [.Full (.new _),.Indexed ()] (by scalar_tac)⟩}}}

def decode : Decode Unit := ⟨fun _ => ⟨(entries,1),entries,1,by
  rw [constructor_iff]; exact ⟨by decide,rfl⟩⟩,fun _ => [nameless,foo]⟩

def none_ : Decode Unit := ⟨fun _ => ⟨(empty,0),empty,0,by
  rw [constructor_iff]; exact ⟨Nat.zero_le _,rfl⟩⟩,fun _ => [nameless,foo]⟩

theorem stripped (tail : bald_output_section_headers.TailLayout) :
    let r := requestFrom base tail (read 1 none_) true
    direct 1 (chunks base none_) empty = some ⟨0,[],1024,[]⟩ ∧
    r.symbols = 0 ∧ r.strings = 0 ∧ r.first = 0 := by
  exact ⟨by decide,rfl,rfl,rfl⟩

theorem unstripped (tail : bald_output_section_headers.TailLayout) :
    let r := requestFrom layout tail (read 1 decode) false
    direct 1 (chunks layout decode) entries = some ⟨r.locals,r.localNames,1024,r.globalNames⟩ ∧
    r.localNames = [0,5] ∧ r.globalNames = [11] ∧
    r.symbols * 24 = 120 ∧ r.strings = 17 ∧ r.first = 4 := by
  have result := gather layout decode tail false 1
    (by have := usize; omega) (by decide) (by decide) (by
      intro s mem
      change s ∈ [nameless,foo,start,foo] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> decide)
  exact ⟨result.1,rfl,rfl,rfl,rfl,rfl⟩

#guard tiny [List.replicate 14 foo] entries
#guard !tiny [List.replicate 15 foo] entries
#guard !tiny (List.replicate 17 []) empty
#guard tiny (List.replicate 16 []) empty
#guard (create entries 3).isNone
#guard (create entries 2).isSome

/-- Dropping the empty name's terminator and collapsing the empty
local chunk are both observable even with the right symbol count. -/
theorem rejects :
    direct 1 (chunks layout decode) entries ≠ some ⟨2,[0,4],1024,[11]⟩ ∧
    direct 1 (chunks layout decode) entries ≠ some ⟨2,[5],1024,[11]⟩ ∧
    direct 1 (chunks layout decode) entries ≠ some ⟨2,[0,5],1024,[9]⟩ := by
  have yes : tiny (chunks layout decode) entries = true := tiny_iff.mpr (by decide)
  simp only [direct,yes,ite_true]
  decide

#print axioms stripped
#print axioms unstripped
#print axioms rejects
end DriverSymbolMetadata.Controls
