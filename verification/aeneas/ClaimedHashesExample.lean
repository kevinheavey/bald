import ClaimedHashes
import LoaderText
import VersionTables

/-! The hash tables of a library with the functions `f` and `g`, in a file with their symbols and names, and the size of a table of versions. -/
open Aeneas Aeneas.Std Result Relr Relr.Elf Relr.Mapping
open bald_output_dyn_meta
open PartialLoop (Gives)
open SystemLink (View)
open SystemLink.VersionBytes (Has)
open SystemLink.Stages (LoadedTables)
open SystemLink.SymbolRows (Row Stored)
open SystemLink.HashTables (Gnu Sysv)
namespace ClaimedHashesExample

def rows : List Row := [⟨0,0,0,0,0,0⟩,⟨1,18,0,1,4096,4⟩,⟨3,18,0,1,4112,4⟩]
/-- The symbols and their names. -/
def head : List Nat := rows.flatMap Row.bytes ++ [0,102,0,103,0,0,0,0]
def file (table : List Std.U8) : ByteArray := ⟨((head ++ table.map UScalar.val).map UInt8.ofNat).toArray⟩
/-- All of the file is mapped at 0. The names are at 72, and the table is at 80. -/
def loaded (table : List Std.U8) : LoadedTables :=
  ⟨file table,⟨.x86,3,0,[⟨1,0,0,80+table.length,80+table.length⟩],[],[],[(5,72),(6,0)],none,[],{},[],[],[]⟩⟩

theorem long : head.length = 80 := by decide +kernel
theorem size (table : List Std.U8) : (file table).size = 80+table.length := by simp [file,ByteArray.size,long]

theorem holds (table : List Std.U8) : Has (file table) 0 (head ++ table.map UScalar.val) := by
  have small : ∀ x ∈ head ++ table.map UScalar.val, x < 256 := by
    intro x mem
    rcases List.mem_append.mp mem with m | m
    · have : ∀ x ∈ head, x < 256 := by decide +kernel
      exact this x m
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
      scalar_tac
  generalize whole : head ++ table.map UScalar.val = data at small
  have size_ : (file table).size = data.length := by rw [size,← whole]; simp [long]
  intro i v at_
  have lt : i < data.length := (List.getElem?_eq_some_iff.mp at_).1
  have is := (List.getElem?_eq_some_iff.mp at_).2
  have less := small v (List.mem_of_getElem? at_)
  rw [Nat.zero_add,Elf.bytes,dite_eq_left (by omega)]
  have get : (file table).get i (by omega) = UInt8.ofNat data[i] := by simp [file,ByteArray.get,whole]
  rw [get,is]
  simp
  omega

theorem mapped (table : List Std.U8) {p n : Nat} (some_ : p < 80+table.length) (few : 80+table.length < 2^63) (inside : p+n ≤ 80+table.length) :
    mapRange (loaded table).view.segments (loaded table).bytes.size p n = some p := by
  have hit_ : hit p ⟨1,0,0,80+table.length,80+table.length⟩ = true := by simp [hit,limit]; omega
  simp [loaded,mapRange,hit_,well,translate,limit,size]; omega

theorem string_at (table : List Std.U8) (few : 80+table.length < 2^63) {i : Nat} {w : List Nat} {pre post : List Nat} (is : head = pre ++ (w ++ [0]) ++ post) (at_ : pre.length = 72+i) (solid : 0 ∉ w) :
    (loaded table).view.string (loaded table).bytes i = some w := by
  have has := holds table
  rw [is,show pre ++ (w ++ [0]) ++ post ++ table.map UScalar.val = pre ++ (w ++ [0]) ++ (post ++ table.map UScalar.val) by simp] at has
  have there := LoaderText.text_here has.part solid
  unfold View.string
  have base : (loaded table).view.offset (loaded table).bytes 72 1 = some 72 := mapped table (by omega) few (by omega)
  rw [show (loaded table).view.tags.lookup 5 = some 72 from rfl]
  simp only [Option.bind_eq_bind,Option.bind_some,base]
  rw [show (72+i) = 0+pre.length by omega]
  exact congrArg some there

def names (i : Nat) : Option (List Nat) := if i = 0 then some [] else if i = 1 then some [102] else if i = 3 then some [103] else none

theorem stored (table : List Std.U8) (few : 80+table.length < 2^63) : Stored (loaded table) rows names [] where
  machine := rfl
  layout := by simp [loaded,layoutOk,well,limit,size]; omega
  symbols := ⟨0,0,rfl,mapped table (by omega) few (by simp [rows]; omega),by
    have := holds table
    rw [head,List.append_assoc] at this
    exact Has.part (b := file table) (x := []) (by simpa using this)⟩
  strings := by
    intro r mem
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact string_at table few (pre := head.take 72) (post := head.drop 73) (by decide +kernel) (by decide +kernel) (by decide)
    · exact string_at table few (pre := head.take 73) (post := head.drop 75) (by decide +kernel) (by decide +kernel) (by decide)
    · exact string_at table few (pre := head.take 75) (post := head.drop 77) (by decide +kernel) (by decide +kernel) (by decide)
  versions := .inl ⟨rfl,rfl⟩

theorem table_there (table : List Std.U8) : Has (loaded table).bytes 80 (table.map UScalar.val) := by
  have := holds table
  have := Has.part (b := file table) (x := head) (z := []) (by simpa using this)
  rwa [long] at this

def zeros (n : Nat) (small : n ≤ 1000 := by decide) : Slice Std.U8 := .from (List.replicate n 0#u8) (by simp; scalar_tac)
def asks (f : Std.Usize → Std.U32) : core.ops.function.Fn Unit Std.Usize (core.result.Result Std.U32 anyhow.Error) where
  FnMutInst := ⟨⟨fun _ _ => fail .panic⟩,fun _ _ => fail .panic⟩
  call _ i := ok (.Ok (f i))
/-- The GNU hashes of `f` and `g`, and the hashes for the old table, whose symbol 0 is empty. -/
def gnu (i : Std.Usize) : Std.U32 := if i.val = 0 then 177675#u32 else 177676#u32
def sysv (i : Std.Usize) : Std.U32 := if i.val = 1 then 102#u32 else 103#u32

def succeeds (m : Result (core.result.Result Unit anyhow.Error × Slice Std.U8)) : Bool := match m.match with | .ok (.Ok _,_) => true | _ => false
#guard succeeds (write_gnu_table (asks gnu) (zeros 36) ⟨1#u32,1#u32⟩ 64#u32 1#u32 2#usize ())
#guard succeeds (write_sysv_table (asks sysv) (zeros 24) 1#u32 3#u32 ())

theorem few_rows : (∀ r ∈ rows, r.Small) ∧ (∀ r ∈ rows, (names r.name).isSome = true) := by
  refine ⟨fun r mem => ?_,by decide⟩
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> constructor <;> decide

/-- **A loader finds `f` and `g` through the GNU table** that Bald writes for them. -/
theorem gnu_found : Gives (write_gnu_table (asks gnu) (zeros 36) ⟨1#u32,1#u32⟩ 64#u32 1#u32 2#usize ()) fun r => r.1 = .Ok () → Gnu (loaded r.2.val) 3 80 := by
  intro r ran good
  obtain ⟨hashes,call,filled⟩ := GnuTable.filled (asks gnu) () ⟨1#u32,1#u32⟩ 1#u32 2#usize (zeros 36) (by decide) ⟨0,rfl⟩ (by decide) (by simp [zeros]) r ran () good
  have size_ : r.2.val.length = 36 := filled.size
  have two : hashes.length = 2 := by simpa using filled.symbols
  have few : 80+r.2.val.length < 2^63 := by omega
  refine ClaimedHashes.gnu_right (stored _ few) few_rows.1 few_rows.2 (by simp) filled (by decide) (by decide) (k := 0) rfl (mapped _ (by omega) few (by omega)) (table_there _) rfl ?_ ?_
  · intro n g row text hash at_ text_
    obtain ⟨h,h_,rfl⟩ : ∃ h, hashes[n]? = some h ∧ h.val = g := by simpa using hash
    have lt : n < 2 := by have := (List.getElem?_eq_some_iff.mp h_).1; omega
    have h_ := call (Usize.ofNatCore n (by scalar_tac)) h (by simpa using h_)
    have h_ : gnu (Usize.ofNatCore n (by scalar_tac)) = h := by simpa [asks] using h_
    rw [← h_]
    match n, lt with
    | 0, _ => cases at_; cases text_; rw [show gnu _ = 177675#u32 from by simp [gnu]]; decide +kernel
    | 1, _ => cases at_; cases text_; rw [show gnu _ = 177676#u32 from ite_eq_right (by simp)]; decide +kernel
  · intro i row at_ seen
    match i with
    | 0 => cases at_; simp at seen
    | i+1 => exact Nat.succ_le_succ (Nat.zero_le i)

theorem sysv_found : Gives (write_sysv_table (asks sysv) (zeros 24) 1#u32 3#u32 ()) fun r => r.1 = .Ok () → Sysv (loaded r.2.val) 3 80 := by
  intro r ran good
  obtain ⟨hashes,count,call,written,same⟩ := SysvTable.written (asks sysv) () (zeros 24) 1#u32 3#u32 (by decide) (by decide) (by simp [zeros]) (by simp [zeros]) r ran () good
  have size_ : r.2.val.length = 24 := by rw [same]; simp [zeros]
  have few : 80+r.2.val.length < 2^63 := by omega
  have two : hashes.length = 2 := by have : hashes.length+1 = 3 := count; omega
  refine ClaimedHashes.sysv_right (stored _ few) few_rows.1 few_rows.2 (by simp) written (by simp [size_,two]) (by decide) (mapped _ (by omega) few (by omega)) (table_there _) (by simp [two,rows]) ?_ ?_
  · intro n g row text hash at_ text_
    obtain ⟨h,h_,rfl⟩ : ∃ h, hashes[n]? = some h ∧ h.val = g := by simpa using hash
    have lt : n < 2 := by have := (List.getElem?_eq_some_iff.mp h_).1; omega
    have h_ := call (Usize.ofNatCore (n+1) (by scalar_tac)) h (by simp) (by simpa using h_)
    have h_ : sysv (Usize.ofNatCore (n+1) (by scalar_tac)) = h := by simpa [asks] using h_
    rw [← h_]
    match n, lt with
    | 0, _ => cases at_; cases text_; rw [show sysv _ = 102#u32 from by simp [sysv]]; decide +kernel
    | 1, _ => cases at_; cases text_; rw [show sysv _ = 103#u32 from ite_eq_right (by simp)]; decide +kernel
  · intro row at_
    cases at_; exact ⟨rfl,rfl⟩

/-- A definition with one parent, and one without. -/
def definitions : Slice bald_layout_types.VerDef := .from [⟨1#u16,1#u16,3#u32,7#u32,.new _⟩,⟨2#u16,0#u16,5#u32,8#u32,.from [3#u32] (by simp; scalar_tac)⟩] (by simp; scalar_tac)
#guard (match (definitions_size definitions).match with | .ok (.Ok n) => some n.val | _ => none) = some 64

/-- The table of defined versions takes 28+36 bytes. -/
theorem definitions_take : Gives (definitions_size definitions) fun r => ∀ n, r = .Ok n → n.val = 64 := by
  have two : definitions.val = [⟨1#u16,1#u16,3#u32,7#u32,.new _⟩,⟨2#u16,0#u16,5#u32,8#u32,.from [3#u32] (by simp; scalar_tac)⟩] := Slice.from_val _ _
  refine Gives.imp (VersionTables.definitions_sized definitions ?_) fun r is n ok_ => (is n ok_).trans (by rw [two]; simp [VersionTables.definitions_room])
  intro v mem
  rw [two] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp <;> scalar_tac

#print axioms definitions_take
#print axioms gnu_found
#print axioms sysv_found
end ClaimedHashesExample
