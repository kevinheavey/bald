import ClaimedSymbols

/-! The assumptions of `claimed` can hold together: a file with one symbol, which a relocation asks for. -/
open Aeneas Aeneas.Std Result
open WrittenSymbols ClaimedSymbols
open SeatedSymbols (count)
open SystemLink.Stages (Wanted Rows Asked)
open SystemLink.SymbolRows (Row file_exists asks_right)
namespace ClaimedWitness

/-- Symbol 10 is in row 1. -/
def one : Tables := { ExportTable.small with
  dynsyms := .from [10#u32] (by simp; scalar_tac)
  name_offsets := .from [0#u32] (by simp; scalar_tac)
  map := .Sparse ⟨[(10#u32,1#u32)]⟩
  aliases := .from [] (by simp)
  versym := .from [] (by simp) }

theorem size : count one = 1 := by simp [count,one]

/-- An undefined symbol without a type. -/
def undefined : Sym := ⟨0#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩

def noCopy : bald_output_dyn_symbols.MakeRows Unit Unit where
  of_alias _ _ := fail .panic
  ordinary _ _ _ _ := fail .panic

theorem rowed : Rowed noCopy one one () (fun _ _ s => s = undefined) [undefined] (· + 1) := by
  refine ⟨fun n pos le => ⟨n-1,by omega,by dsimp only; omega⟩,fun k lt => ?_⟩
  rw [size] at lt ⊢
  obtain rfl : k = 0 := by omega
  have syms : one.dynsyms.val = [10#u32] := alloc.vec.Vec.from_val _ _
  have places : one.name_offsets.val = [0#u32] := alloc.vec.Vec.from_val _ _
  have others : one.aliases.val = [] := Slice.from_val _ _
  have versions : one.versym.val = [] := alloc.vec.Vec.from_val _ _
  refine ⟨Nat.one_pos,Nat.le_refl 1,undefined,rfl,⟨fun _ => ⟨10#u32,0#u32,by rw [syms]; rfl,by rw [places]; rfl,rfl,?_⟩,fun high => ?_,by rw [versions]⟩⟩
  · exact ⟨⟨Nat.one_pos,by rw [size]⟩,by rw [others]; simp,by rw [syms,others]; rfl,by rw [places,others]; rfl,rfl,⟨1#u32,rfl,rfl⟩⟩
  · rw [syms] at high; simp at high

def asked : Asked := ⟨[],none,false,0,false⟩
def wanted : Wanted := { (default : Wanted) with requests := [asked], offers := [], copies := [] }

/-- The file and its tables. -/
theorem claimed_holds : ∃ (t : SystemLink.Stages.LoadedTables), ∀ part ∈ ["exports","copied variables","requests","other symbols","rows"],
    (part,true) ∈ wanted.parts ⟨[],[],[1],2⟩ t := by
  obtain ⟨t,file,⟨tag_,mapped,has⟩,-,own,versions⟩ := file_exists [empty,seen undefined] (by simp) (by decide)
  refine ⟨t,?_⟩
  let strings : List Std.U8 := [empty,seen undefined].flatMap fun r => r.bytes.map fun n => ⟨BitVec.ofNat 8 n⟩
  have strings_ : strings.map UScalar.val = [empty,seen undefined].flatMap Row.bytes := by decide
  have filed : Filed t [undefined] strings one.versym.val := ⟨file.machine,file.layout,by simpa using file.symbols,⟨0,0,tag_,mapped,by rw [strings_]; exact has⟩,
    .inl ⟨alloc.vec.Vec.from_val _ _,by rcases file.versions with ⟨-,h⟩ | ⟨h,-⟩; exact h; simp at h⟩⟩
  have name_ : NameText.Named strings 0 [] := ⟨(strings.map UScalar.val).tail,by rw [strings_]; decide,by simp⟩
  have sole {k s} (made : Made noCopy one one () (fun _ _ s => s = undefined) t [undefined] k (k+1) s) (lt : k < count one) : s = undefined := by
    rw [size] at lt
    obtain ⟨_,_,_,_,is,_⟩ := made.holds.usual (by rw [show one.dynsyms.val = [10#u32] from alloc.vec.Vec.from_val _ _]; simpa using lt)
    exact is
  refine claimed filed (row := (· + 1)) (offers_ := []) (copies_ := []) (requests_ := [0]) (by rw [size]; rfl) rowed (fun k lt s made => ?_) wanted _ (by rw [size]; simp) ⟨rfl,rfl,rfl⟩
    (by rw [size]) ⟨rfl,rfl,rfl⟩ (by simp [wanted]) (by simp [wanted]) (fun j o k s o_ k_ made => ?_) (fun k lt no => ?_) fun k lt _ s made some_ => ?_
  · refine ⟨[],?_⟩
    rw [sole made lt]
    exact name_
  · obtain ⟨rfl,rfl⟩ : j = 0 ∧ k = 0 := by
      cases j with
      | zero => exact ⟨rfl,by simpa using k_.symm⟩
      | succ j => simp at k_
    obtain rfl : asked = o := by simpa [wanted] using o_
    obtain rfl := sole made (by rw [size]; omega)
    exact asks_right (filed_stored filed) made.row (small _) numbers_small (by decide) (name_read filed name_) (by decide) rfl rfl (by simp [versions,asked]) (by decide) (by decide) (.inl rfl)
  · rw [size] at lt
    exact absurd (show k ∈ [0] by simp; omega) no
  · rw [sole made lt] at some_
    exact absurd rfl some_

#print axioms rowed
#print axioms claimed_holds
end ClaimedWitness
