import MachoEntry
import MachoLinkExported
import MachoRelocCases

/-! A program of one object with a weak `main`, which another image may replace: `entry_right` applies, and the program starts at its own. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
open MachoLink.Meaning (Link Image Seen)
namespace MachoEntryExample
open MachoTargets hiding entry_is
open MachoEntry MachoTargetCases (vec none_)

/-! ### The claim's side -/

def code : ByteArray := ⟨#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def main_ : MachoLink.Symbol := ⟨"_main",.inside 0,0x104,true,false,0x80⟩
def file : MachoLink.ObjectFile := { (default : MachoLink.ObjectFile) with
  arch := .arm64
  sections := #[⟨"__TEXT","__text",0,4,0x100,16,code,#[],0,0⟩]
  symbols := #[main_] }
def piece : MachoLink.Meaning.Piece := ⟨some 0,0,"__TEXT","__text",0,4,0,0x100,16,code,#[],#[]⟩
def chosen_ : CoreLink.Choice MachoLink.Claim := ⟨0,0,{ weak := true }⟩
def link : Link := { (default : Link) with
  job := { (default : MachoLink.Job) with
    arch := .arm64
    resolved := { files := #[file], table := { files := #["a.o"], globals := #[{ name := "_main", chosen := some chosen_ }], index := ({} : Std.HashMap String Nat).insert "_main" 0 } } }
  pieces := { all := #[piece], first := #[#[some 0]], atoms := #[#[#[⟨0,0,16,#[],#[]⟩]]] } }
def placed : Image := ⟨#[some 0x4020],#[],#[]⟩

theorem chosen_is : link.job.resolved.chosen "_main" = some chosen_ := by
  unfold MachoLink.Resolved.chosen CoreLink.Table.find?
  rw [show link.job.resolved.table.index = ({} : Std.HashMap String Nat).insert "_main" 0 from rfl]
  simp only [Std.HashMap.getElem?_insert_self]
  rfl

theorem named_is : link.job.resolved.named "_main" = .global "_main" := by
  have no : link.job.resolved.aliased "_main" = none := by
    unfold MachoLink.Resolved.aliased; rw [chosen_is]; rfl
  unfold MachoLink.Resolved.named
  rw [MachoLink.Bald.follow_self no]

theorem home_is : link.job.resolved.home (.global "_main") = .inside 0 0 0x104 := by
  unfold MachoLink.Resolved.home
  dsimp only
  rw [chosen_is]; rfl

theorem address_is (base : Nat) : link.address placed base (link.job.resolved.named "_main") = some 0x4024 := by
  rw [named_is]
  unfold Link.address Link.resolve
  rw [home_is]
  with_unfolding_all rfl

/-! ### Bald's side -/

def definition_ : bald_macho_core.Def := .Section 0#u32 0#u32 0x104#u64
def globals_ : bald_macho_name_map.NameMap bald_macho_core.Def :=
  ⟨vec 8#usize (Array.make 8#usize [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1#u32]),vec 1#usize (Array.make 1#usize [(7#u32,definition_)])⟩
def bald : RelocTargetContext := match MachoTargetCases.link (MachoTargetCases.piece (toStr "__text") 0#u32) with
  | .ok t => { t with globals := globals_ }
  | _ => { out_secs := .from [] (by simp), placements := ⟨⟨.from [] (by simp),none_⟩⟩, objects := .from [] (by simp), object_names := ⟨none_,none_⟩, globals := globals_, demangle := false }

theorem listed : Filed globals_ where
  slot i e at_ := by
    match i with
    | 0 => cases (show some _ = some e from at_); exact ⟨1#u32,rfl,rfl⟩
    | i+1 => cases (show none = some e from at_)
  entry id s at_ no := by
    have at_ : [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1#u32][id.val]? = some s := at_
    have zeros : ∀ n : Fin 8, n.val ≠ 7 → [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1#u32][n.val]? = some 0#u32 := by decide
    have seven_ : id.val = 7 := by_contra fun other => no (by
      have := zeros ⟨id.val,(List.getElem?_eq_some_iff.mp at_).1⟩ other
      cases this.symm.trans at_; rfl)
    obtain rfl : id = 7#u32 := UScalar.eq_of_val_eq seven_
    cases at_
    exact ⟨_,rfl⟩

theorem empty_ : Filed (⟨none_,none_⟩ : bald_macho_name_map.NameMap Std.U64) where
  slot i e at_ := by cases (show none = some e by simpa [none_] using at_)
  entry id s at_ no := by cases (show none = some s by simpa [none_] using at_)

theorem put_ : Put bald definition_ 0x4024 :=
  ⟨MachoTargetCases.piece (toStr "__text") 0#u32,0x4020,⟨_,rfl,rfl⟩,⟨⟨0#u32,0x20#u64⟩,_,rfl,rfl,rfl,by decide⟩,by decide,by decide,rfl⟩

theorem knows_ (s : Seen) : Knows bald ⟨none_,none_⟩ link s placed "_main" 7#u32 where
  globals := listed
  stubs := empty_
  own d has := by
    cases (show some definition_ = some d from has)
    exact ⟨_,put_,address_is _⟩
  other has := by cases (show some definition_ = none from has)

/-- **The program starts at its own `main`**, which is at 0x4024. -/
theorem started (s : Seen) : ∃ t, entry_addr bald.out_secs bald.placements bald.objects bald.globals ⟨none_,none_⟩ 7#u32 = ok t ∧
    (∀ a, t = some a → link.Enters s placed (link.job.resolved.named "_main") a.val) ∧ (t = none → lookup bald 7#u32 = none ∧ MachoTargets.entry (V := Std.U64) ⟨none_,none_⟩ 7#u32 = none) :=
  entry_right (knows_ s)
#print axioms started

end MachoEntryExample
