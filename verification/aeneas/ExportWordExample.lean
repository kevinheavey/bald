import ExportWords
import LoopRounds

/-! `/export:f=g,data`, which both read: a name with another, and a word after them. -/
open Aeneas Aeneas.Std Result bald_pe_export_request
open ByteText (text)
namespace ExportWordExample
set_option linter.unusedSimpArgs false

def value : Slice Std.U8 := .from [102#u8,61#u8,103#u8,44#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac)

theorem lean : ∃ a, PeLink.Meaning.readExport (text value.val) = .ok (some a) ∧ a.marks = ["data"] := by
  have h : (match PeLink.Meaning.readExport (text value.val) with | .ok (some a) => a.marks == ["data"] | _ => false) = true := by decide +kernel
  split at h
  · rename_i a e; exact ⟨a,e,by simpa using h⟩
  · cases h

private theorem word_read {r : Slice Std.U8} (is : r.val = [100#u8,97#u8,116#u8,97#u8]) (source : Str) :
    ∃ a, attributes (some r) value source = ok (.Ok a) ∧ a.export_as = none := by
  have no : memchr_1.memchr.memchr 44#u8 r = ok none := by
    unfold memchr_1.memchr.memchr
    rw [dite_eq_right (by rw [is]; decide)]
  refine ⟨⟨.Auto,true,false,false,none⟩,?_,rfl⟩
  unfold attributes attributes_loop
  rw [LoopRounds.more (y := (none,⟨.Auto,true,false,false,none⟩)) ?_,LoopRounds.last ?_]
  · rfl
  · simp only [attributes_loop.body,no,«attribute»,core.slice.ascii.SliceU8.eq_ignore_ascii_case,is,lift,bind_ok,bind_tc_ok,uncurry_apply_pair]
    simp [core.str.lowerAscii,core.result.Result.Insts.CoreOpsTry.branch]

/-- **Bald and the Lean linker read the same export**, with the mark for data. -/
theorem exported (source : Str) : ∃ r a, parse_export value source = ok (.Ok r) ∧ PeLink.Meaning.readExport (text value.val) = .ok (some a) ∧
    a.marks = ["data"] ∧ ExportWords.Means r a := by
  have size : value.val = [102#u8,61#u8,103#u8,44#u8,100#u8,97#u8,116#u8,97#u8] := rfl
  have room : value.val.length < Std.Usize.max := by rw [size]; simp only [List.length_cons,List.length_nil]; scalar_tac
  obtain ⟨n,first,named,cut,no,rest⟩ := ExportWords.names_exact value room
  obtain ⟨rfl,r,more,is⟩ : first = [102#u8,61#u8,103#u8] ∧ ∃ r, n.rest = some r ∧ r.val = [100#u8,97#u8,116#u8,97#u8] := by
    rcases rest with ⟨h,_⟩ | ⟨r,h,e⟩
    · rw [← h,size] at no; simp at no
    · rw [size] at h
      obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩ := first <;> simp at h no
      · obtain ⟨rfl,rfl,rfl,h⟩ := h; exact ⟨rfl,r,e,h.symm⟩
      · exact absurd h.2.2.2.1 (by simp_all)
  obtain ⟨name_,target,aliased,dot⟩ := cut.other [102#u8] [103#u8] rfl (by decide) (by simp)
  have dot : n.dot = none := by
    cases d : n.dot with
    | none => rfl
    | some x => have := dot.mp (by rw [d]; rfl); simp at this
  obtain ⟨w,read,as_⟩ := word_read is source
  have copy : ∀ s : Slice Std.U8, ∃ w, alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok w := fun s => by
    obtain ⟨w,run,_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
    exact ⟨w,run⟩
  obtain ⟨nv,nr⟩ := copy n.«name»
  obtain ⟨tv,tr⟩ := copy n.target
  have ran : ∃ r, parse_export value source = ok (.Ok r) := by
    have e1 : core.slice.Slice.is_empty n.«name» = ok false := by simp [core.slice.Slice.is_empty,name_]
    have e2 : core.slice.Slice.is_empty n.target = ok false := by simp [core.slice.Slice.is_empty,target]
    unfold parse_export
    simp only [named,e1,e2,dot,more,read,aliased,nr,tr,core.result.Result.Insts.CoreOpsTry.branch,bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from,
      ExportRequest.new,Bool.false_eq_true,ite_false,ite_true,Option.isSome_none,core.option.Option.is_some,bind_ok,bind_tc_ok]
    simp [as_]
  obtain ⟨r,ran⟩ := ran
  obtain ⟨a,lean,marks⟩ := lean
  exact ⟨r,a,ran,lean,marks,ExportWords.request_exact room ran lean⟩
#print axioms exported
end ExportWordExample
