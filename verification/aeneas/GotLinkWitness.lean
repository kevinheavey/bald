import GotLink
import MergeWitness
/-! Two files for which `link_merged` says something: the first is that of `merged_holds`, and the second loads the address of the same variable and of the same IFUNC. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types FirstUses SlotPlaces AllPaths
set_option linter.unusedSimpArgs false
namespace GotTables
open bald_got_key (GotEntry GotTarget)
open IfuncOrigins.Example (World)
section
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- `merge_files` returns for a table without a dense index of global names, if the test for IFUNCs does. -/
theorem files_return {T : Type} {inst : core.ops.function.Fn T bald_input_types.GlobalId Bool} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {res : bald_resolve_types.Resolution (σ := σ)}
    {flags : Slice Std.U8} {iplt : bald_iplt_table.IpltTable} {arch : bald_elf_types.Arch} {lld pic canonical has_ifuncs : Bool} {imported : T} {may : GotTarget → Bool}
    (scans : Slice bald_reloc_scan.ScanResult) (eager : ∀ s ∈ scans.val, s.deferred_global_addresses = false) (simple : ∀ s ∈ scans.val, ∀ e ∈ s.got.val, plain e = true)
    (call : ∀ s ∈ scans.val, ∀ g, GotEntry.Addr g ∈ s.got.val → retain_got_address (core.ops.function.FnShared inst) (files,flags,iplt) g (arch,lld,pic,canonical) has_ifuncs imported = ok (may g)) :
    ∀ (todo : List bald_reloc_scan.ScanResult) (i : Nat) (l : List GotEntry) (t : GotTable), scans.val.drop i = todo → span t.global_addr = none → Holds t l → Room t.word.val (l ++ asked may todo) →
      ∃ u, files_ inst files res flags iplt (arch,lld,pic,canonical,has_ifuncs) imported ⟨scans,i⟩ t = ok (.Ok (),u) := by
  intro todo
  induction todo with
  | nil =>
    intro i l t rest _ _ _
    exact ⟨t,LoopRounds.last (by simp only [got.merge_files_loop.body,LoopRounds.noItem scans i rest,bind_ok,uncurry])⟩
  | cons s todo ih =>
    intro i l t rest sparse h room
    obtain ⟨next,rest',mem⟩ := LoopRounds.item scans i s todo rest
    have split_ : l ++ asked may (s :: todo) = l ++ s.got.val.filter (stays may) ++ asked may todo := by simp [asked]
    rw [split_] at room
    have value_ : (alloc.vec.Vec.deref s.got).val = s.got.val := by simp [alloc.vec.Vec.deref]
    by_cases none_ : s.got.val = []
    · obtain ⟨u,more⟩ := ih (i+1) l t rest' sparse h (by simpa [none_] using room)
      refine ⟨u,(LoopRounds.more ?_).trans more⟩
      simp only [got.merge_files_loop.body,next,bind_ok,uncurry]
      refine (Straight.pass (x := true) (by simp [alloc.vec.Vec.is_empty,none_]) _).trans rfl
    have same_ : s.got.val.filter (stays (retained (core.ops.function.FnShared inst) files flags iplt (arch,lld,pic,canonical) has_ifuncs imported)) = s.got.val.filter (stays may) := by
      refine List.filter_congr fun e m => ?_
      cases e <;> try rfl
      rename_i g
      have := call s mem g m
      have : retain_got_address (core.ops.function.FnShared (core.ops.function.FnShared inst)) (files,flags,iplt) g (arch,lld,pic,canonical) has_ifuncs imported = ok (may g) := this
      simp only [stays,retained]
      cases q : may g <;> rw [q] at this <;> simp [this]
    obtain ⟨u,run⟩ := merges (inst := core.ops.function.FnShared inst) (res := res) sparse h (alloc.vec.Vec.deref s.got) (by rw [value_]; exact simple s mem)
      (by rw [value_]; exact fun g m => call s mem g m) (by rw [value_]; exact room.before)
    obtain ⟨_,kept,h'⟩ := merged (inst := core.ops.function.FnShared inst) (files := files) (res := res) h (alloc.vec.Vec.deref s.got) (by rw [value_]; exact simple s mem)
      (by rw [value_,same_]; exact room.before) (fun slots is => by rw [is] at sparse; cases sparse) _ run
    rw [value_,same_] at h'
    obtain ⟨v,more⟩ := ih (i+1) _ u rest' (kept.span.trans sparse) h' (by rw [kept.word]; exact room)
    refine ⟨v,(LoopRounds.more ?_).trans more⟩
    simp only [got.merge_files_loop.body,next,bind_ok,uncurry]
    refine (Straight.pass (x := false) (by simpa [alloc.vec.Vec.is_empty] using none_) _).trans ?_
    simp only [Bool.false_eq_true,ite_false,eager s mem]
    refine (Straight.pass run _).trans ?_
    exact bind_ok _ _
end

namespace Example

/-- A file that asks for these entries, and nothing else. -/
def notes (got : alloc.vec.Vec GotEntry) : bald_reloc_scan.ScanResult := ⟨none,got,none,false,false,false,.new _,none,.new _,.new _,false,false,0#u8,false,false,.new _,none⟩

def first : bald_reloc_scan.ScanResult := notes (.from [x,.TlsLdIndex,f,x] (by simp; scalar_tac))
def second : bald_reloc_scan.ScanResult := notes (.from [f,x] (by simp; scalar_tac))
def link : Slice bald_reloc_scan.ScanResult := .from [first,second] (by simp; scalar_tac)

end Example
open Example

/-- **The assumptions of `link_merged` hold together.** The second file asks for nothing new: its variable has its word already, and the word of the IFUNC isn't here. -/
theorem link_merged_holds (res : bald_resolve_types.Resolution (σ := World)) : ∃ u, got.merge_files own blank link (files,res,flags,stubs) (.X86_64,false,false,true,true) () = ok (.Ok (),u) ∧
    u.entries.val.map (fun e => (e.1,e.2.val)) = [(x,0),(.TlsLdIndex,8)] ∧ u.size.val = 24 ∧ ∃ w, GotTable.get u x = ok (some w) := by
  have both (P : bald_reloc_scan.ScanResult → Prop) (a : P first) (b : P second) : ∀ s ∈ link.val, P s := by
    intro s mem
    have : s = first ∨ s = second := by simpa [link] using mem
    rcases this with rfl | rfl <;> assumption
  have one : first.got.val = [x,.TlsLdIndex,f,x] := by simp [first,notes]
  have two : second.got.val = [f,x] := by simp [second,notes]
  have simple : ∀ s ∈ link.val, ∀ e ∈ s.got.val, plain e = true := both _ (by simp [one,x,f,plain]) (by simp [two,x,f,plain])
  have calls : ∀ s ∈ link.val, ∀ g, GotEntry.Addr g ∈ s.got.val → retain_got_address (core.ops.function.FnShared own) (files,flags,stubs) g how true () = ok (may g) := by
    refine both _ (fun g m => answers g ?_) (fun g m => answers g ?_)
    · simpa [one,asks] using m
    · have : .Addr g = f ∨ .Addr g = x := by simpa [two] using m
      rcases this with e | e <;> rw [e] <;> simp [asks]
  have all : asked may link.val = [x,.TlsLdIndex,x,x] := by simp [asked,link,one,two,x,f,stays,may,List.filter_cons]
  have room : Room blank.word.val ([] ++ asked may link.val) := by
    rw [all]
    constructor <;> simp [blank,firsts,fresh,total,bytes,x]
  obtain ⟨u,run⟩ := files_return (inst := own) (files := files) (res := res) (flags := flags) (iplt := stubs) link (both _ rfl rfl) simple calls link.val 0 [] blank (by simp) rfl start room
  have same_ : asked (retained own files flags stubs how true ()) link.val = asked may link.val := by
    refine List.filter_congr fun e m => ?_
    obtain ⟨s,ms,me⟩ := List.mem_flatMap.1 m
    cases e <;> try rfl
    rename_i g
    have := calls s ms g me
    simp only [stays,retained]
    cases q : may g <;> rw [q] at this <;> simp [this]
  have whole : got.merge_files own blank link (files,res,flags,stubs) (.X86_64,false,false,true,true) () = ok (.Ok (),u) := by
    unfold got.merge_files
    exact (Straight.pass (r := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter link) rfl _).trans run
  obtain ⟨_,kept,holds⟩ := link_merged (inst := own) (files := files) (res := res) (flags := flags) (iplt := stubs) start link simple (by rw [same_]; exact room) (by intro s no; cases no) _ whole
  rw [same_] at holds
  have there := holds.has (s := first) (by simp [link]) (e := x) (by simp [one]) (by simp [x,stays,may])
  rw [all] at holds
  have word_ : u.word.val = 8 := by rw [kept.word]; rfl
  refine ⟨u,whole,?_,?_,there⟩
  · have rows := holds.rows
    rw [word_] at rows
    rw [rows]; simp [firsts,fresh,laid,bytes,x]
  · have size := holds.size
    rw [word_] at size
    rw [size]; simp [firsts,fresh,total,bytes,x]
#print axioms files_return
#print axioms link_merged_holds
end GotTables
