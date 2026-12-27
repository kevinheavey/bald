import IncrementalElfWrittenSample

/-! One successful production stream, including both calls in the old
file, the re-read jump and target bytes, and the new physical layout.
No coverage or queue witness is supplied by the caller. -/
open Aeneas Aeneas.Std Result IncrementalElf
open IncrementalElfNames (rows strong resolve Row)
open IncrementalElfNames.Cases (key weak fresh)
open IncrementalElfJoined.Sample
open IncrementalElfLeads (Data Fixed Applied OrdinaryCall Fits decision octets encoded
  before after selected observe agreement exact_fixup jump forwarded)
open IncrementalElfLeads.Cases (caller calls call text input scan object installed)
namespace IncrementalElfWritten.Example

private theorem field (i : Std.U64) (src : Data) (len : src.val.length = 10)
    (offset : i = 1#u64 ∨ i = 6#u64) :
    ∃ dst, Applied 4096#u64 (call i) 8192#u64 src dst ∧ dst.val.length = 10 := by
  have ordinary : OrdinaryCall (call i) := by
    refine ⟨rfl,rfl,?_⟩
    rcases offset with rfl | rfl <;> simp [call] <;> scalar_tac
  have fits : Fits 4096#u64 (call i) 8192#u64 src := by
    unfold Fits
    rw [len]
    rcases offset with rfl | rfl <;> decide
  obtain ⟨_,dst,run,_,_,bytes⟩ | ⟨miss,_⟩ := decision 4096#u64 (call i) 8192#u64 src ordinary
  · refine ⟨dst,run,?_⟩
    have eq := congrArg List.length bytes
    have size (x : Int) : (encoded x).length = 4 := rfl
    simp only [List.length_append,size,List.length_drop,List.length_take,octets,List.length_map,len] at eq
    have bound := fits.2
    omega
  · exact absurd fits miss

theorem callerRun : ∃ buf : Data, buf.val.length = 10 ∧ Fixed Applied (calls buf) (fun _ => 8192#u64) := by
  obtain ⟨mid,first,len⟩ := field 1#u64 input rfl (.inl rfl)
  obtain ⟨buf,last,size⟩ := field 6#u64 mid len (.inr rfl)
  refine ⟨buf,size,input,.cons first ?_ (.cons last ?_ .nil)⟩
  · intro r h
    obtain rfl := List.mem_singleton.mp h
    decide
  · intro _ h; cases h

private theorem placed (buf : Data) : ReplacedLink.Sound (layout buf []) where
  apart := by simp [layout]
  stamp := by simp [layout]
  suits p mem := by
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨Nat.one_dvd _,fun _ => ⟨⟨4096,10,0,10,false,true⟩,by simp [layout],?_⟩⟩
    simp [callerPiece,piece]

private theorem original {buf : Data} (ten : buf.val.length = 10) :
    bytes (Moving.file (image buf)) = (layout buf []).written.image := by
  funext i
  by_cases h : i < 10
  · have hi : i < buf.val.length := ten.symm ▸ h
    simp [PatchedLink.Written.image,PatchedLink.stamped,PatchedLink.Written.plain,PatchedLink.Written.byte,
      PatchedLink.Piece.Has,ReplacedLink.Layout.written,ReplacedLink.Placed.piece,layout,callerPiece,piece,h,ten]
    simp only [bytes,Moving.file,image,List.toList_toArray,List.getElem?_map]
    rw [List.append_assoc,List.getElem?_append_left hi]
    simp [hi]
  · simp [PatchedLink.Written.image,PatchedLink.stamped,PatchedLink.Written.plain,
      PatchedLink.Piece.Has,ReplacedLink.Layout.written,ReplacedLink.Placed.piece,layout,callerPiece,piece,h]

private theorem sound {buf : Data} {code : alloc.vec.Vec Std.U8}
    (fixed : Fixed Applied (calls buf) (fun _ => 8192#u64)) :
    ChangedNames.Sound (link false) (before (model buf code).out prior) := by
  have meaning : (link false).means key = some weak.place := by
    simp [link,IncrementalElfLeads.Cases.image,scan,object,IncrementalElfNames.Cases.input,rows,strong,resolve,weak]
  constructor
  · intro n
    by_cases h : n = key <;>
      simp [link,IncrementalElfLeads.Cases.image,scan,object,IncrementalElfNames.Cases.input,h,rows,strong,resolve,weak]
  · intro u n _ use
    change _ ∧ n = key at use
    rw [use.2,meaning]
    simp [Row.place]
  · intro u n _ use
    change u = caller ∧ n = key at use
    obtain ⟨rfl,rfl⟩ := use
    rw [meaning]
    have ref : IncrementalElfNames.Refers (calls buf).strings (calls buf).site (calls buf).section_ key := by
      refine ⟨rfl,call 1#u64,List.mem_cons_self,_,rfl,by decide,?_⟩
      simp [calls,call,caller,IncrementalElfLeads.Cases.strings]
    have body : IncrementalElfLeads.Body IncrementalElfLeads.Cases.previous weak := by
      constructor <;> simp [IncrementalElfLeads.Cases.previous]
    simp only [before,model,data,ite_true]
    exact IncrementalElfLeads.read_back exact_fixup fixed ref body (.direct rfl)

theorem live (mode : Bool) :
    ∃ buf code q, let j := job mode buf code
    let d := model buf code
    let p := after d.out (d.patch jobs)
    stream j j.rooms Moving.empty = ok (.Ok q) ∧
    ChangedNames.Checked command (fun _ => False) (link false) (link true) (before d.out prior) p ∧
    ChangedNames.Right (fun _ => False) prior.has (link true) p ∧
    Writes j.old j.new (Moving.file j.image) (j.result q) ∧ bytes (j.result q) = j.new.written.image ∧
    read (j.result q) 0 10 = buf.val ∧ read (j.result q) 19 10 = plain.val ∧
    jump 8192 (read (j.result q) 10 9) = some 12288 ∧
    p.has caller ∧ ¬p.repaired caller.1 ∧ p.leads caller key = some fresh.place ∧
    observe d.out.current (d.out.original caller) key = [some fresh.place,some fresh.place] := by
  obtain ⟨buf,ten,fixed⟩ := callerRun
  obtain ⟨code,made⟩ := installed
  obtain ⟨q,ran⟩ := executed mode buf made
  let j := job mode buf code
  let d := model buf code
  have ready := prepared mode ten made
  have out := produce ready ledger ran
  have run := joined ready out inputs (view ten made fixed out)
  have old := sound (code := code) fixed
  have h := IncrementalElfJoined.checked (fun _ => False) (full false) (full true) old.clear run detected
  have right := ChangedNames.right (full false) (full true) old h
  have has : (d.patch jobs).has caller :=
    h.roots caller ((run.noGC caller).mpr ⟨client,by simp [model,data,tables],rfl,List.mem_cons_self⟩)
  have left : ¬(d.patch jobs).repaired caller.1 := by change caller.1 ∉ jobs; simp [caller,jobs]
  have sel : selected scan (link false) key = some fresh := by simp [selected,scan,strong,fresh,weak]
  have pair := run.keeps.redirect caller key fresh has left ⟨rfl,rfl⟩ touched sel
  refine ⟨buf,code,q,ran,h,right.1,out.writes,(out.writes.exact (placed buf) (original ten)).2,?_,?_,?_,
    has,left,?_,?_⟩
  · rw [← ten]
    exact read_exact (retainedBytes ready out (saved ten))
  · exact read_exact (xs := plain.val) (out.fresh j.body List.mem_cons_self)
  · have eq : read (j.result q) 10 9 = code.val := slot ready out
    rw [eq]
    exact forwarded made
  · rw [right.2.leads caller key has ⟨rfl,rfl⟩]
    simp [link,IncrementalElfLeads.Cases.image,scan,object,IncrementalElfNames.Cases.input,rows,strong,resolve,weak,fresh]
  · have twice : ((calls buf).named key).length = 2 := by
      simp [IncrementalElfLeads.Calls.named,IncrementalElfLeads.Calls.key,calls,
        IncrementalElfLeads.Cases.strings,caller,text,call]
    simp only [model,data,ite_true] at pair ⊢
    exact (agreement (n := key) exact_fixup fixed pair.1 pair.2).trans (by rw [twice]; rfl)

#print axioms callerRun
#print axioms live
end IncrementalElfWritten.Example
