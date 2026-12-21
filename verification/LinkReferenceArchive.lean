import LinkReferenceThinProofs
import LinkReferenceBsdProofs
import LinkReferenceInput
import LinkReferenceWinners

/-! Check the relation between the parsed archive index and the actual
member bytes fed to the reference linker. Header positions include even
alignment and skip both metadata records. -/
namespace LinkObjects.Ar
open Relr.Elf LinkResolve
set_option maxRecDepth 4096

def Span (b : ByteArray) (pos : Nat) (kind : NameField) (data : ByteArray) (next : Nat) (label : ByteArray) : Prop :=
  pos+60 ≤ b.size ∧ bytes b (pos+58) = 96 ∧ bytes b (pos+59) = 10 ∧
  nameField b pos kind = .ok label ∧
  ∃ n, decimal b (pos+48) 10 = .ok n ∧ n > 0 ∧
    data = b.extract (pos+60) (pos+60+n) ∧ next = pos+60+n+n%2 ∧ next ≤ b.size ∧
    (n%2 ≠ 0 → bytes b (pos+60+n) = 10)

theorem header_span {b pos kind data next label} (ok : headerAt b pos kind = .ok (data,next,label)) :
    Span b pos kind data next label := by
  obtain ⟨_,head,more⟩ := bind_read ok
  obtain ⟨label',name,more⟩ := bind_read more
  obtain ⟨n,size,more⟩ := bind_read more
  obtain ⟨_,body,more⟩ := bind_read more
  obtain ⟨_,pad,h⟩ := bind_read more
  have fh := checked head
  have bound := checked body
  have even := checked pad
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at fh bound even
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨fh.1.1,fh.1.2,fh.2,name,n,size,bound.1,rfl,rfl,by omega,
    fun odd => (even.resolve_left odd).2⟩

inductive Chain (b : ByteArray) (mode : ReadMode) (names : LongNames) (decode : Reader) :
    Nat → Nat → List Member → Prop where
  | stop (idx : Nat) : Chain b mode names decode idx b.size []
  | step {idx pos data next label unit rest} :
      Span b pos (.member names) data next label →
      decode idx data mode = .ok unit →
      Chain b mode names decode (idx+1) next rest →
      Chain b mode names decode idx pos (⟨pos,data,published mode unit.object,label⟩ :: rest)

theorem chain {decode b mode names fuel idx pos ms} (ok : scan b mode names fuel idx pos decode = .ok ms) :
    Chain b mode names decode idx pos ms := by
  induction fuel generalizing idx pos ms with
  | zero =>
    rw [scan] at ok
    obtain ⟨_,stop,last⟩ := bind_read ok
    have done := beq_iff_eq.mp (checked stop)
    simp only [pure,Except.pure,Except.ok.injEq] at last
    subst pos ms
    exact .stop _
  | succ fuel ih =>
    rw [scan] at ok
    split at ok
    · rename_i done
      simp only [pure,Except.pure,Except.ok.injEq] at ok
      have eq := beq_iff_eq.mp done
      subst pos ms
      exact .stop _
    obtain ⟨⟨data,next,label⟩,span,more⟩ := bind_read ok
    obtain ⟨u,read,more⟩ := bind_read more
    obtain ⟨_,_,more⟩ := bind_read more
    obtain ⟨rest,recurs,last⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at last
    subst ms
    exact .step (header_span span) read (ih recurs)

theorem Chain.member {decode b mode names idx pos ms} (h : Chain b mode names decode idx pos ms)
    {i : Nat} {m : Member} (slot : ms[i]? = some m) :
    pos ≤ m.offset ∧ ∃ next unit, Span b m.offset (.member names) m.data next m.name ∧
      decode (idx+i) m.data mode = .ok unit ∧ m.object = published mode unit.object := by
  induction h generalizing i with
  | stop => simp at slot
  | @step idx pos data next label unit rest span read _ ih =>
    cases i with
    | zero =>
      simp at slot
      subst m
      exact ⟨Nat.le_refl _,next,unit,span,read,rfl⟩
    | succ i =>
      obtain ⟨bound,n,u,record,file,eq⟩ := ih (i := i) slot
      obtain ⟨_,_,_,_,_,_,_,_,step,_,_⟩ := span
      rw [show idx + (i+1) = idx+1+i by omega]
      exact ⟨by omega,n,u,record,file,eq⟩

/-- Every provider in the validated GNU symbol index points to a
physical header. File numbers start at base, after the regular objects.
The optional long-name table occupies no number and offers no symbol. -/
theorem indexed {decode b base mode data} (ok : archiveMembers b base mode decode = .ok data) :
    ∃ index names pos ms, directory b = .ok (index,names,pos) ∧ Chain b mode names decode base pos ms ∧
      data = ms.map Member.data ∧ index = expected ms ∧
      ∀ (pool : Nat → Bool) k,
        (index.find? (fun e => pool e.offset && e.name == k)).map Entry.offset =
          (ms.find? (fun m => pool m.offset && provides k m.object)).map Member.offset := by
  obtain ⟨index,members,parsed,bytes,eq,first⟩ := archive_exact ok
  obtain ⟨⟨es,names,pos⟩,head,more⟩ := bind_read parsed
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨ms,rows,h⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨_,_,_,_,head,chain rows,bytes,eq,first⟩

end LinkObjects.Ar

namespace LinkReference
open LinkObjects LinkObjects.Ar

/-- A regular member has an embedded span. A thin member has a
fixed-width header and a path into the corresponding file snapshot. -/
def Archive.Physical (a : Archive) (whole : Bool) (i : Nat) (data : ByteArray) :=
  match a with
  | .regular b => ∃ names start pos next label,
      ((∃ index, Ar.directory b = Except.ok (index,names,start)) ∨
        (whole ∧ isArchive b ∧ memberStart b 8 = Except.ok (names,start))) ∧
      start ≤ pos ∧ Span b pos (.member names) data next label
  | .bsd b => Bsd.Physical b whole i data
  | .thin b fs => Thin.Physical b fs whole i data

theorem Archive.occurrence {decode} {a : Archive} {base rows i data}
    (read : a.lazyMembers base .reference decode = .ok rows) (slot : rows[i]? = some data) :
    a.Physical false i data ∧ ∃ u, decode (base+i) data .reference = .ok u := by
  cases a with
  | bsd b => exact Bsd.occurrence read slot
  | thin b fs => exact Thin.occurrence read slot
  | regular b =>
    obtain ⟨index,names,start,ms,head,layout,same,_⟩ := Ar.indexed read
    rw [same,List.getElem?_map] at slot
    obtain ⟨m,atRow,rfl⟩ := Option.map_eq_some_iff.mp slot
    obtain ⟨lo,next,u,span,unit,_⟩ := layout.member atRow
    exact ⟨⟨names,start,m.offset,next,m.name,.inl ⟨index,head⟩,lo,span⟩,u,unit⟩

/-- Recover the archive number as well as the local slot and the
complete set of preceding members. Equal bytes in different archives
are distinct inputs, even when the header offsets coincide. -/
theorem archive_slot {decode} {bs : List Archive} {files : List ByteArray} {base i : Nat} {data : ByteArray}
    (read : archiveGroup base bs .reference decode = .ok files) (slot : files[i]? = some data) :
    ∃ n b before rows k, bs[n]? = some b ∧
      archiveGroup base (bs.take n) .reference decode = .ok before ∧
      b.lazyMembers (base + before.length) .reference decode = .ok rows ∧
      i = before.length + k ∧ rows[k]? = some data := by
  induction bs generalizing base files i with
  | nil =>
    simp [archiveGroup,pure,Except.pure] at read
    simp [read] at slot
  | cons b tail ih =>
    rw [archiveGroup] at read
    obtain ⟨xs,front,more⟩ := bind_read read
    obtain ⟨ys,rest,done⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at done
    subst files
    by_cases early : i < xs.length
    · rw [List.getElem?_append_left early] at slot
      exact ⟨0,b,[],xs,i,rfl,rfl,front,(Nat.zero_add i).symm,slot⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at slot
      obtain ⟨n,y,pre,rows,k,atFile,earlier,localRows,idx,m⟩ := ih rest slot
      refine ⟨n+1,y,xs ++ pre,rows,k,?_,?_,?_,?_,m⟩
      · simpa using atFile
      · simp [List.take_succ_cons,archiveGroup,front,earlier,Bind.bind,Except.bind,pure,Except.pure]
      · rw [List.length_append,← Nat.add_assoc]
        exact localRows
      · rw [List.length_append]
        omega

theorem physical_member {r : Request} {j : Job} (ok : prepare r = .ok j)
    {ms : List ByteArray} (read : r.members = .ok ms)
    {i : Nat} {data : ByteArray} (slot : ms[i]? = some data) :
    ∃ n b before rows k u,
      r.archives[n]? = some b ∧
      archiveGroup r.regular.length (r.archives.take n) = .ok before ∧
      b.lazyMembers (r.regular.length + before.length) = .ok rows ∧
      i = before.length + k ∧ rows[k]? = some data ∧
      b.Physical false k data ∧
      indexUnit (r.regular.length+i) data .reference = .ok u ∧
      i < j.source.input.archive.length := by
  obtain ⟨os,files,inputs⟩ := input_declarations ok
  rw [read] at files
  cases files
  obtain ⟨objs,_,arc,len,_⟩ := inputs
  have bound : i < j.source.input.archive.length := by
    rw [arc,List.length_drop,len,List.length_append]
    have h := (List.getElem?_eq_some_iff.mp slot).choose
    omega
  obtain ⟨n,b,pre,rows,k,atFile,earlier,archive,idx,localSlot⟩ := archive_slot read slot
  obtain ⟨physical,u,unit⟩ := Archive.occurrence archive localSlot
  rw [Nat.add_assoc,← idx] at unit
  exact ⟨n,b,pre,rows,k,u,atFile,earlier,archive,idx,localSlot,physical,unit,bound⟩

end LinkReference
