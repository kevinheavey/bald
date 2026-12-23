import LinkReferenceSequence
import LinkReferenceMixedProofs
import LinkReferenceArchive
import LinkReferenceIdentity

/-! Earlier archive searches are closed before any later input can
create demand. The only files carried forward are the exact occurrences
selected by an ordered extraction trace. -/
namespace LinkReference.Sequence
open LinkObjects LinkResolve Relr.Elf
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section
variable {reg files out : List ByteArray} {libs : List Archive} {opt : LinkOptions}
  {base : Nat} {o : Object} {b : ByteArray} {i : Input}

def Backed (base : Nat) (files : List α) (o : Object) (b : α) :=
  ∃ n, o.fileSlot = some (base+n) ∧ files[n]? = some b

theorem member_exact {files : List α} {b : α} : member base files o = .ok b ↔ Backed base files o b := by
  constructor
  · intro read
    cases slot : o.fileSlot with
    | none => simp [member,slot] at read
    | some n =>
      rw [member,slot] at read
      obtain ⟨_,test,rest⟩ := bind_read read
      have le := of_decide_eq_true (checked test)
      cases hit : files[n-base]? with
      | none => simp [hit] at rest
      | some data =>
        simp [hit,pure,Except.pure] at rest
        subst data
        exact ⟨n-base,by rw [slot,Nat.add_sub_of_le le],hit⟩
  · rintro ⟨n,slot,hit⟩
    simp [member,slot,need,hit,pure,Except.pure,Bind.bind,Except.bind]

inductive Copies (base : Nat) (files : List ByteArray) : List Object → List ByteArray → Prop
  | nil : Copies base files [] []
  | cons {o b os bs} : Backed base files o b → Copies base files os bs →
      Copies base files (o::os) (b::bs)

theorem Copies.backed {picked : List Object} (copies : Copies base files picked out)
    {k : Nat} (data : out[k]? = some b) :
    ∃ o, picked[k]? = some o ∧ Backed base files o b := by
  induction copies generalizing k with
  | nil => simp at data
  | @cons o raw os bs back _ ih =>
    cases k with
    | zero =>
      simp at data
      exact ⟨o,rfl,data ▸ back⟩
    | succ k => exact ih data

theorem copies_exact {os : List Object} :
    os.mapM (member base files) = .ok out ↔ Copies base files os out := by
  constructor
  · intro ok
    induction os generalizing out with
    | nil =>
      simp [pure,Except.pure] at ok
      subst out
      exact .nil
    | cons o os ih =>
      rw [List.mapM_cons] at ok
      obtain ⟨b,read,more⟩ := bind_read ok
      obtain ⟨bs,rest,h⟩ := bind_read more
      change Except.ok (ε := String) (b :: bs) = _ at h
      cases h
      exact .cons (member_exact.mp read) (ih rest)
  · intro copies
    induction copies with
    | nil => rfl
    | cons read _ ih =>
      rw [List.mapM_cons,member_exact.mpr read]
      simp [Bind.bind,Except.bind,ih,pure,Except.pure]

theorem archive_slots (src : Sources reg files opt i) :
    i.archive.length = files.length ∧
      ∀ n o, i.archive[n]? = some o → o.fileSlot = some (reg.length + n) := by
  have lengths : i.archive.length = files.length ∧
      i.regular.length = (opt.extra .reference).length + reg.length := by
    obtain ⟨os,front,back,len,_⟩ := src
    simp [front,back,len]
  refine ⟨lengths.1,?_⟩
  intro n o member
  have pos : (i.regular ++ i.archive)[i.regular.length+n]? = some o := by
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,member]
  rcases src.position pos with ⟨early,_⟩ | ⟨_,slot⟩
  · omega
  rw [slot]
  congr 1
  omega

/-- Extraction takes a physical occurrence out of the pool on each
step. Equal object bytes at two different slots still count twice. -/
theorem partition {mode live pool os} (trace : Trace mode live pool os) :
    ∃ unused, (live ++ pool).Perm (os ++ unused) := by
  induction trace with
  | @stop live pool _ => exact ⟨pool,.refl _⟩
  | @step live pool o result pull _ ih =>
    obtain ⟨unused,perm⟩ := ih
    have split := (List.perm_cons_erase pull.member).trans ((remainder_perm mode pool o).symm.cons o)
    exact ⟨unused,(split.append_left live).trans (by simpa using perm)⟩

theorem once {os : List Object} (src : Sources reg files opt i)
    (trace : i.extraction os) : (os.map Object.fileSlot).Nodup := by
  have unique : ((i.regular ++ i.archive).map Object.fileSlot).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro n m hn hm lt
    rw [List.getElem_map,List.getElem_map]
    simp only [List.length_map] at hn hm
    intro eq
    exact (Nat.ne_of_lt lt) (src.unique (List.getElem?_eq_getElem hn)
      (List.getElem?_eq_getElem hm) eq)
  obtain ⟨unused,perm⟩ := partition trace
  have all := (perm.map Object.fileSlot).nodup_iff.mp unique
  rw [List.map_append] at all
  exact (List.nodup_append.mp all).1

theorem suffix {mode live pool os} (trace : Trace mode live pool os) :
    ∃ rest, os = live ++ rest ∧ ∀ o ∈ rest, o ∈ pool := by
  induction trace with
  | stop => exact ⟨[],by simp⟩
  | @step live pool o result pull _ ih =>
    obtain ⟨xs,eq,m⟩ := ih
    refine ⟨o::xs,by simp [eq],?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl | tail
    · exact pull.member
    exact List.mem_of_mem_erase ((remainder_perm ..).mem_iff.mp (m a tail))

/-- Every selected identifier can be materialized. The two range
checks in `member` cannot reject a legal trace. -/
theorem materialized {os : List Object} (src : Sources reg files opt i)
    (supported : ∀ o ∈ os, o ∈ i.archive) :
    ∃ added, Copies reg.length files os added := by
  induction os with
  | nil => exact ⟨[],.nil⟩
  | cons o os ih =>
    obtain ⟨bs,copied⟩ := ih (fun x h => supported _ (List.mem_cons_of_mem _ h))
    obtain ⟨n,pos⟩ := List.mem_iff_getElem?.mp (supported o List.mem_cons_self)
    obtain ⟨len,slots⟩ := archive_slots src
    have bound := (List.getElem?_eq_some_iff.mp pos).choose
    have fits : n < files.length := by omega
    exact ⟨files[n]::bs,.cons ⟨n,slots n o pos,List.getElem?_eq_getElem fits⟩ copied⟩

def Search (opt : LinkOptions) (reg : List ByteArray) (libs : List Archive) (out : List ByteArray) : Prop :=
  ∃ files i parts absolute picked added,
    archiveGroup reg.length libs = .ok files ∧
    (∀ f ∈ selectedMembers reg.length files i, inspect f (Packing.ScriptLayout.rules opt) = .ok ()) ∧
    decodeWith reg files opt .reference = .ok (i,parts,absolute) ∧
    i.extraction (i.regular ++ picked) ∧ Copies reg.length files picked added ∧
    out = reg ++ added

theorem advance_exact : advance opt reg libs = .ok out ↔ Search opt reg libs out := by
  constructor
  · intro ok
    obtain ⟨files,read,more⟩ := bind_read ok
    obtain ⟨⟨i,parts,absolute⟩,decoded,more⟩ := bind_read more
    obtain ⟨_,inspected,next⟩ := bind_read more
    obtain ⟨added,bytes,done⟩ := bind_read next
    simp only [pure,Except.pure,Except.ok.injEq] at done
    obtain ⟨picked,e,_⟩ := suffix ((select_exact i _).mp rfl)
    refine ⟨files,i,parts,absolute,picked,added,read,inspectAll_exact.mp inspected,decoded,
      (select_exact _ _).mp e,copies_exact.mp ?_,done.symm⟩
    simpa [e] using bytes
  · rintro ⟨files,i,parts,absolute,picked,added,read,inspected,decoded,trace,bytes,rfl⟩
    simp only [advance,search,read,decoded,inspectAll_exact.mpr inspected,(select_exact _ _).mpr trace,
      List.drop_left,copies_exact.mpr bytes,Bind.bind,Except.bind,pure,Except.pure]

theorem advance_success {parts absolute}
    (read : archiveGroup reg.length libs = .ok files)
    (inspected : ∀ f ∈ selectedMembers reg.length files i, inspect f (Packing.ScriptLayout.rules opt) = .ok ())
    (decoded : decodeWith reg files opt .reference = .ok (i,parts,absolute)) :
    ∃ out, advance opt reg libs = .ok out := by
  have trace := (select_exact i _).mp rfl
  obtain ⟨picked,e,all⟩ := suffix trace
  obtain ⟨added,copied⟩ := materialized (decode_sources decoded) all
  exact ⟨_,advance_exact.mpr
    ⟨files,i,parts,absolute,picked,added,read,inspected,decoded,(select_exact _ _).mp e,copied,rfl⟩⟩

/-- A member retained from an earlier group was selected at that exact
point in the search. Its bytes are identified by a physical header,
including when the same archive or same bytes occur more than once. -/
theorem occurrence (hit : Search opt reg libs out) {k : Nat}
    (data : out[reg.length+k]? = some b) :
    ∃ files i parts absolute picked o n a r,
      archiveGroup reg.length libs = .ok files ∧
      decodeWith reg files opt .reference = .ok (i,parts,absolute) ∧
      i.extraction (i.regular ++ picked) ∧ picked[k]? = some o ∧
      o.fileSlot = some (reg.length+n) ∧ files[n]? = some b ∧
      a ∈ libs ∧ a.Physical false r b := by
  obtain ⟨files,i,parts,absolute,picked,added,read,_,decoded,trace,copies,rfl⟩ := hit
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at data
  obtain ⟨o,chosen,n,idx,slot⟩ := copies.backed data
  obtain ⟨j,a,pre,rows,r,arch,_,directory,_,localSlot⟩ := archive_slot read slot
  exact ⟨files,i,parts,absolute,picked,o,n,a,r,read,decoded,trace,chosen,idx,slot,
    List.mem_of_getElem? arch,(Archive.occurrence directory localSlot).1⟩

end

/-- Recover each selected occurrence from the concatenated physical
rows, before files receive their new regular slots. -/
def Interleaved (opt : LinkOptions) (reg : List ByteArray) (items : List (Tree Item)) (added : List ByteArray) :=
  ∃ regular batches, Mixed.declarations indexUnit .reference 0 reg = .ok regular ∧
    Mixed.catalogue indexUnit .reference reg.length items = .ok batches ∧
    let initial := opt.extra .reference ++ regular
    let done := Mixed.finish opt.archiveMode initial batches
    Copies reg.length (Mixed.files batches) (done.live.drop initial.length) added

theorem mixed_exact {opt : LinkOptions} {reg added : List ByteArray} {items : List (Tree Item)} :
    mixedFiles opt reg items .reference = .ok added ↔ Interleaved opt reg items added := by
  unfold mixedFiles mixed
  constructor
  · intro read
    obtain ⟨regular,first,rest⟩ := bind_read read
    obtain ⟨bs,rows,chosen⟩ := bind_read rest
    exact ⟨regular,bs,first,rows,copies_exact.mp chosen⟩
  · rintro ⟨regular,bs,first,rows,copies⟩
    rw [first]
    simp only [Bind.bind,Except.bind,rows]
    exact copies_exact.mpr copies

/-- Required inputs contribute in order. A nonfinal group can see only
the prefix to its left. The last group is the ordinary request pool. -/
inductive Processes (opt : LinkOptions) (gc : Bool) :
    List ByteArray → List Stage → Request → Prop
  | done {reg} : Processes opt gc reg [] ⟨reg,[],gc,opt,.code⟩
  | last {reg libs} : Processes opt gc reg [.group libs] ⟨reg,libs,gc,opt,.code⟩
  | required {reg xs files rest r} : Whole.expand reg.length xs = .ok files →
      Processes opt gc (reg ++ files) rest r → Processes opt gc reg (.required xs :: rest) r
  | mixed {reg items added rest r} : Interleaved opt reg items added →
      Processes opt gc (reg ++ added) rest r → Processes opt gc reg (.mixed items :: rest) r
  | search {reg libs picked next rest r} : Search opt reg libs picked →
      Processes opt gc picked (next :: rest) r →
      Processes opt gc reg (.group libs :: next :: rest) r

theorem lower_exact {opt : LinkOptions} {reg : List ByteArray} {gc : Bool} {stages : List Stage} {r : Request} :
    lower opt gc reg stages = .ok r ↔ Processes opt gc reg stages r := by
  constructor
  · intro read
    induction stages generalizing reg with
    | nil =>
      cases read
      exact .done
    | cons item rest ih =>
      cases item with
      | required xs =>
        rw [lower] at read
        obtain ⟨files,expanded,more⟩ := bind_read read
        exact .required expanded (ih more)
      | mixed items =>
        rw [lower] at read
        obtain ⟨added,selected,more⟩ := bind_read read
        exact .mixed (mixed_exact.mp selected) (ih more)
      | group libs =>
        cases rest with
        | nil =>
          cases read
          exact .last
        | cons next rest =>
          rw [lower] at read
          obtain ⟨pulled,selected,more⟩ := bind_read read
          exact .search (advance_exact.mp selected) (ih more)
  · intro processed
    induction processed with
    | done | last => rfl
    | required expanded _ ih => rw [lower,expanded];exact ih
    | mixed selected _ ih => rw [lower,mixed_exact.mpr selected];exact ih
    | search selected _ ih => rw [lower,advance_exact.mpr selected];exact ih

section
variable {opt : LinkOptions} {reg : List ByteArray} {gc : Bool} {stages : List Stage}
  {r : Request} {b : ByteArray}

/-- After a group is searched, later choices cannot move or remove a
selected input. Its new position is also its regular slot in the request. -/
theorem Processes.preserves (processed : Processes opt gc reg stages r) :
    ∃ tail, r.regular = reg ++ tail := by
  induction processed with
  | done | last => exact ⟨[],by simp⟩
  | @required reg _ files _ r _ _ ih | @mixed reg _ files _ r _ _ ih =>
    obtain ⟨tail,eq⟩ := ih
    exact ⟨files ++ tail,by simp [eq]⟩
  | search selected _ ih =>
    obtain ⟨_,_,_,_,_,added,_,_,_,_,_,rfl⟩ := selected
    obtain ⟨tail,eq⟩ := ih
    exact ⟨added ++ tail,by simp [eq]⟩

theorem correct (ok : (lower opt gc [] stages >>= link) = .ok b) :
    ∃ request, Processes opt gc [] stages request ∧ ValidLink request b := by
  obtain ⟨request,read,h⟩ := bind_read ok
  exact ⟨request,lower_exact.mp read,link_correct h⟩

theorem complete :
    (∃ image, (lower opt gc [] stages >>= link) = .ok image) ↔
      ∃ request j, Processes opt gc [] stages request ∧ prepare request = .ok j ∧ Buildable j := by
  constructor
  · rintro ⟨image,ok⟩
    obtain ⟨request,read,h⟩ := bind_read ok
    obtain ⟨j,accepted,legal⟩ := (link_complete request).mp ⟨image,h⟩
    exact ⟨request,j,lower_exact.mp read,accepted,legal⟩
  · rintro ⟨request,j,processed,accepted,legal⟩
    obtain ⟨image,h⟩ := (link_complete request).mpr ⟨j,accepted,legal⟩
    refine ⟨image,?_⟩
    rw [lower_exact.mpr processed]
    exact h

end

end LinkReference.Sequence
