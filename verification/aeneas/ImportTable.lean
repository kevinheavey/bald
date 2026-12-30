import ImportRead

/-! Bald's import table is what the loader reads: in a section of its own,
with the address tables apart, or among the entries of other files. -/
open Aeneas Aeneas.Std Result bald_pe_import ImportWrites
open PeBytes (raw)
open PeStore (part store)
open ImportStore (effect)
open PeParts
namespace ImportTable
set_option linter.unusedSimpArgs false

/-! The sinks. -/

private theorem stores (buf : Slice Std.U8) (w : ValidatedWrite) (n : Nat) (len : (raw buf.val).length = n)
    (fits : (effect w).1+(effect w).2.length ≤ n) :
    ∃ r, apply_validated_write buf w = ok r ∧ raw r.val = store (raw buf.val) (effect w).1 (effect w).2 ∧
      (raw r.val).length = n := by
  rw [PeBytes.raw_length] at len
  obtain ⟨r,go,are⟩ := ImportStore.apply_ok buf w (by omega)
  exact ⟨r,go,are,by rw [are,PeStore.store_length (by rw [PeBytes.raw_length]; omega),PeBytes.raw_length,len]⟩

theorem fresh_takes (n : Nat) :
    Takes Fresh.Insts.Bald_pe_importSink (fun f : Fresh => raw f.val) into (·.length = n) n n := by
  constructor
  intro s w b size fits
  simp only [ite_self] at fits
  obtain ⟨r,go,are,len⟩ := stores s.slice w n size fits
  exact ⟨⟨r⟩,by simp only [Fresh.Insts.Bald_pe_importSink.put,lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair,go],are,len⟩

/-- A table at the start of a longer buffer. -/
theorem slice_takes (n k : Nat) (long : n ≤ k) :
    Takes SliceU8.Insts.Bald_pe_importSink (fun f : Slice Std.U8 => raw f.val) into (·.length = k) n n := by
  constructor
  intro s w b size fits
  simp only [ite_self] at fits
  exact stores s w k size (by omega)

/-- The table and the address tables, each in its own buffer. -/
def either (l : List UInt8 × List UInt8) (iat : Bool) (k : Nat) (x : List UInt8) : List UInt8 × List UInt8 :=
  if iat then (l.1,store l.2 k x) else (store l.1 k x,l.2)

theorem apart_takes (n k : Nat) :
    Takes Apart.Insts.Bald_pe_importSink (fun f : bald_pe_import.Apart => (raw f.table.val,raw f.iat.val)) either
      (fun l => l.1.length = n ∧ l.2.length = k) n k := by
  constructor
  rintro s w b ⟨size1,size2⟩ fits
  cases b with
  | true =>
    simp only [ite_true] at fits
    obtain ⟨r,go,are,len⟩ := stores s.iat.slice w k size2 fits
    exact ⟨{s with iat := ⟨r⟩},by simp only [Apart.Insts.Bald_pe_importSink.put,ite_true,lift,bind_ok,
      alloc.vec.Vec.deref_mut,uncurry_apply_pair,go],Prod.ext rfl are,size1,len⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at fits
    obtain ⟨r,go,are,len⟩ := stores s.table.slice w n size1 fits
    exact ⟨{s with table := ⟨r⟩},by simp only [Apart.Insts.Bald_pe_importSink.put,Bool.false_eq_true,ite_false,lift,bind_ok,
      alloc.vec.Vec.deref_mut,uncurry_apply_pair,go],Prod.ext are rfl,len,size2⟩

theorem rehearsal_takes (n k : Nat) : Takes Rehearsal.Insts.Bald_pe_importSink (fun _ : Rehearsal => ())
    (fun _ _ _ _ => ()) (fun _ => True) n k := ⟨fun s _ _ _ _ => ⟨s,rfl,rfl,trivial⟩⟩

theorem run_either (l : List UInt8 × List UInt8) (ps : List Part) :
    run either l ps = (run into l.1 (ps.filter (!·.iat)),run into l.2 (ps.filter (·.iat))) := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    change run either (either l p.iat p.off p.bytes) ps = _
    rw [ih]
    cases h : p.iat <;> simp [h,either,run,into]

/-! The whole directory. -/

/-- The empty row that ends the directory. -/
def nullPart (t : Idata) : Part := ⟨false,t.dir_off.val+20*t.dlls.val.length,List.replicate 20 0,true⟩

/-- Everything that an import table holds. -/
def table (w rva iatRva : Nat) (t : Idata) : List Part := nullPart t :: parts w rva iatRva t.dlls.val

/-- Parts are inside a buffer of `n` bytes and do not overlap. -/
structure Laid (n : Nat) (ps : List Part) : Prop where
  fits : ∀ p ∈ ps, p.off+p.bytes.length ≤ n
  apart : ps.Pairwise Clear

theorem filler_zero {w rva iatRva : Nat} {t : Idata} :
    ∀ p ∈ table w rva iatRva t, p.filler = true → p.bytes = List.replicate p.bytes.length 0 := by
  intro p hp
  simp only [table,parts,List.mem_cons,List.mem_flatMap,dllParts,List.mem_append,rowParts,importParts,entryParts,
    nameParts,endParts] at hp
  rcases hp with rfl | ⟨d,_,(h | ⟨i,_,h | h⟩) | h⟩
  · simp [nullPart]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp
  · split at h
    · cases h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp

/-- What an import table needs from its place in the image: it is below
2 GiB, its rows follow each other, and names have no zero byte. -/
structure Placed (planned iats w rva iatRva : Nat) (t : Idata) : Prop where
  above : 0 < rva
  slots : 0 < iatRva
  below : rva+planned < 2^31
  slots_below : iatRva+iats < 2^32
  rows : ∀ k d, t.dlls.val[k]? = some d → d.descriptor_off.val = t.dir_off.val+20*k
  clean : ∀ d ∈ t.dlls.val, PeParts.Clean d.name.bytes.val ∧
    ∀ i ∈ d.imports.val, i.by_ordinal = false → PeParts.Clean i.name.bytes.val
  fits : ∀ p ∈ table w rva iatRva t, p.off+p.bytes.length ≤ if p.iat then iats else planned

section
variable {planned iats w rva iatRva : Nat} {t : Idata}

theorem Placed.room (h : Placed planned iats w rva iatRva t) : ∀ d ∈ t.dlls.val, Room planned iats w rva iatRva d := by
  intro d hd
  have low := h.below
  have low' := h.slots_below
  have each (p) (hp : p ∈ dllParts w rva iatRva d) := h.fits p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d,hd,hp⟩))
  have r := each ⟨false,d.descriptor_off.val+16,PeLink.Tables.leBytes 4 (iatRva+d.iat_off.val),false⟩ (by simp [dllParts,rowParts])
  have n := each ⟨false,d.name_rva_off.val+d.name.bytes.val.length,[0],true⟩ (by simp [dllParts,endParts])
  have a := each ⟨false,d.ilt_off.val+d.imports.val.length*w,List.replicate w 0,true⟩ (by simp [dllParts,endParts])
  have b := each ⟨true,d.iat_off.val+d.imports.val.length*w,List.replicate w 0,true⟩ (by simp [dllParts,endParts])
  simp only [Bool.false_eq_true,ite_false,ite_true,PeLink.Tables.leBytes_length,List.length_replicate,List.length_cons,
    List.length_nil] at r n a b
  refine ⟨⟨by omega,by omega,by omega,by omega⟩,?_,by omega,by omega,by omega⟩
  rintro ⟨i,k⟩ hp
  have entry (p) (hp' : p ∈ importParts w rva d (i,k)) := each p (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,hp,hp'⟩)))
  have a := entry ⟨false,d.ilt_off.val+k*w,PeLink.Tables.leBytes w (value w rva i),false⟩ (by simp [importParts,entryParts])
  have b := entry ⟨true,d.iat_off.val+k*w,PeLink.Tables.leBytes w (value w rva i),false⟩ (by simp [importParts,entryParts])
  simp only [Bool.false_eq_true,ite_false,ite_true,PeLink.Tables.leBytes_length] at a b
  refine ⟨a,b,fun ord => ?_⟩
  have c := entry ⟨false,i.hint_name_off.val+2+i.name.bytes.val.length,[0],true⟩ (by
    simp only at ord; simp [importParts,nameParts,ord])
  simp only [Bool.false_eq_true,ite_false,List.length_cons,List.length_nil] at c
  exact ⟨by simp only; omega,by simp only; omega⟩

/-- What was checked before the writes is enough for every part to fit. -/
theorem room_fits {n : Nat} (null : t.dir_off.val+20*t.dlls.val.length+20 ≤ n)
    (room : ∀ d ∈ t.dlls.val, Room n n w rva iatRva d) :
    ∀ p ∈ table w rva iatRva t, p.off+p.bytes.length ≤ n := by
  intro p hp
  simp only [table,parts,List.mem_cons,List.mem_flatMap,dllParts,List.mem_append,rowParts,importParts,entryParts,
    nameParts,endParts] at hp
  rcases hp with rfl | ⟨d,hd,(h | ⟨⟨i,k⟩,hi,h | h⟩) | h⟩
  · simpa [nullPart] using null
  · have := (room d hd).row.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [PeLink.Tables.leBytes_length] <;> omega
  · have := (room d hd).entries _ hi
    simp only [EntryRoom] at this
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp only [PeLink.Tables.leBytes_length] <;> omega
  · have := ((room d hd).entries _ hi).2.2
    split at h
    · cases h
    · rename_i ord
      have := (this (by simpa using ord)).2
      simp only at this
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;>
        simp only [PeLink.Tables.leBytes_length,PeBytes.raw_length,List.length_cons,List.length_nil] <;> omega
  · have a := (room d hd).label
    have b := (room d hd).ends
    simp only [EndRoom] at b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [PeBytes.raw_length,List.length_cons,List.length_nil,List.length_replicate] <;> omega

theorem Placed.sane (h : Placed planned iats w rva iatRva t) : ∀ d ∈ t.dlls.val, ImportRead.Sane rva iatRva d := by
  intro d hd
  have room := h.room d hd
  have low := h.below
  refine ⟨(h.clean d hd).1,fun i hi ord => ⟨(h.clean d hd).2 i hi ord,?_⟩,h.above,h.slots,room.row.2.1,room.row.2.2.1,
    room.row.2.2.2⟩
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp hi
  have := (room.entries (i,k) (by rw [List.mem_zipIdx_iff_getElem?]; exact at_)).2.2 ord
  simp only at this
  omega

/-- What the loader makes of a table that is in memory: its imports, and
for each library the same names in the slots. -/
def Reads (m : PeLink.Tables.Memory) (machine : PeLink.Machine) (rva iatRva : Nat) (t : Idata) : Prop :=
  m.imports machine (rva+t.dir_off.val) = .ok (t.dlls.val.map (ImportRead.libraryOf machine.width iatRva)) ∧
    (∀ d ∈ t.dlls.val, m.list (m.importName machine.width) machine.width (iatRva+d.iat_off.val) = .ok (ImportRead.namesOf d)) ∧
  -- The row behind the last one is empty.
  m.number (rva+t.dir_off.val+20*t.dlls.val.length+12) 4 = .ok 0

theorem reads {m : PeLink.Tables.Memory} {machine : PeLink.Machine} (hw : machine.width = 4 ∨ machine.width = 8)
    (h : Placed planned iats machine.width rva iatRva t)
    (there : ImportRead.Loaded m rva iatRva (table machine.width rva iatRva t)) : Reads m machine rva iatRva t := by
  have each (d) (hd : d ∈ t.dlls.val) := ImportRead.row_read hw
    (fun p hp => there p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d,hd,hp⟩))) (h.sane d hd)
  have stop := there (nullPart t) (by simp [table])
  simp only [nullPart,Bool.false_eq_true,ite_false] at stop
  refine ⟨?_,fun d hd => (each d hd).2,?_⟩
  case refine_2 =>
    have split : List.replicate 20 (0 : UInt8) = List.replicate 12 0 ++ (PeLink.Tables.leBytes 4 0 ++ List.replicate 4 0) := by decide
    rw [split,PeLink.Tables.Memory.holds_append,PeLink.Tables.Memory.holds_append,List.length_replicate,← Nat.add_assoc] at stop
    exact PeLink.Tables.Memory.number_leBytes stop.2.1 (by decide)
  have fits := PeLink.Tables.Memory.holds_fits stop (by simp)
  refine PeLink.Tables.Memory.list_ok (by simp at fits ⊢; omega) ?_ ?_
  · intro k hk
    have hk' : k < t.dlls.val.length := by simpa using hk
    have at_ := List.getElem?_eq_getElem hk'
    have := (each _ (List.mem_of_getElem? at_)).1
    rw [h.rows k _ at_,← Nat.add_assoc] at this
    rw [this]; simp
  · rw [List.length_map,Nat.add_assoc]
    exact ImportRead.null_read stop

end

end ImportTable
