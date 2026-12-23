import ExportEncode
import PeLinkTablesExports

/-! What Bald's export writer promises: the loader reads back the DLL's name
and every export, with its ordinal, its names and its target. -/
open Aeneas Aeneas.Std bald_pe_export
open PeBytes (raw)
open PeStore (part store)
open PeLink.Tables (leBytes)
open PeParts ExportWrites
namespace ExportTables
set_option linter.unusedSimpArgs false

section
variable {N : Type} (f : N → Slice Std.U8)

/-- The names that the table lists for a position, in its order. -/
def namesAt (ed : Edata N) (i : Nat) : List String :=
  (ed.names.val.filter fun n => decide (n.ordinal_index.val = i)).map fun n => spelled (f n.name).val

/-- What a function's row stands for. An unused ordinal exports nothing. -/
def exportOf (ed : Edata N) (addresses : List Std.U32) (p : Option (FunctionPlan N) × Nat) : Option PeLink.Export :=
  p.1.map fun g => ⟨ed.base_ordinal.val+p.2,namesAt f ed p.2,match g.destination with
    | .Local _ => .address ((addresses[p.2]?.map (·.val)).getD 0)
    | .Forward n _ => .forward (spelled n.bytes.val)⟩

/-- The exports that a plan and the addresses of its functions stand for. -/
def exportsOf (ed : Edata N) (addresses : List Std.U32) : PeLink.Tables.Exports :=
  ⟨spelled ed.dllname.bytes.val,ed.functions.val.zipIdx.filterMap (exportOf f ed addresses)⟩

/-- What the table needs for its loader. The loader finds names by binary
search, and takes an address inside the table for a name. -/
structure Sound (rva : Nat) (ed : Edata N) (addresses : List Std.U32) : Prop where
  above : 0 < rva
  directory : ed.dir_off.val = 0
  library : Clean ed.dllname.bytes.val
  names : ∀ n ∈ ed.names.val, Clean (f n.name).val ∧ n.ordinal_index.val < ed.functions.val.length
  order : PeLink.Tables.ordered (fun x y => decide (x < y)) (ed.names.val.map fun n => spelled (f n.name).val) = true
  forwards : ∀ g, some g ∈ ed.functions.val → ∀ n off, g.destination = .Forward n off → Clean n.bytes.val
  addresses : ∀ (i : Nat) (g : FunctionPlan N) key, ed.functions.val[i]? = some (some g) → FunctionPlan.destination g = .Local key →
    ∃ v : Std.U32, addresses[i]? = some v ∧ 0 < v.val ∧ (v.val < rva ∨ rva+ed.size.val ≤ v.val)

/-- Every part of the table is in memory. -/
def Loaded (m : PeLink.Tables.Memory) (rva : Nat) (ps : List Part) : Prop := ∀ p ∈ ps, m.Holds (rva+p.off) p.bytes

private theorem text_read {m : PeLink.Tables.Memory} {rva off : Nat} {text : List Std.U8} (clean : Clean text)
    (h : Loaded m rva (stringParts off text)) : m.text (rva+off) = .ok (spelled text) := by
  refine PeLink.Tables.Memory.text_ended (writable_spelled clean) ?_
  rw [ended_spelled,PeLink.Tables.Memory.holds_append,PeBytes.raw_length,Nat.add_assoc]
  exact ⟨h ⟨false,off,raw text,false⟩ (by simp [stringParts]),h ⟨false,off+text.length,[0],true⟩ (by simp [stringParts])⟩

/-- Rows of a table, each of which reads as some value. -/
private theorem rows_read {α β : Type} {read : Nat → CoreLink.Result β} {stride : Nat} {out : α × Nat → β} (xs : List α)
    (a i : Nat) (row : ∀ k x, xs[k]? = some x → read (a+k*stride) = .ok (out (x,i+k))) :
    PeLink.Tables.Memory.rows read stride a xs.length = .ok ((xs.zipIdx i).map out) := by
  induction xs generalizing a i with
  | nil => rfl
  | cons x xs ih =>
    have first := row 0 x rfl
    have rest := ih (a+stride) (i+1) fun k y hk => by
      have := row (k+1) y (by simpa using hk)
      rw [show a+(k+1)*stride = a+stride+k*stride by rw [Nat.add_mul]; omega,show i+(k+1) = i+1+k by omega] at this
      exact this
    simp only [Nat.zero_mul,Nat.add_zero] at first
    simp only [PeLink.Tables.Memory.rows] at rest
    simp only [PeLink.Tables.Memory.rows,List.length_cons,List.range'_succ,List.mapM_cons,first,rest,List.zipIdx_cons,
      List.map_cons]
    rfl

private theorem unnumbered {α β : Type} (xs : List α) (g : α → β) : (xs.zipIdx.map fun p => g p.1) = xs.map g := by
  rw [show (fun p : α × Nat => g p.1) = g ∘ Prod.fst from rfl,← List.map_map,List.zipIdx_map_fst]

/-- The loader skips the rows that are zero. -/
private theorem kept_read {α : Type} {read : Nat × Nat → CoreLink.Result PeLink.Export} {v : α × Nat → Nat}
    {out : α × Nat → Option PeLink.Export} (xs : List α) (i : Nat)
    (row : ∀ k x, xs[k]? = some x → (v (x,i+k) = 0 ∧ out (x,i+k) = none) ∨
      (v (x,i+k) ≠ 0 ∧ ∃ e, out (x,i+k) = some e ∧ read (v (x,i+k),i+k) = .ok e)) :
    ((((xs.zipIdx i).map v).zipIdx i).filter (fun r => decide (r.1 ≠ 0))).mapM read = .ok ((xs.zipIdx i).filterMap out) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have first := row 0 x rfl
    have rest := ih (i+1) fun k y hk => by
      have := row (k+1) y (by simpa using hk)
      rwa [show i+(k+1) = i+1+k by omega] at this
    simp only [Nat.add_zero] at first
    simp only [List.zipIdx_cons,List.map_cons]
    rcases first with ⟨zero,none⟩ | ⟨some,e,is,go⟩
    · rw [List.filter_cons_of_neg (by simpa using zero),List.filterMap_cons_none none]
      exact rest
    · rw [List.filter_cons_of_pos (by simpa using some),List.filterMap_cons_some is,List.mapM_cons,go,rest]
      rfl

private theorem names_grouped (ed : Edata N) (count i : Nat) (hi : i < count) :
    (PeLink.Tables.grouped count ((ed.names.val.map fun n => spelled (f n.name).val).zip
      (ed.names.val.map fun n => n.ordinal_index.val))).getD i [] = namesAt f ed i := by
  rw [PeLink.Tables.grouped_get _ _ _ hi,List.zip_map',List.filter_map,List.map_map]
  rfl

/-- A loader that finds every part reads the exports. -/
theorem reads {m : PeLink.Tables.Memory} {ed : Edata N} {rva : Nat} {addresses : List Std.U32}
    (room : Room f rva ed) (sound : Sound f rva ed addresses) (h : Loaded m rva (table f rva ed addresses)) :
    m.exports rva ed.size.val = .ok (exportsOf f ed addresses) := by
  have dir (k v : Nat) (small : v < 2^32) (hp : ⟨false,ed.dir_off.val+k,leBytes 4 v,false⟩ ∈ directoryParts rva ed) :
      m.number (rva+k) 4 = .ok v := by
    have := h _ (List.mem_append_left _ hp)
    simp only [sound.directory,Nat.zero_add] at this
    exact PeLink.Tables.Memory.number_leBytes this (by simpa using small)
  have low : ed.base_ordinal.val < 2^16 := ed.base_ordinal.hmax
  have e0 := dir 12 _ room.library.2 (by simp [directoryParts])
  have e1 := dir 16 ed.base_ordinal.val (by omega) (by simp [directoryParts])
  have e2 := dir 20 _ room.functions_small (by simp [directoryParts])
  have e3 := dir 24 _ room.names_small (by simp [directoryParts])
  have e4 := dir 28 _ room.rows.2 (by simp [directoryParts])
  have e5 := dir 32 _ room.pointers.2 (by simp [directoryParts])
  have e6 := dir 36 _ room.ordinals.2 (by simp [directoryParts])
  have library : m.text (rva+ed.dllname_off.val) = .ok (spelled ed.dllname.bytes.val) :=
    text_read sound.library fun p hp => h p (by simp only [table,tail,List.mem_append]; exact .inr (.inr (.inr hp)))
  have row (k g) (at_ : ed.functions.val[k]? = some g) : Loaded m rva (functionParts rva ed.eat_off.val addresses (g,k)) :=
    fun p hp => h p (by
      simp only [table,ExportWrites.rows,List.mem_append,List.mem_flatMap]
      exact .inr (.inl ⟨_,by rw [List.mem_zipIdx_iff_getElem?]; exact at_,hp⟩))
  have label (k n) (at_ : ed.names.val[k]? = some n) :
      Loaded m rva (nameParts f rva ed.nameptr_off.val ed.ord_off.val (n,k)) := fun p hp => h p (by
      simp only [table,tail,List.mem_append,List.mem_flatMap]
      exact .inr (.inr (.inl ⟨_,by rw [List.mem_zipIdx_iff_getElem?]; exact at_,hp⟩)))
  have functions : PeLink.Tables.Memory.rows (m.number · 4) 4 (rva+ed.eat_off.val) ed.functions.val.length =
      .ok (ed.functions.val.zipIdx.map (value rva addresses)) := by
    refine rows_read _ _ _ fun k g at_ => ?_
    have here := row k g at_ ⟨false,ed.eat_off.val+k*4,leBytes 4 (value rva addresses (g,k)),false⟩ (by simp [functionParts])
    rw [Nat.zero_add,Nat.add_assoc]
    refine PeLink.Tables.Memory.number_leBytes here ?_
    show _ < 2^32
    cases g with
    | none => simp [value]
    | some g =>
      cases dest : g.destination with
      | Local key =>
        obtain ⟨v,is,_⟩ := sound.addresses k g key at_ dest
        simp only [value,dest,is]
        exact v.hmax
      | Forward n off =>
        simp only [value,dest]
        exact (room.forwards g (List.mem_of_getElem? at_) n off dest).2
  have names : PeLink.Tables.Memory.rows (fun p => do m.text (← m.number p 4)) 4 (rva+ed.nameptr_off.val)
      ed.names.val.length = .ok (ed.names.val.map fun n => spelled (f n.name).val) := by
    have := rows_read (read := fun p => do m.text (← m.number p 4)) (stride := 4)
      (out := fun p : NamePlan N × Nat => spelled (f p.1.name).val) ed.names.val (rva+ed.nameptr_off.val) 0 fun k n at_ => by
        have mem := List.mem_of_getElem? at_
        have here := label k n at_ ⟨false,ed.nameptr_off.val+k*4,leBytes 4 (rva+n.name_off.val),false⟩ (by simp [nameParts])
        have text := text_read (sound.names n mem).1 fun p hp => label k n at_ p (List.mem_append_right _ hp)
        rw [← Nat.add_assoc] at here
        simp only [PeLink.Tables.Memory.number_leBytes here (room.names n mem).2]
        exact text
    rw [this]; exact congrArg _ (unnumbered ed.names.val fun n => spelled (f n.name).val)
  have indices : PeLink.Tables.Memory.rows (m.number · 2) 2 (rva+ed.ord_off.val) ed.names.val.length =
      .ok (ed.names.val.map fun n => n.ordinal_index.val) := by
    have := rows_read (read := (m.number · 2)) (stride := 2)
      (out := fun p : NamePlan N × Nat => p.1.ordinal_index.val) ed.names.val (rva+ed.ord_off.val) 0 fun k n at_ => by
        have here := label k n at_ ⟨false,ed.ord_off.val+k*2,leBytes 2 n.ordinal_index.val,false⟩ (by simp [nameParts])
        rw [← Nat.add_assoc] at here
        exact PeLink.Tables.Memory.number_leBytes here n.ordinal_index.hmax
    rw [this]; exact congrArg _ (unnumbered ed.names.val fun n => n.ordinal_index.val)
  have inside : (ed.names.val.map fun n => n.ordinal_index.val).all (fun i => decide (i < ed.functions.val.length)) = true := by
    simp only [List.all_map,List.all_eq_true,Function.comp,decide_eq_true_eq]
    exact fun n hn => (sound.names n hn).2
  have kept := kept_read (v := value rva addresses) (out := exportOf f ed addresses)
    (read := fun (r : Nat × Nat) => do
      return (⟨ed.base_ordinal.val+r.2,(PeLink.Tables.grouped ed.functions.val.length
        ((ed.names.val.map fun n => spelled (f n.name).val).zip (ed.names.val.map fun n => n.ordinal_index.val))).getD r.2 [],
        ← m.exportTarget rva ed.size.val r.1⟩ : PeLink.Export)) ed.functions.val 0 fun k g at_ => by
    rw [Nat.zero_add]
    have hk := (List.getElem?_eq_some_iff.mp at_).1
    cases g with
    | none => exact .inl ⟨rfl,rfl⟩
    | some g =>
      refine .inr ?_
      have above := sound.above
      simp only [names_grouped f ed _ k hk,exportOf,Option.map_some]
      cases dest : g.destination with
      | Local key =>
        obtain ⟨v,is,pos,out⟩ := sound.addresses k g key at_ dest
        have : m.exportTarget rva ed.size.val v.val = .ok (.address v.val) := by
          unfold PeLink.Tables.Memory.exportTarget; rw [ite_eq_right (by omega)]
        simp only [value,dest,is,Option.map_some,Option.getD_some,this]
        exact ⟨by omega,_,rfl,rfl⟩
      | Forward n off =>
        have mem := List.mem_of_getElem? at_
        have fits := (room.forwards g mem n off dest).1
        have text := text_read (sound.forwards g mem n off dest) fun p hp => row k _ at_ p (by
          simp only [functionParts,forwardParts,dest]; exact List.mem_append_left _ hp)
        have : m.exportTarget rva ed.size.val (rva+off.val) = .ok (.forward (spelled n.bytes.val)) := by
          unfold PeLink.Tables.Memory.exportTarget; rw [ite_eq_left (by omega),text]; rfl
        simp only [value,dest,this]
        exact ⟨by omega,_,rfl,rfl⟩
  simp only [Bind.bind,Except.bind] at names kept
  unfold PeLink.Tables.Memory.exports
  simp only [e0,e1,e2,e3,e4,e5,e6,library,functions,names,indices,CoreLink.require,sound.order,inside,Bind.bind,Except.bind,
    ite_true]
  rw [kept]
  rfl

theorem room_fits {rva : Nat} {ed : Edata N} {addresses : List Std.U32} (room : Room f rva ed) :
    ∀ p ∈ table f rva ed addresses, p.off+p.bytes.length ≤ ed.size.val := by
  have string {off : Nat} {text : List Std.U8} (h : StringRoom ed.size.val rva off text) :
      ∀ p ∈ stringParts off text, p.off+p.bytes.length ≤ ed.size.val := by
    intro p hp
    have := h.1
    simp only [stringParts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> simp only [PeBytes.raw_length,List.length_cons,List.length_nil] <;> omega
  intro p hp
  simp only [table,tail,ExportWrites.rows,List.mem_append,List.mem_flatMap] at hp
  rcases hp with hp | ⟨⟨g,k⟩,hk,hp⟩ | ⟨⟨n,k⟩,hk,hp⟩ | hp
  · have := room.directory
    simp only [directoryParts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [PeLink.Tables.leBytes_length] <;> omega
  · have at_ := List.mem_zipIdx_iff_getElem?.mp hk
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := room.rows.1
    simp only at at_ this
    rcases List.mem_append.mp hp with hp | hp
    · cases g with
      | none => cases hp
      | some g =>
        cases dest : g.destination with
        | Local key => simp [forwardParts,dest] at hp
        | Forward n off =>
          simp only [forwardParts,dest] at hp
          exact string (room.forwards g (List.mem_of_getElem? at_) n off dest) p hp
    · rw [List.mem_singleton.mp hp]; simp only [PeLink.Tables.leBytes_length]; omega
  · have at_ := List.mem_zipIdx_iff_getElem?.mp hk
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := room.pointers.1
    have := room.ordinals.1
    simp only at at_ this
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> simp only [PeLink.Tables.leBytes_length] <;> omega
    · exact string (room.names n (List.mem_of_getElem? at_)) p hp
  · exact string room.library p hp

theorem filler_zero {rva : Nat} {ed : Edata N} {addresses : List Std.U32} :
    ∀ p ∈ table f rva ed addresses, p.filler = true → p.bytes = List.replicate p.bytes.length 0 := by
  have string {off : Nat} {text : List Std.U8} :
      ∀ p ∈ stringParts off text, p.filler = true → p.bytes = List.replicate p.bytes.length 0 := by
    intro p hp
    simp only [stringParts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> simp
  intro p hp
  simp only [table,tail,ExportWrites.rows,List.mem_append,List.mem_flatMap] at hp
  rcases hp with hp | ⟨⟨g,k⟩,_,hp⟩ | ⟨⟨n,k⟩,_,hp⟩ | hp
  · simp only [directoryParts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases List.mem_append.mp hp with hp | hp
    · cases g with
      | none => cases hp
      | some g =>
        cases dest : g.destination with
        | Local key => simp [forwardParts,dest] at hp
        | Forward n off => simp only [forwardParts,dest] at hp; exact string p hp
    · rw [List.mem_singleton.mp hp]; simp
  · rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> simp
    · exact string p hp
  · exact string p hp

/-- No plan makes the writer panic. -/
theorem encode_total (inst : core.convert.AsRef N (Slice Std.U8)) (hf : ∀ n, inst.as_ref n = .ok (f n))
    (ed : Edata N) (rva : Std.U64) (addresses : Slice Std.U32)
    (each : addresses.val.length = ed.functions.val.length) : ∃ r, encode inst ed rva addresses = .ok r :=
  let ⟨r,go,_⟩ := ExportEncode.encode_run f inst hf ed rva addresses each
  ⟨r,go⟩

/-- A table whose parts have room and do not overlap is written without an
error, and the loader reads every export from it. -/
theorem encode_reads (inst : core.convert.AsRef N (Slice Std.U8)) (hf : ∀ n, inst.as_ref n = .ok (f n))
    (ed : Edata N) (rva : Std.U64) (addresses : Slice Std.U32)
    (each : addresses.val.length = ed.functions.val.length) (room : Room f rva ed)
    (sound : Sound f rva ed addresses.val) (clear : (table f rva ed addresses.val).Pairwise Clear) :
    ∃ buf, encode inst ed rva addresses = .ok (.Ok buf) ∧ buf.val.length = ed.size.val ∧
      ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw buf.val) →
        m.exports rva.val ed.size.val = .ok (exportsOf f ed addresses.val) := by
  obtain ⟨r,go,post⟩ := ExportEncode.encode_run f inst hf ed rva addresses each
  cases r with
  | Err e => exact absurd room post
  | Ok buf =>
  obtain ⟨are,len⟩ := post
  refine ⟨buf,go,len,fun m h => reads f room sound fun p hp => ?_⟩
  have fits : ∀ p ∈ table f rva ed addresses.val, p.off+p.bytes.length ≤ (List.replicate ed.size.val (0 : UInt8)).length :=
    fun p hp => by rw [List.length_replicate]; exact room_fits f room p hp
  have kept := all_there fits clear false (fun _ => by simp) (filler_zero f) p hp
  rw [← kept,← are]
  exact holds_part h (by rw [PeBytes.raw_length,len]; exact room_fits f room p hp)

end

/-! A plan with a function, an unused ordinal and a forwarder meets the conditions. -/

private def text (b : Std.U8) : bstr.bstring.BString := ⟨alloc.vec.Vec.from [b] (by scalar_tac)⟩

private def sample : Edata (Slice Std.U8) :=
  ⟨64#u64,0#u64,40#u64,52#u64,56#u64,5#u16,
    alloc.vec.Vec.from [some ⟨(text 102#u8).bytes.deref,.Local none⟩,none,
      some ⟨(text 103#u8).bytes.deref,.Forward (text 104#u8) 60#u64⟩] (by scalar_tac),
    alloc.vec.Vec.from [⟨(text 102#u8).bytes.deref,58#u64,0#u16⟩] (by scalar_tac),62#u64,text 98#u8⟩

private def targets : List Std.U32 := [0x2000#u32,0#u32,0#u32]

example : Room id 0x1000 sample ∧ Sound id 0x1000 sample targets ∧ (table id 0x1000 sample targets).Pairwise Clear := by
  have fs : sample.functions.val = [some ⟨(text 102#u8).bytes.deref,.Local none⟩,none,
      some ⟨(text 103#u8).bytes.deref,.Forward (text 104#u8) 60#u64⟩] := alloc.vec.Vec.from_val ..
  have ns : sample.names.val = [⟨(text 102#u8).bytes.deref,58#u64,0#u16⟩] := alloc.vec.Vec.from_val ..
  have t (b : Std.U8) : (text b).bytes.val = [b] := alloc.vec.Vec.from_val ..
  have dll : sample.dllname.bytes.val = [98#u8] := t _
  refine ⟨⟨by decide,by simp [fs],by simp [ns],by decide,by simp [fs,sample],by simp [ns,sample],by simp [ns,sample],
    by simp only [StringRoom,dll]; decide,by simp [ns,StringRoom,PeBytes.viewed,t]; simp [sample],
    by simp [fs,StringRoom,t]; simp [sample]⟩,?_,?_⟩
  · refine ⟨by decide,rfl,by simp [dll,Clean],by simp [ns,fs,PeBytes.viewed,t,Clean],by simp [ns,PeLink.Tables.ordered],
      by simp [fs,t,Clean],?_⟩
    rintro (_ | _ | _ | k) g key h dest <;> simp [fs] at h
    · exact ⟨0x2000#u32,rfl,by decide,.inr (by decide)⟩
    · subst h; cases dest
  · simp only [table,ExportWrites.rows,tail,fs,ns,dll,directoryParts,functionParts,forwardParts,nameParts,stringParts,
      List.zipIdx_cons,List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,id,PeBytes.viewed,t]
    simp [sample,Clear,PeBytes.raw_length]

#print axioms encode_total
#print axioms encode_reads

end ExportTables
