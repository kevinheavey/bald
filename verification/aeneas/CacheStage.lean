import CacheHead
import CacheFound

/-! Stream 92 for the shipped code: opening a cache.

`Opens d l` is what `load` in `bald-input-cache-format` does with the bytes `d` of the file, in terms of the functions that it
calls. `opened` shows that this meets `CacheClaims.Read` for any bytes, and `written_opens` that a file that the writer
made opens with all of its contents. Together with `CacheClaims.damaged` this is the claim.

Not covered: `load` opens and maps the file, installs the keys of the name hash, gives up on another environment
(`valid_notes`), and collects the entries by path. `RepeatedPaths` is about the last. -/
open Aeneas Aeneas.Std Result
namespace CacheStage
open CacheImage CacheClaims CacheFields CacheChecks CacheRows CacheHead CacheFound bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The notes are given if they are inside the file and fit their checksum. -/
theorem notes_exact {hash : Checksum} (is : Checks σ hash) (d : Slice Std.U8) (a n : Std.Usize) (long : 44 ≤ d.val.length) :
    ∃ r, sealed_notes (σ := σ) d a n = ok r ∧
      r.val = if a.val + n.val ≤ d.val.length ∧ (hash (part d.val a.val n.val)).toNat = num d.val 40 4 then part d.val a.val n.val else [] := by
  obtain ⟨o,run,spec⟩ := region_exact d a n
  have check := read32 d 40#usize long
  have empty : (Array.to_slice (Std.Array.empty Std.U8)).val = [] := by simp [Std.Array.empty]
  unfold sealed_notes
  simp only [global_simps]
  split_ifs at spec with inside
  · obtain ⟨r,rfl,rv⟩ := spec
    have sum := is r
    rw [rv] at sum
    by_cases same : w32 d 40 = ⟨hash (part d.val a.val n.val)⟩
    · refine ⟨r,by follow [↓known run,↓known check,↓known sum,same,↓reduceIte],?_⟩
      rw [ite_eq_left ⟨inside,(congrArg UScalar.val same).symm.trans (w32_val d 40)⟩,rv]
    · refine ⟨_,by follow [↓known run,↓known check,↓known sum,same,↓reduceIte]; rfl,?_⟩
      rw [empty,ite_eq_right fun h => same (UScalar.eq_of_val_eq ((w32_val d 40).trans h.2.symm))]
  · subst spec
    refine ⟨_,by follow [↓known run,↓known check]; rfl,?_⟩
    rw [empty,ite_eq_right fun h => inside h.1]

/-- The checksum that every change of the notes stores: at 40, over all of them. -/
theorem notes_patch {hash : Checksum} (is : Checks σ hash) (notes : Slice Std.U8) :
    ∃ p, CacheHeader.notes_check_patch (σ := σ) notes = ok p ∧ p.offset.val = 40 ∧ Stub.unsigned p.bytes.val = (hash notes.val).toNat := by
  refine ⟨_,by simp only [CacheHeader.notes_check_patch,is notes,CacheHeaderPatch.new,lift,bind_ok,bind_tc_ok]; rfl,rfl,?_⟩
  exact LeFields.value32 _

/-- A row of the index holds the bytes of its tables: `bytemuck` casts them without changing them. -/
structure Cast (σ : Type) [Foreign σ] [Calls σ] (v : EntryView (σ := σ)) (x : CacheRow) : Prop where
  globals : bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_input_facts.member.GsymMeta.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) v.tables.globals = ok x.regions.meta
  signatures : bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_input_facts.member.GsymMeta.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) v.tables.comdat_signatures = ok x.regions.sig
  lengths : bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_input_types.SectionNameLength.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) v.tables.section_name_lengths = ok x.regions.seclens
  reach : v.gcpre = x.regions.gcpre
  merged : v.mergescan = x.regions.mergescan
  patch : v.patch = x.regions.patch
  names_check : v.names_check = x.checks.names
  table_check : v.table_check = x.checks.tables
  patch_check : v.patch_check = x.checks.patch

/-- What a link knows of the input in a row, by the shipped comparisons. `keys` is the checksum of the installed keys. -/
structure Knows (σ : Type) [Foreign σ] [Calls σ] (keys : Std.U32) (x : CacheRow) (k : Known) : Prop where
  input : k.input = ⟨entryOf x.record,x.regions.path.val,[x.regions.meta.val,x.regions.sig.val,x.regions.seclens.val],
    [x.regions.gcpre.val,x.regions.mergescan.val],x.regions.patch.val⟩
  view : ∃ v : EntryView (σ := σ), Cast σ v x ∧ (∃ n, EntryView.names v = ok n ∧ k.names = decide (n = v.names_check)) ∧
    EntryView.tables_intact v keys = ok k.tables ∧ EntryView.patch_intact v = ok k.patch

private theorem view_exact {hash : Checksum} (is : Checks σ hash) {v : EntryView (σ := σ)} {x : CacheRow} (c : Cast σ v x) (key : Bytes) :
    EntryView.names v = ok ⟨namesCheck hash [x.regions.meta.val,x.regions.sig.val,x.regions.seclens.val]⟩ ∧
      EntryView.tables_intact v ⟨hash key⟩ = ok (decide (x.checks.tables = ⟨tableCheck hash key [x.regions.meta.val,x.regions.sig.val,x.regions.seclens.val]
        [x.regions.gcpre.val,x.regions.mergescan.val]⟩)) ∧
      EntryView.patch_intact v = ok (decide (x.checks.patch = ⟨hash x.regions.patch.val⟩)) := by
  have names : EntryView.names v = ok ⟨namesCheck hash [x.regions.meta.val,x.regions.sig.val,x.regions.seclens.val]⟩ := by
    simp only [EntryView.names,c.globals,c.signatures,c.lengths,bind_ok,bind_tc_ok]; exact names_exact is _ _ _
  refine ⟨names,?_,?_⟩
  · have := tables_exact is [x.regions.meta.val,x.regions.sig.val,x.regions.seclens.val] key x.regions.gcpre x.regions.mergescan
    simp only [EntryView.tables_intact,names,c.reach,c.merged,this,c.table_check,bind_ok,bind_tc_ok]
  · simp only [EntryView.patch_intact,c.patch,is x.regions.patch,c.patch_check,bind_ok,bind_tc_ok]

private theorem same_number (a : Std.U32) (b : BitVec 32) : a = ⟨b⟩ ↔ b.toNat = a.val :=
  ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h.symm⟩

/-- **What a link knows of an input is what the claim says.** -/
theorem knows_exact {hash : Checksum} (is : Checks σ hash) {symbol align : Nat} {d : Slice Std.U8} {i : Nat} {x : CacheRow} {k : Known}
    (found : Found symbol align d i x) (knows : Knows σ ⟨hash (keys d.val)⟩ x k) : k.input = input symbol d.val (entryOf x.record) ∧
      (k.names ↔ (namesCheck hash k.input.names).toNat = num (slot d.val i) 100 4) ∧
      (k.tables ↔ (tableCheck hash (keys d.val) k.input.names k.input.rest).toNat = num (slot d.val i) 68 4) ∧
      (k.patch ↔ (hash k.input.patch).toNat = num (slot d.val i) 84 4) := by
  obtain ⟨given,v,cast,⟨n,names,kn⟩,tables,patch⟩ := knows
  obtain ⟨r1,r2,r3⟩ := view_exact is cast (keys d.val)
  rw [r1] at names; rw [r2] at tables; rw [r3] at patch
  simp only [Result.ok.injEq] at names tables patch
  refine ⟨given.trans found.regions,?_,?_,?_⟩
  · rw [kn,← names,cast.names_check,decide_eq_true_eq,eq_comm,same_number,found.names,given]
  · rw [← tables,decide_eq_true_eq,same_number,found.tables,given]
  · rw [← patch,decide_eq_true_eq,same_number,found.patch,given]

private theorem inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem digest_unique {b : Bytes} {g k : Option Digest} (x : DigestAt b g) (y : DigestAt b k) : g = k := by
  have zero : ∀ z : Digest, DigestAt b none → DigestAt b (some z) → False := fun z n s => by
    have n : b = List.replicate 40 0#u8 := n
    have kind := s.1
    rw [n] at kind
    have : [0#u8] = [if z.zeroed.isSome then 2#u8 else 1#u8] := kind
    split_ifs at this <;> exact absurd this (by decide)
  cases g with
  | none => cases k with
    | none => rfl
    | some k => exact (zero k x y).elim
  | some g => cases k with
    | none => exact (zero g y x).elim
    | some k =>
      obtain ⟨x0,_,x2,x3,_⟩ := x
      obtain ⟨y0,_,y2,y3,_⟩ := y
      have kind := x0.symm.trans y0
      have at_ := x2.symm.trans y2
      have bytes := x3.symm.trans y3
      obtain ⟨g,gb⟩ := g
      obtain ⟨k,kb⟩ := k
      cases g <;> cases k
      · simp_all
      · exact absurd kind (by simp only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true,ite_true,ite_false]; decide)
      · exact absurd kind (by simp only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true,ite_true,ite_false]; decide)
      · simp only [Option.getD_some] at at_; simp only at bytes; rw [at_,bytes]

/-- Bytes hold one header. -/
theorem holds_unique {d : Bytes} {h k : Header} (x : Holds d h) (y : Holds d k) : h = k := by
  have g := digest_unique x.digest y.digest
  obtain ⟨a1,a2,a3,_,a5,a6,a7,a8,a9,_,b1,b2,b3,b4,b5,b6,b7,b8⟩ := x
  obtain ⟨c1,c2,c3,_,c5,c6,c7,c8,c9,_,e1,e2,e3,e4,e5,e6,e7,e8⟩ := y
  cases h; cases k
  simp only at *
  subst_vars; rfl

/-- What `load` does with the bytes of a cache. -/
structure Opens (σ : Type) [Foreign σ] [Calls σ] (hash : Checksum) (d : Slice Std.U8) (l : Loaded) : Prop where
  header : ∃ h, CacheHeader.decode_prefix (σ := σ) d d.len = ok (some h) ∧ l.header = headOf h ∧
    ∃ n, sealed_notes (σ := σ) d h.notes_offset h.notes_len = ok n ∧ l.notes = n.val
  keys : l.keys = keys d.val
  count : l.inputs.length = l.header.count
  inputs : ∀ (i : Nat) (o : Option Known), l.inputs[i]? = some o → ∃ a : Std.Usize, a.val = i ∧
    ((∃ x k, row_at (σ := σ) d a = ok (some (some x)) ∧ Knows σ ⟨hash (CacheImage.keys d.val)⟩ x k ∧ o = some k) ∨ row_at (σ := σ) d a = ok (some none) ∧ o = none)

/-- What stays outside of the translation: the hash returns, the running program has an identity, and rustc's layout of
the records. -/
structure Given (σ : Type) [Foreign σ] [Calls σ] (hash : Checksum) (exe symbol align : Nat) : Prop where
  checks : Checks σ hash
  self : ∃ e : Std.U64, bald_running_build_id.exe_identity (σ := σ) = ok e ∧ e.val = exe
  layout : Layout σ symbol align

variable {hash : Checksum} {exe symbol align : Nat}

/-- **A link that opens any bytes gets what the claim says.** -/
theorem opened (given : Given σ hash exe symbol align) {d : Slice Std.U8} {l : Loaded} (opens : Opens σ hash d l) : Read hash exe symbol align d.val l := by
  obtain ⟨is,⟨e,self,rfl⟩,layout⟩ := given
  obtain ⟨w,size,rfl⟩ := layout.size
  obtain ⟨h,dec,head,n,notes,nv⟩ := opens.header
  obtain ⟨o,run,spec⟩ := CacheHead.header_read is self size d d.len
  rw [dec] at run
  obtain rfl := inj run
  rcases spec with ⟨h',same,good,holds⟩ | ⟨no,_⟩
  swap
  · cases no
  obtain rfl := Option.some.inj same
  have len : d.len.val = d.val.length := by simp
  have long := good.prefix_
  obtain ⟨r,run,rv⟩ := notes_exact is d h.notes_offset h.notes_len (by omega)
  rw [notes] at run
  obtain rfl := inj run
  refine ⟨len ▸ good.ours,good.sealed_,head ▸ holds,?_,opens.keys,?_,opens.count,fun i o asked => ?_⟩
  · have := good.room
    rw [holds.count,len] at this
    rw [head]; exact this
  · rw [nv,rv,head]; rfl
  · obtain ⟨a,rfl,row⟩ := opens.inputs i o asked
    obtain ⟨o',run,spec⟩ := row_exact is layout d a
    rcases row with ⟨x,k,at_,knows,rfl⟩ | ⟨at_,rfl⟩
    · rw [at_] at run
      obtain rfl := inj run
      rcases spec with ⟨y,same,room,found,key⟩ | ⟨_,same,_⟩ | ⟨same,_⟩
      · obtain rfl : x = y := by simpa using same
        have path : x.regions.path.val = Table.bytes d.val 1 (entryOf x.record).path := congrArg Input.path found.regions
        rw [path] at key
        refine ⟨entryOf x.record,found.row,by simpa using found.bounded.path.1,?_⟩
        rw [ite_eq_left key]
        exact ⟨found.bounded,k,rfl,knows_exact is found knows⟩
      · simp at same
      · simp at same
    · rw [at_] at run
      obtain rfl := inj run
      rcases spec with ⟨_,same,_⟩ | ⟨r,_,room,row,fits,key⟩ | ⟨same,_⟩
      · simp at same
      · exact ⟨r,row,fits,by rw [ite_eq_right key]⟩
      · simp at same

/-- **A file that the writer made opens with everything that was written.** `casts` says that `load` can give the tables
their types. -/
theorem written_opens (given : Given σ hash exe symbol align) (casts : ∀ x, ∃ v : EntryView (σ := σ), Cast σ v x) {d : Slice Std.U8} {c : Contents}
    (w : Image hash exe symbol align c d.val) : Opens σ hash d (whole c) := by
  obtain ⟨is,⟨e,self,rfl⟩,layout⟩ := given
  obtain ⟨s,size,rfl⟩ := layout.size
  have top : d.val.length ≤ Std.Usize.max := d.property
  have len : d.len.val = d.val.length := by simp
  have room := w.room
  have long : 8456 ≤ d.val.length := Nat.le_trans (by simp only [entryAt,entriesAt,headerLength,keysLength]; omega) room
  have small : c.header.count ≤ Std.Usize.max := by simp only [entryAt,entryLength] at room; omega
  have places := w.notes.2.1
  have good : Good hash e.val s.val d.val d.len.val := {
    prefix_ := long, sealed_ := w.sealed_, ours := by rw [len]; exact w.ours
    state := by rw [w.holds.state]; exact w.holds.inverse
    digest := ⟨_,w.holds.digest⟩
    places := by rw [w.holds.count,w.holds.notesAt,w.holds.notesLength]; exact ⟨small,by omega,by omega⟩
    room := by rw [w.holds.count,len]; exact room }
  obtain ⟨o,dec,⟨h,rfl,_,holds⟩ | ⟨_,no⟩⟩ := CacheHead.header_read is self size d d.len
  swap
  · exact absurd good no
  have head : headOf h = c.header := holds_unique holds w.holds
  have at_ : h.notes_offset.val = c.header.notesAt := congrArg Header.notesAt head
  have length : h.notes_len.val = c.header.notesLength := congrArg Header.notesLength head
  obtain ⟨n,notes,nv⟩ := notes_exact is d h.notes_offset h.notes_len (by omega)
  refine ⟨⟨h,dec,head.symm,n,notes,?_⟩,w.keys.symm,by simpa [whole] using w.count,fun i o asked => ?_⟩
  · rw [nv,at_,length]
    have same : part d.val c.header.notesAt c.header.notesLength = c.notes := w.notes.1
    rw [same,ite_eq_left ⟨places,w.notes.2.2⟩]; rfl
  · simp only [whole,List.getElem?_map,Option.map_eq_some_iff] at asked
    obtain ⟨x,known,rfl⟩ := asked
    obtain ⟨row,same,bounded,key,names,tables,patch⟩ := w.inputs i x known
    have here : i < c.header.count := by rw [← w.count]; exact (List.getElem?_eq_some_iff.mp known).1
    have inside : entryAt i + 152 ≤ d.val.length := Nat.le_trans (by simp only [entryAt,entryLength]; omega) room
    let a : Std.Usize := .ofNatCore i (by scalar_tac)
    have av : a.val = i := rfl
    refine ⟨a,av,?_⟩
    have path : Table.bytes d.val 1 x.entry.path = x.path := congrArg Input.path same
    obtain ⟨o,run,spec⟩ := row_exact is layout d a
    rw [av] at spec
    rcases spec with ⟨y,rfl,_,found,_⟩ | ⟨r,_,_,row',_,other⟩ | ⟨_,no⟩
    · have entry : entryOf y.record = x.entry := row_unique found.row row
      obtain ⟨v,cast⟩ := casts y
      obtain ⟨r1,r2,r3⟩ := view_exact is cast (keys d.val)
      have regions := found.regions
      rw [entry,same] at regions
      obtain ⟨k,knows⟩ : ∃ k : Known, Knows σ ⟨hash (keys d.val)⟩ y k :=
        ⟨⟨⟨entryOf y.record,y.regions.path.val,[y.regions.meta.val,y.regions.sig.val,y.regions.seclens.val],
          [y.regions.gcpre.val,y.regions.mergescan.val],y.regions.patch.val⟩,_,_,_⟩,rfl,v,cast,⟨_,r1,rfl⟩,r2,r3⟩
      refine .inl ⟨y,k,run,knows,?_⟩
      obtain ⟨given,kn,kt,kp⟩ := knows_exact is found knows
      have given : k.input = x := by rw [given,entry,same]
      rw [given] at kn kt kp
      have all : k = ⟨x,true,true,true⟩ := by
        have h1 := kn.mpr names
        have h2 := kt.mpr (by rw [w.keys]; exact tables)
        have h3 := kp.mpr patch
        generalize k = k at given h1 h2 h3
        obtain ⟨_,_,_,_⟩ := k
        simp only at given h1 h2 h3
        rw [given,h1,h2,h3]
      rw [all]
    · obtain rfl := row_unique row' row
      rw [path] at other
      exact absurd key other
    · refine absurd ⟨inside,fun k mem => ?_,fun r row' => ?_⟩ no
      · have p := bounded.path.1; have n := bounded.names.1; have s := bounded.signatures.1; have l := bounded.lengths.1
        have g := bounded.reach.1; have m := bounded.merged.1; have q := bounded.patch.1
        have e0 := congrArg Table.at_ row.path; have e1 := congrArg Table.at_ row.names; have e2 := congrArg Table.at_ row.signatures
        have e3 := congrArg Table.at_ row.lengths; have e4 := congrArg Table.at_ row.reach; have e5 := congrArg Table.at_ row.merged
        have e6 := congrArg Table.at_ row.patch
        simp only at e0 e1 e2 e3 e4 e5 e6
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · obtain rfl := row_unique row' row
        exact ⟨by have := bounded.path.1; simpa [pathFits] using this,bounded⟩

#print axioms holds_unique
#print axioms notes_exact
#print axioms notes_patch
#print axioms opened
#print axioms written_opens
end CacheStage
