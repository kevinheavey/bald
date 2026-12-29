import MachoCommandPuts
import MachoSegmentCommand

/-! What Bald's segment commands leave in the file, for 64-bit images: the bytes of `Load.segment`. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoLink.Loads (fields Load)
open MachoOctets (octets step)
open MachoWriteAt (word32 word64)
open MachoSegmentWords (wide is_wide)
open MachoCommandPuts
open bald_macho_commands
namespace MachoCommandSegments
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Go on behind a `?` that found no error. -/
macro "past " run:ident " with " w:ident o:ident f:ident : tactic => `(tactic| (
  obtain ⟨⟨⟨⟨⟩⟩ | e,$o,$f⟩,$w,$run⟩ := step $run
  rotate_left
  · simp only [uncurry,stops,fails,bind_ok] at $run:ident
    simp at $run:ident
  simp only [uncurry,goes,bind_ok] at $run:ident))

theorem word_did {z out off d} (h : On z out off d) {a : bald_macho_core.Arch} (w : wide a = true) {v : Std.U64} {field : Str} {out' off'}
    (run : put_word out off a v field = ok (.Ok (),out',off')) : On z out' off' (d ++ fields [(8,v.val)]) := by
  unfold put_word at run
  rw [is_wide,w] at run
  simp only [bind_ok,ite_true,lift] at run
  obtain ⟨⟨o,f⟩,one,run⟩ := step run
  obtain ⟨-,rfl,rfl⟩ : True ∧ o = out' ∧ f = off' := by simpa using run
  have := put_did h one
  rw [word64] at this
  exact this.as (by simp [fields])

/-- A name in 16 bytes. -/
def label (title : List UInt8) : List UInt8 := title ++ List.replicate (16-title.length) 0

theorem label_length {title : List UInt8} (short : title.length ≤ 16) : (label title).length = 16 := by simp [label]; omega

theorem label_did {s : Str} {a : Array Std.U8 16#usize} (run : bald_macho_types.to_name16 s = ok a) (short : s.val.length ≤ 16) :
    octets (Array.to_slice a).val = label (octets s.val) := by
  obtain ⟨b,is,n,_,_,whole,bytes⟩ := MachoSegmentWords.name_exact s
  rw [is] at run
  obtain rfl := got run
  rw [bytes,whole short,List.take_length]
  simp [label]

/-- The bytes of a Rust string. -/
def text (s : String) : List UInt8 := s.toByteArray.data.toList

theorem deref_bytes {s : String} {b : Str} (h : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok b) : octets b.val = text s :=
  string_bytes h

/-- A section as its record has it: without the private tail, and without an offset if the file has no bytes for it. -/
def rowOf (s : bald_macho_core.OutSec) : MachoLink.Loads.Row where
  «name» := label (text s.sectname)
  segment := label (text s.segname)
  address := s.addr.val
  size := s.extent.size.val-s.extent.private_tail.val
  offset := if s.zerofill then 0 else s.offset.val
  align := s.align_pow2.val
  flags := s.flags.val
  reserved1 := s.reserved1.val
  reserved2 := s.reserved2.val

/-- What a section owes for that. -/
structure Good (s : bald_macho_core.OutSec) : Prop where
  names : (text s.sectname).length ≤ 16 ∧ (text s.segname).length ≤ 16
  tail : s.extent.private_tail.val ≤ s.extent.size.val

theorem zeros_are (n : Std.Usize) : octets (Array.to_slice (Array.repeat n 0#u8)).val = List.replicate n.val 0 := by
  have : (Array.to_slice (Array.repeat n 0#u8)).val = List.replicate n.val 0#u8 := by simp [Array.to_slice,Array.repeat]
  rw [this,octets,List.map_replicate]; rfl

theorem section_did {z out off d} (h : On z out off d) {a : bald_macho_core.Arch} (w : wide a = true) {s : bald_macho_core.OutSec} (g : Good s) {out' off'}
    (run : put_section out off a s = ok (.Ok (),out',off')) : On z out' off' (d ++ (rowOf s).bytes) := by
  unfold put_section at run
  obtain ⟨x,x_,run⟩ := step run
  obtain ⟨la,la_,run⟩ := step run
  simp only [lift,bind_ok] at run
  obtain ⟨⟨o1,f1⟩,p1,run⟩ := step run
  obtain ⟨y,y_,run⟩ := step run
  obtain ⟨lb,lb_,run⟩ := step run
  obtain ⟨⟨o2,f2⟩,p2,run⟩ := step run
  have h2 := put_did (put_did h p1) p2
  have lx : x.val.length ≤ 16 := by have := congrArg List.length (deref_bytes x_); simp at this; rw [this]; exact g.names.1
  have ly : y.val.length ≤ 16 := by have := congrArg List.length (deref_bytes y_); simp at this; rw [this]; exact g.names.2
  rw [label_did la_ lx,label_did lb_ ly,deref_bytes x_,deref_bytes y_] at h2
  past run with p3 o3 f3
  have h3 := word_did h2 w p3
  obtain ⟨v,sub,wsub,v_⟩ := Straight.minus64 s.extent.size s.extent.private_tail g.tail
  have shown : bald_macho_core.SectionExtent.visible s.extent = ok v := by simp only [bald_macho_core.SectionExtent.visible,sub,wsub,lift]
  simp only [shown,bind_ok] at run
  past run with p4 o4 f4
  have h4 := word_did h3 w p4
  obtain ⟨n,n_,run⟩ := step run
  have n_ : n.val = if s.zerofill then 0 else s.offset.val := by
    revert n_; split
    · intro e; rw [← got e]; rfl
    · intro e; rw [← got e]
  obtain ⟨⟨o5,f5⟩,p5,run⟩ := step run
  obtain ⟨⟨o6,f6⟩,p6,run⟩ := step run
  obtain ⟨⟨o7,f7⟩,p7,run⟩ := step run
  obtain ⟨⟨o8,f8⟩,p8,run⟩ := step run
  obtain ⟨⟨o9,f9⟩,p9,run⟩ := step run
  obtain ⟨⟨o10,f10⟩,p10,run⟩ := step run
  rw [is_wide,w] at run
  simp only [bind_ok,ite_true] at run
  obtain ⟨⟨o11,f11⟩,p11,run⟩ := step run
  obtain ⟨-,rfl,rfl⟩ : True ∧ o11 = out' ∧ f11 = off' := by simpa using run
  have last := put_did (put_did (put_did (put_did (put_did (put_did (put_did h4 p5) p6) p7) p8) p9) p10) p11
  rw [word32,word32,word32,word32,word32,zeros_are,zeros_are,n_,v_] at last
  refine last.as ?_
  simp [MachoLink.Loads.Row.bytes,rowOf,fields,le]

/-- The numbers of a segment. -/
def segmentOf (title : List UInt8) (address size offset stored : Std.U64) (maximum initial : Std.I32) (flags : Std.U32) : MachoLink.Loads.Segment where
  title := label title
  address := address.val
  size := size.val
  offset := offset.val
  stored := stored.val
  maximum := maximum.bv.toNat
  protection := initial.bv.toNat
  flags := flags.val

theorem head_did {z out off d} (h : On z out off d) {a : bald_macho_core.Arch} (w : wide a = true) {s : bald_macho_types.SegmentCommand64} {out' off'}
    (few : 72+80*s.nsects.val < 2^32) (run : put_segment out off a s = ok (.Ok (),out',off')) :
    On z out' off' (d ++ (fields [(4,0x19),(4,72+80*s.nsects.val)] ++ octets (Array.to_slice s.segname).val ++ fields [(8,s.vmaddr.val),(8,s.vmsize.val),
      (8,s.fileoff.val),(8,s.filesize.val),(4,s.maxprot.bv.toNat),(4,s.initprot.bv.toNat),(4,s.nsects.val),(4,s.flags.val)])) := by
  unfold put_segment at run
  rw [is_wide,w] at run
  simp only [bind_ok,ite_true,lift] at run
  obtain ⟨⟨o1,f1⟩,p1,run⟩ := step run
  obtain ⟨n,size,n_⟩ := MachoSegmentCommand.size_exact a s.nsects few
  rw [MachoSegmentCommand.size,w] at n_
  have n_ : n.val = 72+80*s.nsects.val := n_
  simp only [size,bind_ok] at run
  obtain ⟨⟨o2,f2⟩,p2,run⟩ := step run
  obtain ⟨⟨o3,f3⟩,p3,run⟩ := step run
  have h3 := put_did (put_did (put_did h p1) p2) p3
  past run with p4 o4 f4
  past run with p5 o5 f5
  past run with p6 o6 f6
  past run with p7 o7 f7
  have h7 := word_did (word_did (word_did (word_did h3 w p4) w p5) w p6) w p7
  obtain ⟨⟨o8,f8⟩,p8,run⟩ := step run
  obtain ⟨⟨o9,f9⟩,p9,run⟩ := step run
  obtain ⟨⟨o10,f10⟩,p10,run⟩ := step run
  obtain ⟨⟨o11,f11⟩,p11,run⟩ := step run
  obtain ⟨-,rfl,rfl⟩ : True ∧ o11 = out' ∧ f11 = off' := by simpa using run
  have last := put_did (put_did (put_did (put_did h7 p8) p9) p10) p11
  have code : bald_macho_types.LC_SEGMENT_64.val = 0x19 := by simp [bald_macho_types.LC_SEGMENT_64]
  rw [word32,word32,word32,word32,MachoSegmentCommand.wordI,MachoSegmentCommand.wordI,code,n_] at last
  refine last.as ?_
  simp [fields]

/-- The sections that a segment lists, by their places among all of them. -/
def listed (all : List bald_macho_core.OutSec) (members : List Std.U32) : List bald_macho_core.OutSec := members.filterMap fun k => all[k.val]?

theorem sections_did {z} {sections : Slice bald_macho_core.OutSec} {a : bald_macho_core.Arch} (w : wide a = true) {members : Slice Std.U32}
    (g : ∀ s ∈ sections.val, Good s) {out off d} (h : On z out off d) {out' off'}
    (run : put_segment_with_sects_loop out off sections a members 0#usize = ok (.Ok (),out',off')) :
    On z out' off' (d ++ (listed sections.val members.val).flatMap fun s => (rowOf s).bytes) ∧ (listed sections.val members.val).length = members.val.length := by
  unfold put_segment_with_sects_loop at run
  have top : members.val.length ≤ Std.Usize.max := members.property
  let so (n : Nat) := listed sections.val (members.val.take n)
  let post (r : core.result.Result Unit Refused × Slice Std.U8 × Std.Usize) : Prop := r.1 = .Ok () →
    On z r.2.1 r.2.2 (d ++ (so members.val.length).flatMap fun s => (rowOf s).bytes) ∧ (so members.val.length).length = members.val.length
  suffices last : post (.Ok (),out',off') by simpa [so] using last rfl
  refine rounds (post := post) (left := fun x : Slice Std.U8 × Std.Usize × Std.Usize => members.val.length - x.2.2.val)
    (keeps := fun x => x.2.2.val ≤ members.val.length ∧ On z x.1 x.2.1 (d ++ (so x.2.2.val).flatMap fun s => (rowOf s).bytes) ∧ (so x.2.2.val).length = x.2.2.val)
    ?_ ?_ (out,off,0#usize) (.Ok (),out',off') ⟨by simp,by simpa [so,listed] using h,by simp [so,listed]⟩ run
  · rintro ⟨o,f,i⟩ ⟨o',f',i'⟩ ⟨most,k,count⟩ body
    dsimp only at *
    unfold put_segment_with_sects_loop.body at body
    dsimp only at body
    split at body
    · rename_i less
      have less : i.val < members.val.length := by simpa using less
      obtain ⟨m,get,m_⟩ := Straight.result (Slice.index_usize_spec members i less)
      have m_ : m = members.val[i.val] := m_
      have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_macho_core.OutSec) sections (UScalar.cast .Usize m) =
          ok (sections.val[m.val]?) := by simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]
      simp only [get,bind_ok,bald_macho_ids.OutputSectionId.index,look] at body
      cases found : sections.val[m.val]? with
      | none =>
        simp only [found,core.option.Option.ok_or,bind_ok,stops,fails] at body
        simp at body
      | some s =>
        simp only [found,core.option.Option.ok_or,bind_ok,goes] at body
        past body with p1 o1 f1
        obtain ⟨j,add,wadd,j_⟩ := Straight.plusSize i 1#usize (by change i.val+1 ≤ _; omega)
        have j_ : j.val = i.val+1 := j_
        simp only [lift,add,wadd,bind_ok] at body
        obtain ⟨rfl,rfl,rfl⟩ : o1 = o' ∧ f1 = f' ∧ j = i' := by simpa using body
        have next : so (i.val+1) = so i.val ++ [s] := by
          simp only [so,listed,List.take_succ_eq_append_getElem less,List.filterMap_append,← m_]
          simp [found]
        refine ⟨⟨by omega,?_,by rw [j_,next]; simp [count]⟩,by omega⟩
        rw [j_,next]
        exact (section_did k w (g s (List.mem_of_getElem? found)) p1).as (by simp)
    · simp at body
  · rintro ⟨o,f,i⟩ ⟨r,o',f'⟩ ⟨most,k,count⟩ body ok
    dsimp only at *
    subst ok
    unfold put_segment_with_sects_loop.body at body
    dsimp only at body
    split at body
    · exfalso
      obtain ⟨m,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨r,_,body⟩ := step body
      cases r with
      | Err e => simp only [bind_ok,stops,fails] at body; simp at body
      | Ok s =>
        simp only [bind_ok,goes] at body
        obtain ⟨⟨⟨⟨⟩⟩ | e,_,_⟩,_,body⟩ := step body
        · simp only [bind_ok,goes,uncurry] at body
          first
          | (simp [lift] at body; done)
          | (obtain ⟨_,_,body⟩ := step body; simp at body)
        · simp only [bind_ok,stops,fails,uncurry] at body; simp at body
    · rename_i more
      have more : ¬ i.val < members.val.length := by simpa using more
      obtain ⟨rfl,rfl⟩ : o = o' ∧ f = f' := by simpa using body
      have : i.val = members.val.length := by omega
      rw [this] at k count
      exact ⟨k,count⟩

/-- **A segment with its sections.** The bytes are those of `Load.segment`. -/
theorem segment_did {z} {sections : Slice bald_macho_core.OutSec} {a : bald_macho_core.Arch} (w : wide a = true) (g : ∀ s ∈ sections.val, Good s)
    {s : SegmentInputs} (short : s.name.val.length ≤ 16) {out off d} (h : On z out off d) {out' off'}
    (run : put_segment_with_sects out off sections a s = ok (.Ok (),out',off')) :
    let rows := listed sections.val s.members.val
    On z out' off' (d ++ (Load.segment (segmentOf (octets s.name.val) s.vmaddr s.vmsize s.fileoff s.filesize s.maxprot s.initprot s.flags) (rows.map rowOf)).bytes) ∧
      rows.length = s.members.val.length ∧ 72+80*rows.length < 2^32 := by
  unfold put_segment_with_sects at run
  have len : (Slice.len s.members).val = s.members.val.length := by simp
  have most : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 4294967295 := by simp [core.num.U32.MAX]; rfl
  obtain ⟨p,sub,wsub,p_⟩ := Straight.minusSize (UScalar.cast .Usize core.num.U32.MAX) 72#usize (by rw [most]; decide)
  have p_ : p.val = 4294967223 := by rw [p_,most]; rfl
  obtain ⟨q,div,q_⟩ := Straight.result (Std.Usize.div_spec p (y := 80#usize) (by decide))
  have q_ : q.val = p.val/80 := q_
  simp only [lift,sub,wsub,div,bind_ok] at run
  split at run
  · simp at run
  rename_i few
  have few : s.members.val.length ≤ q.val := by rw [← len]; exact Nat.le_of_not_lt few
  have few : 72+80*s.members.val.length < 2^32 := by omega
  have cast_ : (UScalar.cast .U32 (Slice.len s.members) : Std.U32).val = s.members.val.length := by
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt (by change _ < 2^32; omega)
  obtain ⟨x,mul,wmul,x_⟩ := Straight.times32 80#u32 (UScalar.cast .U32 (Slice.len s.members)) (by rw [cast_]; change 80*_ ≤ _; scalar_tac)
  have x_ : x.val = 80*s.members.val.length := by rw [x_,cast_]; rfl
  obtain ⟨y,add,wadd,y_⟩ := Straight.plus32 72#u32 x (by rw [x_]; change 72+_ ≤ _; scalar_tac)
  obtain ⟨la,la_,_⟩ := MachoSegmentWords.name_exact s.name
  simp only [mul,wmul,add,wadd,la_,bind_ok] at run
  past run with p1 o1 f1
  have h1 := head_did h w (by dsimp only; rw [cast_]; exact few) p1
  dsimp only at h1
  rw [cast_,label_did la_ short] at h1
  obtain ⟨last,count⟩ := sections_did w g h1 run
  refine ⟨last.as ?_,count,by rw [count]; exact few⟩
  simp [Load.bytes,segmentOf,count,List.flatMap_map]

/-- Without options for it, a segment keeps its own protection. -/
theorem protections_none {header : CommandHeader} (none_ : header.options.segment_protections.val = []) (title : Str) (default : Std.I32 × Std.I32) :
    protections header title default = ok default := by
  unfold protections
  refine (Straight.pass (x := (⟨header.options.segment_protections,0⟩ : core.slice.iter.Iter (String × Std.I32 × Std.I32))) rfl _).trans ?_
  unfold protections_loop
  apply LoopRounds.last
  unfold protections_loop.body
  rw [LoopRounds.noItem _ _ (by simpa using none_)]
  cases default
  simp

/-- The segments that hold data, as their commands say. -/
def dataOf (all : List bald_macho_core.OutSec) (s : bald_macho_core.SegOut) : MachoLink.Loads.Segment × List MachoLink.Loads.Row :=
  (segmentOf (text s.name) s.vmaddr s.vmsize s.fileoff s.filesize s.maxprot s.initprot s.flags,(listed all s.members.val).map rowOf)

theorem data_did {z} {sections : Slice bald_macho_core.OutSec} {a : bald_macho_core.Arch} (w : wide a = true) (g : ∀ s ∈ sections.val, Good s)
    {segments : Slice bald_macho_core.SegOut} (short : ∀ s ∈ segments.val, (text s.name).length ≤ 16) {out off d} (h : On z out off d) {out' off'}
    (run : write_data_segments out off a segments sections = ok (.Ok (),out',off')) :
    On z out' off' (d ++ (segments.val.map (dataOf sections.val)).flatMap fun s => (Load.segment s.1 s.2).bytes) := by
  unfold write_data_segments at run
  have run := (Straight.pass (x := (⟨segments,0⟩ : core.slice.iter.Iter bald_macho_core.SegOut)) rfl _).symm.trans run
  unfold write_data_segments_loop at run
  rw [List.flatMap_map]
  refine each (l := segments.val) (it := fun n => (⟨segments,n⟩ : core.slice.iter.Iter bald_macho_core.SegOut))
    (good := fun (r : core.result.Result Unit Refused × Slice Std.U8 × Std.Usize) o f => r = (.Ok (),o,f)) ?_ ?_ ?_ ?_ h run rfl
  · rintro n x o f e ⟨i,o',f'⟩ here k body
    obtain ⟨next,_,_⟩ := LoopRounds.item segments n x _ (by rw [List.drop_eq_getElem?_toList_append,here]; rfl)
    dsimp only at body
    unfold write_data_segments_loop.body at body
    simp only [next,bind_ok,uncurry] at body
    obtain ⟨t,t_,body⟩ := step body
    past body with p1 o1 f1
    obtain ⟨rfl,rfl,rfl⟩ : (⟨segments,n+1⟩ : core.slice.iter.Iter bald_macho_core.SegOut) = i ∧ o1 = o' ∧ f1 = f' := by simpa using body
    have title := deref_bytes t_
    have := (segment_did w g (by have := congrArg List.length title; simp at this; dsimp only; rw [this]; exact short x (List.mem_of_getElem? here)) k p1).1
    exact ⟨rfl,this.as (by dsimp only; rw [title]; simp [dataOf,alloc.vec.Vec.deref])⟩
  · rintro n x o f r o' f' here body rfl
    obtain ⟨next,_,_⟩ := LoopRounds.item segments n x _ (by rw [List.drop_eq_getElem?_toList_append,here]; rfl)
    dsimp only at body
    unfold write_data_segments_loop.body at body
    simp only [next,bind_ok,uncurry] at body
    obtain ⟨t,t_,body⟩ := step body
    obtain ⟨⟨⟨⟨⟩⟩ | e,_,_⟩,_,body⟩ := step body
    · simp [goes] at body
    · simp only [stops,fails,uncurry,bind_ok] at body; simp at body
  · intro o f y body
    dsimp only at body
    unfold write_data_segments_loop.body at body
    rw [LoopRounds.noItem _ _ (by simp)] at body
    simp at body
  · rintro o f r o' f' body rfl
    dsimp only at body
    unfold write_data_segments_loop.body at body
    rw [LoopRounds.noItem _ _ (by simp)] at body
    obtain ⟨rfl,rfl⟩ : o = o' ∧ f = f' := by simpa using body
    exact ⟨rfl,rfl⟩

/-- Whether an image is a program. -/
def isProgram (m : bald_macho_core.OutputMode) : Bool := m matches .StaticExecutable | .DynamicExecutable

/-- The unmapped pages at the start of a program. -/
def pageZero (header : CommandHeader) : List (MachoLink.Loads.Segment × List MachoLink.Loads.Row) :=
  let size : Std.U64 := (header.options.pagezero_size).getD 4294967296#u64
  if isProgram header.mode && size.val != 0 then [(segmentOf "__PAGEZERO".toByteArray.data.toList 0#u64 size 0#u64 0#u64 0#i32 0#i32 0#u32,[])] else []

theorem name_of (s : String) (h) : octets (toStr s h).val = text s := by
  simp only [toStr,text,Slice.from_val,octets,List.map_map,ByteArray.toList_eq_data]
  conv => rhs; rw [← List.map_id s.toByteArray.data.toList]
  exact List.map_congr_left fun c _ => rfl

theorem name_short (s : String) (h) (short : (text s).length ≤ 16 := by decide) : (toStr s h).val.length ≤ 16 := by
  have := congrArg List.length (name_of s h)
  simp only [octets,List.length_map] at this
  omega

theorem page_zero_did {z} {header : CommandHeader} (w : wide header.arch = true) (none_ : header.options.segment_protections.val = []) {out off d} (h : On z out off d)
    {out' off'} (run : write_page_zero out off header = ok (.Ok (),out',off')) :
    On z out' off' (d ++ (pageZero header).flatMap fun s => (Load.segment s.1 s.2).bytes) := by
  unfold write_page_zero at run
  obtain ⟨size,size_,run⟩ := step run
  obtain ⟨b,b_,run⟩ := step run
  have b_ : b = !isProgram header.mode := by
    revert b_; cases header.mode <;> intro e <;> exact (got e).symm
  unfold pageZero
  cases p : isProgram header.mode with
  | false =>
    rw [p] at b_
    subst b_
    obtain ⟨rfl,rfl⟩ : out = out' ∧ off = off' := by simpa using run
    simpa using h
  | true =>
    rw [p] at b_
    subst b_
    have size_ : size = (header.options.pagezero_size).getD 4294967296#u64 := by
      unfold bald_macho_core.HeaderOptions.base_for at size_
      have : bald_macho_core.OutputMode.is_dylib_like header.mode = ok false := by revert p; cases header.mode <;> simp [isProgram] <;> rfl
      rw [this] at size_
      simp only [bind_ok,Bool.false_eq_true,ite_false,core.option.Option.unwrap_or_else] at size_
      revert size_
      cases header.options.pagezero_size with
      | some x => intro e; exact (got e).symm
      | none =>
        intro e
        have : bald_macho_core.Arch.pagezero_size header.arch = ok 4294967296#u64 := by
          unfold bald_macho_core.Arch.pagezero_size
          rw [is_wide,w]
          simp [bald_macho_core.PAGEZERO_SIZE]
        exact got (e.symm.trans this)
    simp only [Bool.not_true,Bool.false_eq_true,ite_false] at run
    dsimp only
    rw [← size_]
    split at run
    · rename_i zero
      obtain ⟨rfl,rfl⟩ : out = out' ∧ off = off' := by simpa using run
      simpa [zero] using h
    · rename_i some_
      have some_ : size.val ≠ 0 := fun e => some_ (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [protections_none none_] at run
      simp only [bind_ok,uncurry] at run
      obtain ⟨la,la_,run⟩ := step run
      have := head_did h w (by simp) run
      rw [label_did la_ (name_short _ _),name_of] at this
      refine this.as ?_
      simp [some_,Load.bytes,segmentOf,text]

/-- **All segments**, in the order of their addresses. -/
def segmentsOf (header : CommandHeader) (s : CommandSegments) (all : List bald_macho_core.OutSec) (text_out : List Std.U32) :
    List (MachoLink.Loads.Segment × List MachoLink.Loads.Row) :=
  pageZero header ++ [(segmentOf "__TEXT".toByteArray.data.toList s.base s.text_vmsize 0#u64 s.text_filesize 5#i32 5#i32 0#u32,(listed all text_out).map rowOf)] ++
    s.data_segs.val.map (dataOf all) ++
    [(segmentOf "__LINKEDIT".toByteArray.data.toList s.linkedit_vmaddr (core.cmp.impls.OrdU64.max s.linkedit_vmsize s.page) s.linkedit_fileoff s.linkedit_size
      1#i32 1#i32 0#u32,[])]

theorem segments_did {z} {header : CommandHeader} {s : CommandSegments} {sections : Slice bald_macho_core.OutSec} {text_out : Slice Std.U32}
    (w : wide header.arch = true) (none_ : header.options.segment_protections.val = []) (g : ∀ s ∈ sections.val, Good s)
    (short : ∀ t ∈ s.data_segs.val, (text t.name).length ≤ 16) {out off d} (h : On z out off d) {out' off'}
    (run : write_segment_commands out off header s sections text_out = ok (.Ok (),out',off')) :
    On z out' off' (d ++ (segmentsOf header s sections.val text_out.val).flatMap fun s => (Load.segment s.1 s.2).bytes) := by
  unfold write_segment_commands at run
  past run with p1 o1 f1
  have h1 := page_zero_did w none_ h p1
  simp only [lift,bind_ok,protections_none none_,uncurry] at run
  past run with p2 o2 f2
  have h2 := (segment_did w g (by dsimp only; exact name_short _ _) h1 p2).1
  past run with p3 o3 f3
  have h3 := data_did w g (segments := alloc.vec.Vec.deref s.data_segs) (by simpa [alloc.vec.Vec.deref] using short) h2 p3
  obtain ⟨la,la_,run⟩ := step run
  have h4 := head_did h3 w (by simp) run
  rw [label_did la_ (name_short _ _),name_of] at h4
  dsimp only at h4
  rw [name_of] at h4
  refine h4.as ?_
  have rw_ : bald_macho_types.VM_PROT_READ ||| bald_macho_types.VM_PROT_EXECUTE = 5#i32 := by
    simp [bald_macho_types.VM_PROT_READ,bald_macho_types.VM_PROT_EXECUTE]; decide
  rw [rw_]
  simp [segmentsOf,Load.bytes,segmentOf,text,alloc.vec.Vec.deref,bald_macho_types.VM_PROT_READ]

#print axioms section_did
#print axioms page_zero_did
#print axioms segments_did

end MachoCommandSegments
