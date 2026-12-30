import RunForward
import MachoThunkRoutes

/-! Two atoms of 16 bytes, each with two calls of a symbol that is out of reach. The first call writes a thunk, which all four use. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_thunks RunForward
namespace MachoThunkExample
open MachoThunkPlaces MachoThunkRoutes

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨slice l h⟩

def section_ : bald_macho_input.MachoSection := ⟨slice [],slice [],0#u64,0x10#u64,0#u32,2#u32,0#u64,0#u32,0#u32,vec [],none⟩
def object : bald_macho_input.MachoObject := {
  copy_hashes := none, «name» := "a.o", data := slice [], cputype := 0x100000c#i32, cpusubtype := 0#i32, flags := 0#u32, layout_order := 0#u32, platform := 1#u8
  minimum_os := 0#u32, has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none, sections := vec [section_,section_]
  symbols := vec [], references := (), has_indirect_symbols := false, sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice []
  linker_options := vec [], optimization_hints := vec [], data_in_code := (0#u32,0#u32), sym_sect := vec [], strtab_off := 0#usize, strtab_len := 0#usize }

def a : bald_macho_ids.AtomId := ⟨0#u32,0#u32⟩
def b : bald_macho_ids.AtomId := ⟨0#u32,1#u32⟩
def out : bald_macho_ids.OutputSectionId := 0#u32
def calls : alloc.vec.Vec Site := vec [⟨0#u32,0#u64,.Name 5#u32⟩,⟨1#u32,4#u64,.Name 5#u32⟩]
def objects := slice [object]

/-- The thunk is at 16, right after the first atom. -/
def thunks : BranchThunks := ⟨⟨[((b,1#u32),⟨out,0x10#u64,false⟩),((b,0#u32),⟨out,0x10#u64,false⟩),((a,1#u32),⟨out,0x10#u64,false⟩),((a,0#u32),⟨out,0x10#u64,true⟩)]⟩,⟨[b,a]⟩,⟨[]⟩⟩
def islands : alloc.vec.Vec (Std.U64 × Std.U64) := vec [(0x10#u64,12#u64)]

theorem level {n : Nat} {h} (four : n % 4 = 0) : U64.checked_next_multiple_of (num .U64 n h) 4#u64 = some (num .U64 n h) := by
  have is : UScalar.roundUp n 4 = n := by unfold UScalar.roundUp; omega
  have four : (4#u64 : Std.U64).val = 4 := rfl
  unfold U64.checked_next_multiple_of UScalar.checked_next_multiple_of
  simp only [four,UScalar.ofNatCore_val_eq,is]
  simp
  exact h
/-- A map with one entry has no other order. -/
theorem alone {α : Type} {x : α} : (core.slice.Slice.ties [x]).val = [x] := List.perm_singleton.mp (core.slice.Slice.ties [x]).property
theorem mul {n m : Nat} {hn hm} (h : n * m ≤ 18446744073709551615) : (num .U64 n hn * num .U64 m hm : Result Std.U64) = ok (num .U64 (n * m) (Nat.lt_succ_of_le h)) := by
  obtain ⟨z,run,-,is⟩ := Straight.times64 (num .U64 n hn) (num .U64 m hm) (by rw [UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,Std.U64.max_eq]; exact h)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq]))

theorem placed : place_islands ⟨⟨[]⟩,⟨[]⟩,⟨[]⟩⟩ (vec [(0#u64,a,calls),(0x10#u64,b,calls)]) objects (out,4#u64) false = ok (.Ok (islands,12#u64),thunks) := by
  set_option maxRecDepth 100000 in
  forward [level,mul,alone,THUNK_SIZE,std.collections.hash.map.Entry.entries,calls,objects,object,section_,vec,slice,islands,thunks,a,b,out]

/-- The section is at 0x1000 in memory, and at 4 in the file. -/
def section' : Out := ⟨"","",0#u32,2#u32,⟨0x2c#u64,0#u64⟩,0x1000#u64,4#u32,false,0#u32,0#u32,vec []⟩
def image : Islands := ⟨slice (List.replicate 48 0#u8),48#usize,()⟩
def target : Std.U64 := 0x10001000#u64

theorem coded : ∃ bytes, bald_macho_thunks.code 0x1010#u64 target = ok (.Ok bytes) := by
  obtain ⟨r,made,held⟩ := MachoThunk.thunk 0x1010#u64 target
  have words : ∃ ws, MachoThunk.words (0x1010#u64 : Std.U64).val target.val = .ok ws := ⟨_,by rfl⟩
  obtain ⟨ws,words⟩ := words
  rw [words] at held
  cases r with
  | Err e => obtain ⟨_,no,_⟩ := held; cases no
  | Ok bytes => exact ⟨bytes,by unfold bald_macho_thunks.code; rw [made,bind_ok]⟩

theorem written : ∃ image', write ⟨image⟩ 20#usize 0x1010#u64 target = ok (.Ok (),image') := by
  obtain ⟨bytes,coded⟩ := coded
  set_option maxRecDepth 100000 in
  forward [coded,image,slice,THUNK_SIZE]

/-- The target is more than 128 MiB away. -/
theorem far {place : Std.U64} (near : place.val < 0x2000) : direct place target = ok false := by
  obtain ⟨b,run,is⟩ := MachoThunk.direct_iff place target 0x14000000 (by decide)
  cases b with
  | false => exact run
  | true =>
    obtain ⟨v,h⟩ := is.mp rfl
    have := MachoWords.branch_only h
    have : target.val = 0x10001000 := rfl
    omega

/-- Where the branches are once the second atom has moved by 12. -/
def place : Key → Std.U64 := fun k => if k.1 = a then if k.2 = 0#u32 then 0x1000#u64 else 0x1004#u64 else if k.2 = 0#u32 then 0x101c#u64 else 0x1020#u64

theorem routed : route image (slice [section']) thunks (a,0#usize) (place (a,0#u32)) target = ok (.Ok 0x1010#u64) ∧
    route image (slice [section']) thunks (a,1#usize) (place (a,1#u32)) target = ok (.Ok 0x1010#u64) ∧
    route image (slice [section']) thunks (b,0#usize) (place (b,0#u32)) target = ok (.Ok 0x1010#u64) ∧
    route image (slice [section']) thunks (b,1#usize) (place (b,1#u32)) target = ok (.Ok 0x1010#u64) := by
  obtain ⟨_,written⟩ := written
  refine ⟨?_,?_,?_,?_⟩ <;>
  · set_option maxRecDepth 100000 in
    forward [slice,section',thunks,vec,place,a,b,out,written,far]

def parts : List Part := [(0#u64,a,calls),(0x10#u64,b,calls)]
theorem sites_ : calls.val = [⟨0#u32,0#u64,.Name 5#u32⟩,⟨1#u32,4#u64,.Name 5#u32⟩] := Slice.from_val _ _
theorem all_ : all parts = [((a,0#u32),.Name 5#u32),((a,1#u32),.Name 5#u32),((b,0#u32),.Name 5#u32),((b,1#u32),.Name 5#u32)] := by
  simp [all,parts,sites_,key]
theorem ends_ : ∀ q ∈ parts, endOf objects q = q.1.val + 16 := by
  intro q mem
  have at_ : objects.val = [object] := Slice.from_val _ _
  have own : object.sections.val = [section_,section_] := Slice.from_val _ _
  have : sizeOf objects q.2.1 = 16 := by
    simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> · simp only [MachoThunkPlaces.sizeOf,a,b,at_]; simp [own,section_]
  rw [endOf,this]

theorem fits : Fits objects 4#u64 parts := by
  have both := ends_
  simp only [parts,List.forall_mem_cons] at both
  refine ⟨?_,?_,?_,?_⟩
  · simp only [parts,List.pairwise_cons,List.forall_mem_cons]
    simp [both.1,both.2.1]
  · intro q mem; rw [ends_ q mem]
    simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> decide
  · simp [parts,sites_]
  · rw [all_]; simp [a,b]

theorem shifted : island_shift islands.slice 0x10#u64 = ok 12#u64 := by
  set_option maxRecDepth 100000 in
  forward [islands,vec,slice]

/-- The first call goes to the thunk, and the file has it there. The second atom, which was at 16, is beside the thunk after it moved. -/
theorem arrived : (∃ (file : ByteArray) (code : List UInt8), MachoLink.Bald.ThunkCode 0x1010 0x10001000 code ∧ MachoLink.Tables.Holds file 20 code) ∧
    ∃ z, island_shift islands.slice 0x10#u64 = ok z ∧ 16 + 12 ≤ 16 + z.val := by
  have island : islands.val = [(0x10#u64,12#u64)] := Slice.from_val _ _
  obtain ⟨served,-,laid,-,-⟩ := islands_are fits (vec parts (by simp [parts]; scalar_tac)) (Slice.from_val _ _) _ placed _ _ rfl
  have outs : (slice [section']).val = [section'] := Slice.from_val _ _
  have offsets : ∀ k s, look thunks.sites k = some s → s.out_sec = out ∧ s.offset = 0x10#u64 := by
    intro k s h
    have := look_mem h
    simp only [thunks,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at this
    rcases this with ⟨-,rfl⟩ | ⟨-,rfl⟩ | ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> exact ⟨rfl,rfl⟩
  have small (k : Key) : ∀ s sec, look thunks.sites k = some s → (slice [section']).val[s.out_sec.val]? = some sec →
      sec.addr.val + s.offset.val < 2^63 ∧ s.offset.val < 2^62 := by
    intro s sec h at_
    obtain ⟨o,p⟩ := offsets k s h
    rw [o,outs] at at_
    cases at_
    rw [p]; decide
  obtain ⟨r1,r2,r3,r4⟩ := routed
  have s1 := route_is (i := 0#u32) (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)) (small _) _ r1 _ rfl
  have s2 := route_is (i := 1#u32) (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)) (small _) _ r2 _ rfl
  have s3 := route_is (i := 0#u32) (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)) (small _) _ r3 _ rfl
  have s4 := route_is (i := 1#u32) (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)) (small _) _ r4 _ rfl
  obtain ⟨⟨r,image'⟩,written,good⟩ : ∃ r, write ⟨image⟩ 20#usize 0x1010#u64 target = ok r ∧ r.1 = .Ok () := by
    obtain ⟨i,h⟩ := written
    exact ⟨_,h,rfl⟩
  have sent : ∀ x ∈ all parts, Sent image (slice [section']).val thunks x.1 (place x.1) target 0x1010#u64 := by
    rw [all_]
    simp only [List.forall_mem_cons]
    exact ⟨s1,s2,s3,s4,nofun⟩
  let file : ByteArray := ⟨(MachoBytes.raw image'.bytes.ptr.val).toArray⟩
  have kept : Kept image (slice [section']).val thunks (all parts) (fun _ => target) file := by
    intro x _ s sec at_ _ sect v field r vv vf run _ i _ _
    obtain ⟨o,p⟩ := offsets _ s at_
    rw [o,outs] at sect
    cases sect
    rw [p] at vv vf
    obtain rfl : v = 0x1010#u64 := UScalar.eq_of_val_eq vv
    obtain rfl : field = 20#usize := UScalar.eq_of_val_eq vf
    rw [written] at run
    obtain rfl := ParseRun.same run
    simp [file]
  have mem : ((a,0#u32),Target.Name 5#u32) ∈ all parts := by rw [all_]; exact .head _
  refine ⟨?_,_,shifted,?_⟩
  rotate_left
  · have moves := shift_is laid.sorted 0x10#u64 _ shifted
    have beside := thunk_beside laid (p := 16) (n := 16) (fun q mem => by
      rw [ends_ q mem]
      simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl <;> decide) mem (slot := ⟨out,0x10#u64,true⟩) (by rfl) rfl
    rw [show (0x10#u64 : Std.U64).val = 16 from rfl] at moves beside
    rw [show (12#u64 : Std.U64).val = moved islands.val 16 from moves]
    omega
  rcases thunks_arrive (w := fun _ => 0x1010#u64) served sent (fun _ _ _ _ _ => rfl) kept (fun s sec h at_ => by
    obtain ⟨-,p⟩ := offsets _ s h
    rw [outs] at at_
    cases at_
    rw [p]; show 4 + 16 + 12 ≤ _; scalar_tac) mem with no | ⟨sec,s,code,h,at_,-,jumps,held⟩
  · exact absurd (congrArg UScalar.val no) (by decide)
  · obtain ⟨-,p⟩ := offsets _ s h
    rw [outs] at at_
    cases at_
    rw [p] at held
    refine ⟨file,code,jumps,held⟩

#print axioms arrived

end MachoThunkExample
