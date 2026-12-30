import SectionAppend
import OutputLookup

/-! GNU mode without a linker script stores each input at the end of the section that it joins. So every section holds its
inputs in the order of the link, packed as if no other section existed. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open OutputLookup
open AlignUp (Power)
namespace StoreInput
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Permissions and other flags -/

/-- SHF_WRITE, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS and SHF_X86_64_LARGE. -/
def spread : Std.U64 := 268436487#u64

/-- The flags that a section takes from its inputs. LLD mode adds the bits of the processor and the system. -/
def gain (lld : Bool) : Std.U64 := if lld then 4293919751#u64 else spread

/-- Everything but SHF_MERGE and SHF_STRINGS, which describe the contents. -/
def lasting (f : Std.U64) : BitVec 64 := f.bv &&& ~~~48#64

/-- What an input's flags leave of a section. -/
structure Flagged (lld : Bool) (old new : OutputSection) (flags : Std.U64) : Prop where
  flags : lasting new.flags = lasting old.flags ||| lasting (flags &&& gain lld)
  rest : new = {old with flags := new.flags, entsize := new.entsize, inputs := old.inputs ||| 1#u8}

private theorem shift (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : 1#u64 <<< k = ok ⟨1#64 <<< k.toNat⟩ := Straight.shl _ _ h

theorem flag_values : bald_elf_types.SHF_ALLOC = ok 2#u64 ∧ bald_elf_types.SHF_WRITE = ok 1#u64 ∧ bald_elf_types.SHF_EXECINSTR = ok 4#u64 ∧
    bald_elf_types.SHF_TLS = ok 1024#u64 ∧ bald_elf_types.SHF_MERGE = ok 16#u64 ∧ bald_elf_types.SHF_STRINGS = ok 32#u64 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold bald_elf_types.SHF_ALLOC; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_WRITE; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_EXECINSTR; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_TLS; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_MERGE; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_STRINGS; rw [shift _ (by decide)]; rfl

private theorem dropped (x : BitVec 64) (m : BitVec 64) (h : m &&& ~~~48#64 = 0#64) : (x ||| m) &&& ~~~48#64 = x &&& ~~~48#64 := by
  rw [BitVec.and_comm,BitVec.and_or_distrib_left,BitVec.and_comm _ m,h,BitVec.or_zero,BitVec.and_comm]

theorem branch {α : Type} {P : Result α → Prop} {c : Prop} [Decidable c] {x y : Result α} (yes : c → P x) (no : ¬c → P y) :
    P (if c then x else y) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- The bits for merged contents do not touch the others. -/
theorem elements_exact (o e size f es : Std.U64) : ∃ o' e', bald_layout_bin_types.flags.add_elements (o,e) size f es false false = ok (o',e') ∧
    lasting o' = lasting o := by
  obtain ⟨_,_,_,_,m,s⟩ := flag_values
  have both : (16#u64 ||| 32#u64 : Std.U64) = 48#u64 := by decide
  have clear : ∀ x : Std.U64, lasting (x &&& ~~~48#u64) = lasting x := fun x => by
    show (x.bv &&& ~~~48#64) &&& ~~~48#64 = x.bv &&& ~~~48#64
    rw [BitVec.and_assoc,BitVec.and_self]
  have more : ∀ x y : Std.U64, lasting (x ||| (y &&& 48#u64)) = lasting x := fun x y => dropped x.bv (y.bv &&& 48#64) (by
    rw [BitVec.and_assoc,show (48#64 &&& ~~~48#64) = 0#64 by decide,BitVec.and_zero])
  unfold bald_layout_bin_types.flags.add_elements
  simp only [m,s,both,lift,bind_ok,Bool.false_eq_true,↓reduceIte]
  have body : ∃ o' e', (do
      let differs : Bool ← if (o &&& 48#u64) != (f &&& 48#u64) then ok true else if (f &&& 16#u64) != 0#u64 then ok (e != es) else ok false
      let (o1,e1) ← if size = 0#u64 then ok (o &&& ~~~48#u64,0#u64) else ok (o,e)
      if size != 0#u64 then
        if differs then ok ((o1 ||| (f &&& 48#u64)) &&& ~~~48#u64,0#u64)
        else ok (o1 ||| (f &&& 48#u64),core.cmp.impls.OrdU64.max e1 es)
      else ok (o1 ||| (f &&& 48#u64),core.cmp.impls.OrdU64.max e1 es) : Result (Std.U64 × Std.U64)) = ok (o',e') ∧ lasting o' = lasting o := by
    obtain ⟨d,run⟩ : ∃ d : Bool, (if (o &&& 48#u64) != (f &&& 48#u64) then ok true else if (f &&& 16#u64) != 0#u64 then ok (e != es) else ok false :
        Result Bool) = ok d := by split; exact ⟨_,rfl⟩; split <;> exact ⟨_,rfl⟩
    by_cases z : size = 0#u64
    · refine ⟨_,_,by simp only [run,z,bind_ok,↓reduceIte,bne_self_eq_false,Bool.false_eq_true]; rfl,?_⟩
      rw [more,clear]
    · have nz : (size != 0#u64) = true := by simpa using z
      cases d
      · refine ⟨_,_,by simp only [run,z,nz,bind_ok,↓reduceIte,Bool.false_eq_true]; rfl,?_⟩
        rw [more]
      · refine ⟨_,_,by simp only [run,z,nz,bind_ok,↓reduceIte]; rfl,?_⟩
        rw [clear,more]
  refine branch (P := fun r => ∃ o' e', r = ok (o',e') ∧ lasting o' = lasting o) (fun _ => body) fun _ => ?_
  exact branch (P := fun r => ∃ o' e', r = ok (o',e') ∧ lasting o' = lasting o) (fun _ => body) fun _ => ⟨_,_,rfl,rfl⟩

theorem add_exact (lld : Bool) (old : OutputSection) (f es : Std.U64) :
    ∃ new, bald_layout_bin_types.flags.add old f es 62#u16 false lld = ok new ∧ Flagged lld old new f := by
  obtain ⟨a,w,x,t,_,_⟩ := flag_values
  have mask : ((2#u64 ||| 1#u64) ||| 4#u64) ||| 1024#u64 = 1031#u64 := by decide
  have machine : (62#u16 = bald_elf_types.EM_X86_64) := by simp only [global_simps]
  have ands : ∀ m : BitVec 64, (f.bv &&& m) &&& ~~~48#64 = ~~~48#64 &&& (f.bv &&& m) := fun m => BitVec.and_comm _ _
  cases lld with
  | false =>
    obtain ⟨o',e',run,same⟩ := elements_exact ((old.flags ||| (f &&& 1031#u64)) ||| (f &&& 268435456#u64)) old.entsize old.size f es
    refine ⟨{old with flags := o', entsize := e', inputs := old.inputs ||| 1#u8},?_,?_,rfl⟩
    · unfold bald_layout_bin_types.flags.add
      simp only [a,w,x,t,mask,lift,bind_ok,Bool.false_eq_true,↓reduceIte,machine,uncurry,
        bald_output_section_bits.HostedInputs.add_ordinary]
      refine (Straight.pass run _).trans ?_
      simp only [global_simps]
      rfl
    · rw [same]
      show ((old.flags.bv ||| (f.bv &&& 1031#64)) ||| (f.bv &&& 268435456#64)) &&& ~~~48#64 =
        (old.flags.bv &&& ~~~48#64) ||| ((f.bv &&& 268436487#64) &&& ~~~48#64)
      rw [BitVec.or_assoc,← BitVec.and_or_distrib_left,show (1031#64 ||| 268435456#64) = 268436487#64 by decide,
        BitVec.and_comm _ (~~~48#64),BitVec.and_or_distrib_left,BitVec.and_comm _ old.flags.bv,ands]
  | true =>
    have hidden : bald_layout_bin_types.flags.PRIVATE = 4293918720#u64 := by
      simp only [global_simps]
    obtain ⟨o',e',run,same⟩ := elements_exact (((old.flags ||| (f &&& 1031#u64)) ||| (f &&& 4293918720#u64)) ||| (f &&& 268435456#u64))
      old.entsize old.size f es
    refine ⟨{old with flags := o', entsize := e', inputs := old.inputs ||| 1#u8},?_,?_,rfl⟩
    · unfold bald_layout_bin_types.flags.add
      simp only [a,w,x,t,mask,lift,bind_ok,Bool.false_eq_true,↓reduceIte,machine,uncurry,hidden,
        bald_output_section_bits.HostedInputs.add_ordinary]
      refine (Straight.pass run _).trans ?_
      simp only [global_simps]
      rfl
    · rw [same]
      show (((old.flags.bv ||| (f.bv &&& 1031#64)) ||| (f.bv &&& 4293918720#64)) ||| (f.bv &&& 268435456#64)) &&& ~~~48#64 =
        (old.flags.bv &&& ~~~48#64) ||| ((f.bv &&& 4293919751#64) &&& ~~~48#64)
      rw [BitVec.or_assoc,← BitVec.and_or_distrib_left,BitVec.or_assoc,← BitVec.and_or_distrib_left,
        show (1031#64 ||| (4293918720#64 ||| 268435456#64)) = 4293919751#64 by decide,
        BitVec.and_comm _ (~~~48#64),BitVec.and_or_distrib_left,BitVec.and_comm _ old.flags.bv,ands]

/-! # One input -/

/-- An input section of a link without a linker script. -/
structure Item where
  called : Slice Std.U8
  flags : Std.U64
  /-- The flags that the lookup sees: for a run of sections, those of the first one. -/
  look : Std.U64
  kind : Std.U32
  /-- The type that the lookup sees. LLD mode gives `.ctors` the type of `.init_array`. -/
  seen : Std.U32
  entsize : Std.U64
  align : Std.U64
  room : Std.U64
  /-- The file and the section that the input comes from. The binners store the empty `.data` of two objects at the same place, and only this tells them apart. -/
  source : Nat × Nat
  power : Power align

def Item.stored (x : Item) : Stored := ⟨x.flags,x.kind,x.entsize,x.align,x.room⟩

def Item.item (x : Item) : RunPacking.Item := ⟨x.align.val,x.room.val⟩

/-- What the store of an input leaves of its section. -/
structure Took (lld : Bool) (old new : OutputSection) (x : Item) (offset : Std.U64) : Prop where
  called : new.name = old.name
  plain : new.script_command = old.script_command
  start : offset.val = RunPacking.up x.align.val old.size.val
  size : new.size.val = offset.val + x.room.val
  align : new.align.val = max old.align.val x.align.val
  kind : new.sh_type = if old.sh_type = 8#u32 then x.kind else old.sh_type
  flags : lasting new.flags = lasting old.flags ||| lasting (x.flags &&& gain lld)
  /-- The section notes that it has an input. -/
  noted : new.inputs = old.inputs ||| 1#u8

def Settles (lld : Bool) (old : OutputSection) (x : Item) (k : Result ((core.result.Result Std.U64 Misfit) × OutputSection)) : Prop :=
  ∃ r new, k = ok (r,new) ∧ ∀ offset, r = .Ok offset → Took lld old new x offset

/-- The end of both ways to store an input. -/
theorem settles {lld : Bool} {old mid : OutputSection} {x : Item} (h : Flagged lld old mid x.flags) : Settles lld old x (do
    let (r,output2) ← append mid x.kind x.align x.room
    let r1 ← core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleSharedStaticStrMisfit r Misfit.Size.constructor
    ok (r1,output2)) := by
  obtain ⟨flags,shape⟩ := h
  obtain ⟨r,new,second,value⟩ := SectionAppend.append_exact mid x.kind x.align x.room x.power
  rw [second]
  split at value
  · obtain ⟨offset,rfl,done_⟩ := value
    refine ⟨.Ok offset,new,by simp [core.result.Result.map_err],?_⟩
    rintro _ h; cases h
    have mid_ : mid.size = old.size ∧ mid.align = old.align ∧ mid.sh_type = old.sh_type ∧ mid.name = old.name ∧
      mid.script_command = old.script_command ∧ mid.inputs = old.inputs ||| 1#u8 := by rw [shape]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨by rw [done_.rest]; exact mid_.2.2.2.1,by rw [done_.rest]; exact mid_.2.2.2.2.1,by rw [done_.start,mid_.1],done_.size,
      by rw [done_.align,mid_.2.1],by rw [done_.kind,mid_.2.2.1],?_,by rw [done_.rest]; exact mid_.2.2.2.2.2⟩
    rw [show new.flags = mid.flags by rw [done_.rest]]
    exact flags
  · obtain ⟨e,rfl⟩ := value
    exact ⟨.Err (.Size e),new,by simp [core.result.Result.map_err,P.Insts.CoreOpsFunctionFnOnceTupleSharedStaticStrMisfit.call_once,
      Misfit.Size.constructor],fun _ h => by cases h⟩

theorem kinds_apart {a b m : Std.U64} (ne : a &&& m ≠ b &&& m) : ((a ^^^ b) &&& m != 0#u64) = true := by
  simp only [bne_iff_ne,ne_eq]
  intro zero
  refine ne ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
  have zero : (a.bv ^^^ b.bv) &&& m.bv = 0#64 := (UScalar.eq_equiv_bv_eq _ _).mp zero
  show a.bv &&& m.bv = b.bv &&& m.bv
  ext i h
  have := congrArg (·[i]) zero
  simp only [BitVec.getElem_and,BitVec.getElem_xor,BitVec.getElem_zero] at this ⊢
  revert this
  generalize a.bv[i] = p
  generalize b.bv[i] = q
  generalize m.bv[i] = r
  revert p q r
  decide

/-- Bald refuses to mix thread-local and other data, and a section of 2^64 bytes. -/
theorem store_exact (lld : Bool) (old : OutputSection) (x : Item) : ∃ r new, store old x.stored 62#u16 false lld = ok (r,new) ∧
    ∀ offset, r = .Ok offset → Took lld old new x offset := by
  obtain ⟨_,_,_,t,_,_⟩ := flag_values
  obtain ⟨mid,first,flagged⟩ := add_exact lld old x.flags x.entsize
  have rest := settles flagged
  unfold store
  simp only [t,lift,bind_ok]
  change Settles lld old x _
  refine branch (fun _ => ?_) fun _ => ?_
  · unfold bald_output_section_bits.HostedInputs.any
    simp only [lift,bind_ok]
    refine branch (fun _ => ⟨_,_,rfl,fun _ h => by cases h⟩) fun _ => ?_
    rw [show Item.stored x = ⟨x.flags,x.kind,x.entsize,x.align,x.room⟩ from rfl]
    simp only [first,bind_ok]; exact rest
  · rw [show Item.stored x = ⟨x.flags,x.kind,x.entsize,x.align,x.room⟩ from rfl]
    simp only [first,bind_ok]; exact rest

/-- A section that notes an input takes only inputs of its kind. -/
theorem store_kind {lld : Bool} {old new : OutputSection} {x : Item} {o : Std.U64} (run : store old x.stored 62#u16 false lld = ok (.Ok o,new))
    (some_ : bald_output_section_bits.HostedInputs.any old.inputs = ok true) : old.flags &&& 1024#u64 = x.flags &&& 1024#u64 := by
  obtain ⟨_,_,_,t,_,_⟩ := flag_values
  by_contra ne
  have apart : ((old.flags ^^^ x.flags) &&& 1024#u64 != 0#u64) = true := kinds_apart ne
  unfold store at run
  simp only [t,lift,bind_ok,Item.stored,apart,some_,↓reduceIte,ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at run

/-! # One section -/

/-- An input with its section and offset. -/
abbrev Place := Item × Nat × Nat

/-- What a section says of the inputs that it holds, in the order of the link. -/
structure Holds (kind : Item → Std.U32) (s : OutputSection) (mine : List Place) : Prop where
  /-- The inputs are packed as if the section were alone. -/
  packed : (mine.map (·.2.2),s.size.val) = RunPacking.pack 0 (mine.map (·.1.item))
  align : s.align.val = (mine.map (·.1.align.val)).foldl max 1
  /-- The section stores no bytes only if none of its inputs does. -/
  empty : s.sh_type = 8#u32 → ∀ m ∈ mine, m.1.kind = 8#u32
  stored : mine ≠ [] → (∀ m ∈ mine, kind m.1 = 8#u32) → s.sh_type = 8#u32
  /-- It has the permissions that its inputs ask for. -/
  flags : s.flags.bv &&& spread.bv = (mine.map (·.1.flags.bv &&& spread.bv)).foldl (· ||| ·) 0#64

/-- The section that the lookup gives for an input: one that holds inputs, or a new one that has the input's flags and type. -/
structure Awaits (kind : Item → Std.U32) (s : OutputSection) (mine : List Place) (x : Item) : Prop where
  packed : (mine.map (·.2.2),s.size.val) = RunPacking.pack 0 (mine.map (·.1.item))
  align : s.align.val = (mine.map (·.1.align.val)).foldl max 1
  empty : s.sh_type = 8#u32 → ∀ m ∈ mine, m.1.kind = 8#u32
  stored : (∀ m ∈ mine, kind m.1 = 8#u32) → kind x = 8#u32 → s.sh_type = 8#u32
  flags : (s.flags.bv &&& spread.bv) ||| (x.flags.bv &&& spread.bv) =
    (mine.map (·.1.flags.bv &&& spread.bv)).foldl (· ||| ·) 0#64 ||| (x.flags.bv &&& spread.bv)

private theorem lasting_spread {a b : Std.U64} (h : lasting a = lasting b) : a.bv &&& spread.bv = b.bv &&& spread.bv := by
  have cut : ∀ x : BitVec 64, x &&& 268436487#64 = (x &&& ~~~48#64) &&& 268436487#64 := fun x => by
    rw [BitVec.and_assoc]; congr 1
  show a.bv &&& 268436487#64 = b.bv &&& 268436487#64
  rw [cut a.bv,cut b.bv]; exact congrArg (· &&& 268436487#64) h

theorem holds_step {kind : Item → Std.U32} {lld : Bool} {old new : OutputSection} {mine : List Place} {x : Item} {offset : Std.U64} (k : Nat)
    (h : Awaits kind old mine x) (t : Took lld old new x offset) (own : kind x = 8#u32 → x.kind = 8#u32) : Holds kind new (mine ++ [(x,k,offset.val)]) := by
  have size := congrArg Prod.snd h.packed
  simp only at size
  constructor
  · rw [List.map_append,List.map_append,RunPacking.pack_append,← h.packed]
    simp only [List.map_cons,List.map_nil,RunPacking.pack,Item.item,t.size,t.start]
  · rw [t.align,h.align]; simp
  · intro e m mem
    rw [t.kind] at e
    split at e
    · rename_i old_
      rcases List.mem_append.mp mem with mem | mem
      · exact h.empty old_ m mem
      · rw [List.mem_singleton.mp mem]; exact e
    · contradiction
  · intro _ all
    have last := all (x,k,offset.val) (by simp)
    rw [t.kind,ite_eq_left (h.stored (fun m mem => all m (by simp [mem])) last)]
    exact own last
  · have f : new.flags.bv &&& spread.bv = (old.flags.bv &&& spread.bv) ||| (x.flags.bv &&& spread.bv) := by
      have e : lasting new.flags = lasting (old.flags ||| (x.flags &&& gain lld)) := by
        rw [t.flags]
        show (old.flags.bv &&& ~~~48#64) ||| ((x.flags.bv &&& (gain lld).bv) &&& ~~~48#64) = (old.flags.bv ||| (x.flags.bv &&& (gain lld).bv)) &&& ~~~48#64
        rw [BitVec.and_comm _ (~~~48#64),BitVec.and_comm _ (~~~48#64),BitVec.and_comm _ (~~~48#64),BitVec.and_or_distrib_left]
      rw [lasting_spread e]
      show (old.flags.bv ||| (x.flags.bv &&& (gain lld).bv)) &&& spread.bv = _
      rw [BitVec.and_comm,BitVec.and_or_distrib_left,BitVec.and_comm _ old.flags.bv,BitVec.and_comm spread.bv (x.flags.bv &&& _),
        BitVec.and_assoc,show (gain lld).bv &&& spread.bv = spread.bv by cases lld <;> decide]
    rw [f,h.flags]; simp

#print axioms add_exact
#print axioms store_exact
#print axioms store_kind
#print axioms holds_step
end StoreInput
