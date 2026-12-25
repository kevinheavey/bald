import PlanBuild
import PlanFits

/-! **The sizes of symbols.** A plan writes the new size of a symbol to its entries in the output. Here that part covers the pieces that the new link has there. A
size is a piece of eight bytes, sixteen bytes into its entry. `Listed` is what is assumed: at the old layout, the new link writes into each entry of a symbol
the size that `linked_sizes` computes, and changes nothing else of it. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record Id Fresh)
open PatchedLink (Steady)
namespace PlanSymbols
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The piece of a size: no relocation writes there, and the new link has the bytes of `value`. -/
structure Size (y : PlanWhole.Pair) (at_ value : Std.U64) : Prop where
  steady : Steady y.1 y.2 fun _ => False
  start : y.2.start = at_.val
  bytes : y.2.bytes = (core.num.U64.to_le_bytes value).val
  room : y.2.start + y.2.bytes.length ≤ y.2.stop

/-- Symbol `k` of the input, whose size was `was`: its number, its type and binding, and the sizes that the new link and the old one write for it. The
symbol table is section `i` of the input, `sec`. -/
def Symbol (pb : Record) (fp : PlanBuild.Print) (data : Slice Std.U8) (i : Std.Usize) (sec : Fresh) (k : Std.Usize) (id : bald_input_types.SymbolId) (info : Std.U8)
    (new old : Std.U64) : Prop :=
  ∃ (was : Std.U32) (a b home : Std.Usize) (e : Slice Std.U8) (start size : Std.U64),
    bald_input_types.SymbolId.from_usize_unchecked k = ok id ∧ pb.sym_sizes.val[k.val]? = some was ∧
    a.val = (sec.body.offset.val + 24 * k.val) % UScalar.size .Usize ∧ b.val = (a.val + 24) % UScalar.size .Usize ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨a,b⟩ = ok e ∧ Slice.index_usize e 4#usize = ok info ∧
    PlanSizes.Home fp data i k e home ∧ bald_binary_read.read_u64_le e 8#usize = ok (some start) ∧ bald_binary_read.read_u64_le e 16#usize = ok (some size) ∧
    linked_sizes rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher pb.deletions home start size (core.convert.num.FromU64U32.from was) = ok (new,old)

/-- **What is assumed**: the new link has the piece `piece at_` for the size at `at_`, in each entry that the record has for a symbol. Entries that name the stub of
an indirect function keep the size zero and are left out. -/
def Listed (pb : Record) (fp : PlanBuild.Print) (data output : Slice Std.U8) (i : Std.Usize) (sec : Fresh) (piece : Std.U64 → PlanWhole.Pair) : Prop :=
  ∀ k id info new old slot exported, Symbol pb fp data i sec k id info new old → PlanSizes.Entries pb id info slot exported →
    ∀ table j, table = pb.out_symtab_off ∧ slot = some j ∨ table = pb.out_dynsym_off ∧ exported = some j → table ≠ 0#u64 →
    ∀ entry at_ : Std.U64, entry.val = (table.val + j.val * 24) % 2^64 → PlanSizes.Place output info entry old (some at_) → Size (piece at_) at_ new

variable {τ : Type} [bald_output_patch_validate.Foreign τ] [bald_output_patch_validate.Calls τ]

/-- **The sizes that a plan writes fit the new link.** -/
theorem sizes_fit {pb : Record} {fp : PlanBuild.Print} {data output map : Slice Std.U8} {patched : Slice Bool} {blob : Std.Usize} {made : List PatchSec}
    (file : PlanFiles.File (σ := τ)) {m : WriteOperation.Image} {piece : Std.U64 → PlanWhole.Pair}
    (listed : ∀ s i sec, pb.symtab_idx = some s → bald_input_types.SectionId.index s = ok i →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs i = ok sec → Listed pb fp data output i sec piece)
    (symbols : PlanBuild.Symbols pb fp data output patched blob made) :
    ∃ part o writes, made = [part] ∧ part.output = some o ∧ o.mode = .FieldWrites writes ∧
      PlanWhole.Covers m map (file,PlanFits.V.ofPart o) (writes.val.map fun w => piece w.output_offset) := by
  obtain ⟨s,i,sec,fields,_,_,part,writes,each,place,index,at_,_,_,one,out,_,all,_,resized⟩ := symbols.part
  have listed := listed s i sec place index at_
  refine ⟨part,_,writes,one,out,rfl,.sizes (writes := PlanFits.each PlanFits.V.ofField writes) rfl ?_⟩
  rw [show (PlanFits.each PlanFits.V.ofField writes).val = writes.val.map PlanFits.V.ofField by simp [PlanFits.each],List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro w mw
  -- The write is one of a symbol.
  rw [all] at mw
  obtain ⟨ws,mws,mw⟩ := List.mem_flatten.mp mw
  obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem mws
  have small : k < 2 ^ System.Platform.numBits := by have := fp.sym_sizes.property; scalar_tac
  obtain ⟨id,now,was,named,_,was_,r⟩ := resized ⟨BitVec.ofNat _ k⟩ each[k] (by
    rw [show (⟨BitVec.ofNat _ k⟩ : Std.Usize).val = k from Nat.mod_eq_of_lt small]; exact List.getElem?_eq_getElem lt)
  rcases r with ⟨_,none_⟩ | ⟨_,a,b,home,e,info,start,size,new,old,slot,exported,x,y,ha,hb,he,hi,hh,_,hs,hz,sizes,entries,wx,wy,ws⟩
  · rw [none_] at mw; simp at mw
  have symbol : Symbol pb fp data i sec _ id info new old := ⟨was,a,b,home,e,start,size,named,was_,ha,hb,he,hi,hh,hs,hz,sizes⟩
  have have_ {table slot' w'} (written : PlanSizes.Written output info table slot' old new w')
      (which : ∀ j, slot' = some j → table = pb.out_symtab_off ∧ slot = some j ∨ table = pb.out_dynsym_off ∧ exported = some j) (is : w' = some w) :
      Size (piece w.output_offset) w.output_offset new ∧ w.value = new ∧ w.width = 8#u8 := by
    subst is
    cases slot' with
    | none => cases written
    | some j =>
      obtain ⟨some_,entry,f,he,place,eq⟩ := written
      cases f with
      | none => cases eq
      | some at' =>
        cases eq
        exact ⟨listed _ id info new old slot exported symbol entries table j (which j rfl) some_ entry at' he place,rfl,rfl⟩
  have done : Size (piece w.output_offset) w.output_offset new ∧ w.value = new ∧ w.width = 8#u8 := by
    rw [ws] at mw
    rcases List.mem_append.mp mw with h | h
    · exact have_ wx (fun j e => .inl ⟨rfl,e⟩) (by simpa using h)
    · exact have_ wy (fun j e => .inr ⟨rfl,e⟩) (by simpa using h)
  obtain ⟨h,rfl,eight⟩ := done
  refine ⟨h.steady,h.start,?_,h.room⟩
  change (piece w.output_offset).2.bytes = (core.num.U64.to_le_bytes w.value).val.take w.width.val
  rw [eight,h.bytes,List.take_of_length_le]
  exact Nat.le_of_eq (core.num.U64.to_le_bytes w.value).property

#print axioms sizes_fit

end PlanSymbols
