import DriverHeaderFormation
import DriverProductionExtentPlaced

/-! Connect the normal write_inner projection to ordinary unloaded placement.
As in DriverHeaderFormation, assume the metadata operands and the normal
borrow, join and allocation path with section headers enabled. The order
must survive to the writer, with no intervening file reservation. -/
open Aeneas Aeneas.Std Result FilePlaces
namespace DriverExtentCaller
open DriverProductionExtent bald_output_section_headers
open DriverHeaderFormation (safe form mirFull mirStripped)

variable {r : Request} {a : BaldStage.Addresses} {xs ys : Slice Section} {z off : Std.U64}

/-- Equality of computations, including unsuccessful callees. In particular
a stripped link can still ask for symbol table names for --emit-relocs. -/
theorem formation (h : r.Limits) :
    form r = (do
      let p ← run r
      ok (p,p.plan.shoff,p.size)) := by
  have small := h.small
  unfold Request.last at small
  have lo : r.dataEnd.val ≤ r.start := (RunPacking.up_spec (by decide : 0 < 8) _).1
  have width : bald_layout_placement.sym_size r.tail.arch = ok 24#u64 := by
    simp [h.arch,bald_layout_placement.sym_size,bald_elf_types.Arch.is_32bit]
  have base := aligned r.dataEnd (by omega)
  let t := tables r (word r.start) 24#u64
  have bv : (word r.start).val = r.start := val_word (by omega)
  have sy : t.symtab_size.val = r.symbols * 24 := val_word (n := r.symbols * 24) (by omega)
  have st : t.strtab_off.val = (word r.start).val + r.symbols * 24 :=
    val_word (n := (word r.start).val + r.symbols * 24) (by omega)
  have ns : t.strtab_size.val = r.strings := val_word (by omega)
  have last : t.strtab_off + t.strtab_size =
      ok (word ((word r.start).val + r.symbols * 24 + r.strings)) := by
    obtain ⟨v,add,_,val⟩ := Straight.plus64 t.strtab_off t.strtab_size
      (by rw [st,ns,Std.U64.max_eq]; omega)
    rw [add]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [val,st,ns,val_word (n := (word r.start).val + r.symbols * 24 + r.strings) (by omega)]
  change bald_output_notes.bald_arithmetic.align_up_pow2 r.dataEnd 8#u64 = ok (word r.start) at base
  unfold t at last sy
  simp only [run,width,base,bind_ok,Aeneas.Std.bind_assoc,last,sy]
  cases e : r.strip <;>
    simp only [form,mirFull,mirStripped,e,ite_true,Bool.false_eq_true,ite_false,
      width,base,bind_ok,Request.headers,Bool.not_true,Bool.not_false,
      Bool.true_or,Bool.false_or,tables,Request.symbols,Request.strings,Request.first] <;> rfl

/-- Evaluate the file cursor on a prefix of the actual section order.
The fallback is unreachable at every position of a valid order. -/
def cursor (xs : Slice Section) (order : Slice Id) (start : Nat) : Nat → Nat
  | 0 => start
  | k+1 =>
    let n := cursor xs order start k
    match order.val[k]?.bind (fun id => xs.val[number id]?) with
    | none => n
    | some s => advance s n

theorem increasing (xs : Slice Section) (order : Slice Id) (start : Nat) :
    Monotone (cursor xs order start) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [cursor]
  split
  · exact le_rfl
  · rename_i s _
    unfold advance
    split
    · exact le_rfl
    · exact Nat.le_trans (UScalar.roundUp_spec _ _ (by omega)).1 (Nat.le_add_right _ _)

def fileDataEnd (xs : Slice Section) (order : Slice Id) (start : Nat) :=
  cursor xs order start order.val.length

/-- A single final bound covers every checked alignment and addition. -/
theorem cursorReady {order : Slice Id} (ordered : Order xs order)
    (aligns : ∀ k s, At xs order k s → Past z.val s → ∃ e, s.align.val = 2^e)
    (fits : fileDataEnd xs order z.val < 2^64) :
    Cursor xs order z (cursor xs order z.val) := by
  refine ⟨ordered,aligns,rfl,?_,fun k lt => lt_of_le_of_lt (increasing xs order z.val
    (show k+1 ≤ order.val.length from lt)) fits⟩
  rintro k s ⟨id,hk,hs⟩
  simp only [cursor,hk,Option.bind_some,hs]

/-- The emitted relocation section (not its target) has file bytes.
Check this on the input, before any offsets have been written. -/
def RelocFiles (r : Request) (xs : Slice Section) : Prop :=
  ∀ x ∈ r.tail.emit_relocs.val, ∀ s, xs.val[number x.section]? = some s → s.sh_type.val ≠ 8

theorem placedReady (pl : Placed xs ys r.tail.order z.val off.val)
    (loaded : ∀ k s, At xs r.tail.order k s → Loaded s → s.sh_type.val ≠ 8 → pos s + s.size.val ≤ z.val)
    (finish : a.finish = z.val) (files : RelocFiles r xs) (lim : (request r xs off).Limits) :
    (request r ys off).Ready (addresses a ys) := by
  let q := { r with tail.emit_relocs := Slice.new _ }
  have qlim : (request q xs off).Limits :=
    ⟨lim.arch,lim.few,by
      change 0 + r.tail.link_order_targets.val.length ≤ _
      rw [Nat.zero_add]
      exact r.tail.link_order_targets.property,lim.short,lim.small,lim.machine,lim.index⟩
  have h := ready (r := q) pl loaded finish rfl qlim
  refine ⟨⟨h.arch,h.few,lim.sources,h.short,h.small,h.machine,h.index⟩,h.loaded,h.valid,?_⟩
  intro id mem s here filed
  apply h.sections id mem s here
  refine Or.inl (filed.elim (fun p => p) ?_)
  rintro ⟨x,hx,eq⟩
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨u,t,old,new,_,_⟩ := row pl loaded mem
  have stored := files x hx u (by rw [show number x.section = number id from eq]; exact old)
  have copied : (request r ys off).tail.outsecs.val = ys.val.map forHeader := Slice.from_val _ _
  rw [copied] at here
  change (ys.val.map forHeader)[number id]? = some s at here
  rw [List.getElem?_map,new,Option.map_some] at here
  cases here
  change t.sh_type.val ≠ 8
  obtain ⟨v,hv,back,file⟩ := pl.each k u ⟨id,hk,old⟩
  have same : v = t := hv.same ⟨id,hk,new⟩
  rw [← same]
  by_cases l : Loaded u
  · by_cases past : Past z.val u
    · rw [((back l).2 past).1]; exact stored
    · rw [(back l).1 past]; exact stored
  · rw [(file l).same]; exact stored

/-- No supplied cursor, file_data_end, successful plan or mapping length.
The budget is checked on the original names and the computed end. -/
theorem placed (ordered : Order xs r.tail.order)
    (aligns : ∀ k s, At xs r.tail.order k s → Past z.val s → ∃ e, s.align.val = 2^e)
    (loaded : ∀ k s, At xs r.tail.order k s → Loaded s → s.sh_type.val ≠ 8 → pos s + s.size.val ≤ z.val)
    (finish : a.finish = z.val) (files : RelocFiles r xs)
    (fits : fileDataEnd xs r.tail.order z.val < 2^64)
    (lim : (request r xs (word (fileDataEnd xs r.tail.order z.val))).Limits) :
    ∃ ys off p, bald_layout_unloaded.place xs r.tail.order z = ok (.Ok (),ys,off) ∧
      off.val = fileDataEnd xs r.tail.order z.val ∧
      let q := request r ys off
      q.Ready (addresses a ys) ∧ safe q ∧
      form q = ok (p,p.plan.shoff,p.size) ∧ run q = ok p ∧ Exact q p ∧
      extent q = some p.size.val ∧
      p.tables.symtab_off.val = RunPacking.up 8 (fileDataEnd xs r.tail.order z.val) ∧
      (extra q (addresses a ys) p).unloaded = fileDataEnd xs r.tail.order z.val - a.finish := by
  obtain ⟨ys,off,rp,v,pl⟩ := place (cursorReady ordered aligns fits)
  have end_ : off.val = fileDataEnd xs r.tail.order z.val := v
  rw [show word (fileDataEnd xs r.tail.order z.val) = off from
    UScalar.eq_of_val_eq ((val_word fits).trans end_.symm)] at lim
  have h := placedReady pl loaded finish files lim
  obtain ⟨p,call,info,ext,_,_⟩ := measured h
  refine ⟨ys,off,p,rp,end_,h,DriverHeaderFormation.safety h.toLimits,?_,call,info,ext,
    info.base.trans (congrArg (RunPacking.up 8) end_),congrArg (· - a.finish) end_⟩
  rw [formation h.toLimits,call]
  simp only [bind_ok]

#print axioms formation
#print axioms increasing
#print axioms cursorReady
#print axioms placedReady
#print axioms placed
end DriverExtentCaller
