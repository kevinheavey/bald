import DriverProductionExtent
import DriverProductionExtentLayout

/-! Copy the final sections between the layout and header extractions.
The caller still owes the loaded ranges and the choice of this route
(no later incremental slack, execute-only movement or split debug file). -/
open Aeneas Aeneas.Std Result FilePlaces
namespace DriverProductionExtent

def forHeader (s : Section) : SectionNames.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command,
    align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset,
    rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary,
    backend_metadata := s.backend_metadata, script_input_policy := s.script_input_policy }

def forStage (s : Section) : bald_output_apply_types.bald_layout_merge_types.OutputSection :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command,
    align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset,
    rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary,
    backend_metadata := s.backend_metadata, script_input_policy := s.script_input_policy }

def request (r : Request) (ys : Slice Section) (off : Std.U64) : Request :=
  { r with dataEnd := off, tail := { r.tail with
      outsecs := Slice.from (ys.val.map forHeader) (by rw [List.length_map]; exact ys.property) } }

def addresses (a : BaldStage.Addresses) (ys : Slice Section) : BaldStage.Addresses :=
  { a with outputs := ys.val.map forStage }

variable {r : Request} {xs ys : Slice Section} {z off : Std.U64} {a : BaldStage.Addresses}

/-- The layout may move empty loaded sections backwards. It preserves
every name and the end bound of every stored loaded section. -/
theorem row (pl : Placed xs ys r.tail.order z.val off.val)
    (loaded : ∀ k s, At xs r.tail.order k s → Loaded s → s.sh_type.val ≠ 8 → pos s + s.size.val ≤ z.val)
    {id : Id} (mem : id ∈ r.tail.order.val) :
    ∃ s t, xs.val[number id]? = some s ∧ ys.val[number id]? = some t ∧
      t.name = s.name ∧ (t.sh_type.val ≠ 8 → pos t + t.size.val ≤ off.val) := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  have valid := pl.row.valid id mem
  have lt : number id < xs.val.length := by rw [← pl.others.1]; exact valid
  let s := xs.val[number id]
  have at_ : At xs r.tail.order k s := ⟨id,hk,List.getElem?_eq_getElem lt⟩
  obtain ⟨t,⟨j,hj,ht⟩,back,file⟩ := pl.each k s at_
  obtain rfl := Option.some.inj (hj.symm.trans hk)
  refine ⟨s,t,List.getElem?_eq_getElem lt,ht,?_⟩
  by_cases l : Loaded s
  · by_cases p : Past z.val s
    · obtain ⟨eq,le,-⟩ := (back l).2 p
      refine ⟨by rw [eq],fun stored => ?_⟩
      have empty : t.size.val = 0 := by
        rw [eq] at stored ⊢
        exact p.2.2.resolve_right (fun h => stored h.1)
      rw [empty,Nat.add_zero]
      exact le.trans pl.grows
    · rw [(back l).1 p]
      exact ⟨rfl,fun stored => (loaded k s at_ l stored).trans pl.grows⟩
  · have f := file l
    refine ⟨by rw [f.same],fun stored => ?_⟩
    have no : s.sh_type.val ≠ 8 := by rw [f.same] at stored; exact stored
    have size : t.size = s.size := by rw [f.same]
    rw [size]
    simpa [room,no] using f.within.2

/-- The budget can be checked on the original names, before placement.
The ordinary static specialization here omits --emit-relocs. -/
theorem ready (pl : Placed xs ys r.tail.order z.val off.val)
    (loaded : ∀ k s, At xs r.tail.order k s → Loaded s → s.sh_type.val ≠ 8 → pos s + s.size.val ≤ z.val)
    (end_ : a.finish = z.val) (plain : r.tail.emit_relocs.val = [])
    (lim : (request r xs off).Limits) :
    (request r ys off).Ready (addresses a ys) := by
  have names : SectionNames.room (request r ys off).tail.outsecs.val r.tail.order.val =
      SectionNames.room (request r xs off).tail.outsecs.val r.tail.order.val := by
    unfold SectionNames.room
    apply congrArg List.sum
    apply List.map_congr_left
    intro id mem
    obtain ⟨s,t,old,new,eq,-⟩ := row pl loaded mem
    unfold number at old new
    simp [request,List.getElem?_map,old,new,forHeader,eq]
  have copied : (request r ys off).tail.outsecs.val = ys.val.map forHeader := Slice.from_val _ _
  refine ⟨⟨lim.arch,lim.few,lim.sources,?_,lim.small,?_,lim.index⟩,?_,?_,?_⟩
  · change SectionNames.room _ r.tail.order.val + 48 < _
    rw [names]
    exact lim.short
  · unfold Request.budget
    rw [show (request r ys off).tail.order = r.tail.order from rfl,names]
    exact lim.machine
  · change a.finish ≤ off.val
    rw [end_]; exact pl.grows
  · intro id mem
    rw [copied]
    rw [List.length_map]
    exact pl.row.valid id mem
  · intro id mem s here file
    obtain ⟨_,t,_,new,_,fits⟩ := row pl loaded mem
    rw [copied] at here
    change (ys.val.map forHeader)[number id]? = some s at here
    rw [List.getElem?_map,new,Option.map_some] at here
    cases here
    refine ⟨forStage t,?_,rfl,rfl,fits (file.resolve_right ?_)⟩
    · change (ys.val.map forStage)[number id]? = _
      rw [List.getElem?_map,new]; rfl
    · simp [request,plain]

/-- Both successful Rust results from one sequence of cursor bounds.
The value passed to the writer is exactly the one returned by place. -/
theorem placedPlan {atByte} (h : Cursor xs r.tail.order z atByte)
    (loaded : ∀ k s, At xs r.tail.order k s → Loaded s → s.sh_type.val ≠ 8 → pos s + s.size.val ≤ z.val)
    (end_ : a.finish = z.val) (plain : r.tail.emit_relocs.val = [])
    (lim : (request r xs (word (atByte r.tail.order.val.length))).Limits) :
    ∃ ys off size, bald_layout_unloaded.place xs r.tail.order z = ok (.Ok (),ys,off) ∧
      off.val = atByte r.tail.order.val.length ∧
      (request r ys off).Ready (addresses a ys) ∧
      run (request r ys off) = ok size ∧ Exact (request r ys off) size ∧
      (extra (request r ys off) (addresses a ys) size).unloaded = atByte r.tail.order.val.length - a.finish := by
  obtain ⟨ys,off,rp,v,pl⟩ := place h
  have w : word (atByte r.tail.order.val.length) = off := by
    rw [← v]
    exact UScalar.eq_of_val_eq (val_word (by scalar_tac))
  rw [w] at lim
  have valid := ready pl loaded end_ plain lim
  obtain ⟨size,rs,exact_⟩ := plan valid
  exact ⟨ys,off,size,rp,v,valid,rs,exact_,congrArg (· - a.finish) v⟩

#print axioms row
#print axioms ready
#print axioms placedPlan
end DriverProductionExtent
