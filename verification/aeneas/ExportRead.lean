import ExportPlan
import PeLinkRows

/-! What the loader finds in an export table that Bald plans and writes: one export for each entry, with its ordinal, its name and where it leads. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export
open PartialLoop (bound returns next_element pushed)
open ParseRun (same branched)
open PeParts (spelled Clean)
open PeBytes (raw)
open ExportLayout ExportSlots ExportNames ExportPlan
namespace ExportRead
set_option linter.unusedSimpArgs false

/-! ## Names without zeros -/

private theorem zero_free {s : Slice Std.U8} {b} (ran : validate_strings.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call () s = ok b)
    (no : b = false) : Clean s.val := by
  subst no
  unfold validate_strings.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call at ran
  obtain ⟨e,_,ran⟩ := bound ran
  rcases ParseRun.tested ran with ⟨_,ran⟩ | ⟨_,ran⟩
  · cases same ran
  unfold core.slice.Slice.contains at ran
  have all : ∀ l : List Std.U8, List.anyM (core.cmp.PartialEqU8.eq 0#u8) l = ok (l.any fun b => decide (b.val = 0)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have turn : (0#u8 = a) ↔ a.val = 0 := ⟨fun h => by rw [← h]; rfl,fun h => by scalar_tac⟩
      by_cases zero : a.val = 0 <;> simp [List.anyM,turn,zero,ih]; rfl
  rw [all] at ran
  have := same ran
  intro b mem zero
  rw [List.any_eq_false] at this
  exact this b mem (by simpa using zero)

theorem strings_ok {exports : Slice Entry} {dll : Slice Std.U8} (ran : validate_strings exports dll = ok (.Ok ())) :
    Clean dll.val ∧ ∀ e ∈ exports.val, Clean (bytes e) ∧ ∀ n, e.forwarder = some n → Clean n.bytes.val := by
  unfold validate_strings at ran
  obtain ⟨b,first,ran⟩ := bound ran
  rcases ParseRun.tested ran with ⟨_,ran⟩ | ⟨no,ran⟩
  · obtain ⟨_,_,ran⟩ := bound ran
    cases same ran
  obtain ⟨it,start,ran⟩ := bound ran
  cases same start
  obtain ⟨⟨b1,j⟩,test,ran⟩ := bound ran
  rcases ParseRun.tested ran with ⟨_,ran⟩ | ⟨no1,ran⟩
  · obtain ⟨_,_,ran⟩ := bound ran
    cases same ran
  refine ⟨zero_free first (by simpa using no),fun e mem => ?_⟩
  have no1 : b1 = false := by simpa using no1
  subst no1
  have here := MapRun.any_false (fun _ _ _ _ => rfl) test e mem
  simp only [validate_strings.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2EntryBool,
    validate_strings.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2EntryBool.call_mut] at here
  obtain ⟨_,go,here⟩ := bound here
  cases same go
  obtain ⟨b,own,here⟩ := bound here
  rcases ParseRun.tested here with ⟨_,here⟩ | ⟨no,here⟩
  · cases same here
  have own := zero_free own (by simpa using no)
  rw [PeBytes.viewed] at own
  refine ⟨own,fun n is => ?_⟩
  rw [is] at here
  obtain ⟨_,go,here⟩ := bound here
  cases same go
  obtain ⟨b,far,here⟩ := bound here
  have : b = false := (Prod.mk.inj (same here)).1
  subst this
  simp only [core.option.Option.is_some_and,validate_strings.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared4BStringBool,
    validate_strings.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared4BStringBool.call_once] at far
  obtain ⟨_,go,far⟩ := bound far
  cases same go
  have far := zero_free far rfl
  rwa [PeBytes.viewed] at far

/-! ## Addresses -/

abbrev Places := std.collections.hash.map.HashMap bstr.bstring.BString Std.U64

/-- What the map has for a name. -/
def place (at_ : Places) (text : List Std.U8) : Option Std.U64 := (at_.entries.find? fun e => decide (text = e.1.bytes.val)).map (·.2)

/-- The symbol that an entry leads to. -/
def goal (e : Entry) : List Std.U8 := (e.target.map (·.bytes.val)).getD (bytes e)

private theorem slice_eq (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  obtain ⟨r,run,is⟩ := Straight.result (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun x y => by simp [core.cmp.PartialEqU8]))
  rw [run]
  congr 1
  rw [Bool.eq_iff_iff,is,decide_eq_true_eq]

private theorem same_text (q x : Slice Std.U8) : bstr.bstr.BStr.Insts.CoreCmpEq.partialEqInst.eq q x = ok (decide (q = x)) := by
  change bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr.eq q x = _
  unfold bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr.eq
  simp only [bstr.bstr.BStr.as_bytes,bind_ok]
  exact slice_eq q x

private theorem address_ok {text : Slice Std.U8} {target : Option (Slice Std.U8)} {at_ : Places} {v} (ran : address text target at_ = ok (.Ok v)) :
    ∃ a, place at_ ((target.map (·.val)).getD text.val) = some a ∧ v.val = a.val := by
  unfold address at ran
  obtain ⟨s,go,ran⟩ := bound ran
  cases same go
  obtain ⟨b,go,ran⟩ := bound ran
  cases same go
  obtain ⟨o,look,ran⟩ := bound ran
  have spec := std.collections.hash.map.HashMap.get.spec (Q := Slice Std.U8) bstr.bstring.BString.Insts.CoreBorrowBorrowBStr
    bstr.bstr.BStr.Insts.CoreCmpEq at_ (core.option.Option.unwrap_or target text) (fun k => k.bytes.deref) (fun _ _ => rfl) (same_text _)
  have look := same (look.symm.trans spec)
  have key : (core.option.Option.unwrap_or target text).val = (target.map (·.val)).getD text.val := by cases target <;> rfl
  have is : place at_ ((target.map (·.val)).getD text.val) = o := by
    rw [look,← key]
    unfold place
    congr 1
    refine congrArg (List.find? · at_.entries) (funext fun e => decide_eq_decide.mpr ⟨fun h => ?_,fun h => by rw [h]; exact PeBytes.viewed _⟩)
    exact Slice.ext _ _ (h.trans (PeBytes.viewed _).symm)
  cases o with
  | none =>
    obtain ⟨_,_,ran⟩ := bound ran
    cases same ran
  | some a =>
    obtain ⟨r,narrow,ran⟩ := bound ran
    have := ParseRun.mapped ran
    subst this
    refine ⟨a,is,?_⟩
    unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar at narrow
    split at narrow <;> rename_i h <;> cases same narrow
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have : UScalar.max .U32 = 2^32-1 := by simp [UScalar.max_def]
                               simp only [UScalarTy.numBits]; omega)

/-- Each local export has the address of its symbol. -/
theorem addresses_ok {ed : Edata (Slice Std.U8)} {at_ : Places} {v} (ran : addresses ed at_ = ok (.Ok v)) :
    v.val.length = ed.functions.val.length ∧ ∀ (i : Nat) (g : Plan) t, ed.functions.val[i]? = some (some g) → g.destination = .Local t →
      ∃ a, ∃ w : Std.U32, place at_ ((t.map (·.val)).getD g.name.val) = some a ∧ v.val[i]? = some w ∧ w.val = a.val := by
  unfold addresses at ran
  obtain ⟨it,start,ran⟩ := bound ran
  cases same start
  unfold addresses_loop at ran
  refine returns (inv := fun (s : core.slice.iter.Iter (Option Plan) × alloc.vec.Vec Std.U32) => s.1.slice.val = ed.functions.val ∧
      s.1.i ≤ ed.functions.val.length ∧ s.2.val.length = s.1.i ∧
      ∀ (i : Nat) (g : Plan) t, i < s.1.i → ed.functions.val[i]? = some (some g) → g.destination = .Local t →
        ∃ a, ∃ w : Std.U32, place at_ ((t.map (·.val)).getD g.name.val) = some a ∧ s.2.val[i]? = some w ∧ w.val = a.val)
    (post := fun r => ∀ v, r = .Ok v → v.val.length = ed.functions.val.length ∧ ∀ (i : Nat) (g : Plan) t,
      ed.functions.val[i]? = some (some g) → g.destination = .Local t →
        ∃ a, ∃ w : Std.U32, place at_ ((t.map (·.val)).getD g.name.val) = some a ∧ v.val[i]? = some w ∧ w.val = a.val)
    ?_ ⟨PeBytes.viewed _,by simp,by simp [alloc.vec.Vec.with_capacity],by simp⟩ ran v rfl
  rintro ⟨it,out⟩ r ⟨is,low,len,seen⟩ step
  dsimp only at is low len seen
  simp only [addresses_loop.body] at step
  obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
  obtain ⟨kept,last,more⟩ := next_element _ next
  cases o with
  | none =>
    cases same step
    have := (last rfl).1
    rw [is] at this
    intro _ eq; cases eq
    exact ⟨by omega,fun i g t there => seen i g t (by have := (List.getElem?_eq_some_iff.mp there).1; omega) there⟩
  | some g =>
    obtain ⟨at',i_⟩ := more g rfl
    rw [is] at at'
    have room := (List.getElem?_eq_some_iff.mp at').1
    -- One more address, which is right if the row leads to a symbol.
    have add : ∀ (w : Std.U32) (out' : alloc.vec.Vec Std.U32), out'.val = out.val ++ [w] →
        (∀ (h : Plan) t, g = some h → h.destination = .Local t → ∃ a, place at_ ((t.map (·.val)).getD h.name.val) = some a ∧ w.val = a.val) →
        it'.slice.val = ed.functions.val ∧ it'.i ≤ ed.functions.val.length ∧ out'.val.length = it'.i ∧
        ∀ (i : Nat) (g : Plan) t, i < it'.i → ed.functions.val[i]? = some (some g) → g.destination = .Local t →
          ∃ a, ∃ w : Std.U32, place at_ ((t.map (·.val)).getD g.name.val) = some a ∧ out'.val[i]? = some w ∧ w.val = a.val := by
      intro w out' is' right
      dsimp only at kept i_
      refine ⟨by rw [kept,is],by omega,by simp [is',len,i_],fun i h t less there leads => ?_⟩
      by_cases eq : i = it.i
      · subst eq
        rw [at'] at there
        obtain ⟨a,found,val⟩ := right h t (Option.some.inj there) leads
        exact ⟨a,w,found,by rw [is',← len]; simp,val⟩
      · obtain ⟨a,x,found,look,val⟩ := seen i h t (by omega) there leads
        exact ⟨a,x,found,by rw [is',List.getElem?_append_left (by omega)]; exact look,val⟩
    cases g with
    | none =>
      obtain ⟨out',push,step⟩ := bound step
      cases same step
      exact add _ _ (pushed _ push) (by simp)
    | some g =>
      obtain ⟨name_,dest⟩ := g
      cases dest with
      | Forward n off =>
        obtain ⟨out',push,step⟩ := bound step
        cases same step
        exact add _ _ (pushed _ push) fun h t is l => by cases is; cases l
      | Local t =>
        obtain ⟨_,go,step⟩ := bound step
        cases same go
        obtain ⟨o1,go,step⟩ := bound step
        have deref : o1 = t := by
          cases t with
          | none => exact (same go).symm
          | some t =>
            unfold core.option.Option.as_deref at go
            obtain ⟨_,one,go⟩ := bound go
            cases same one
            exact (same go).symm
        subst deref
        obtain ⟨r1,found,step⟩ := bound step
        obtain ⟨cf,branch,step⟩ := bound step
        rcases branched.mp branch with ⟨w,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
        · obtain ⟨out',push,step⟩ := bound step
          cases same step
          refine add _ _ (pushed _ push) fun h t is l => ?_
          cases is; cases l
          exact address_ok found
        · obtain ⟨_,go,step⟩ := bound step
          cases same step
          intro _ eq; subst eq
          exact (ParseRun.residual go).elim

/-! ## The loader -/

/-- What the loader should find for an entry. -/
def shown (at_ : Places) (e : Entry) : PeLink.Export :=
  ⟨e.ordinal.val,if e.noname then [] else [spelled (bytes e)],match e.forwarder with
    | some n => .forward (spelled n.bytes.val)
    | none => .address (((place at_ (goal e)).map (·.val)).getD 0)⟩

private theorem in_order {xs : List String} (h : xs.Pairwise (· < ·)) : PeLink.Tables.ordered (fun x y => decide (x < y)) xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ⟨first,rest⟩ := List.pairwise_cons.mp h
    cases xs with
    | nil => rfl
    | cons y xs => simp only [PeLink.Tables.ordered,ih rest,Bool.and_true,decide_eq_true_eq]; exact first y (by simp)

private theorem alone {T : Type} {key : T → Nat} : ∀ {l : List T}, (l.map key).Nodup → ∀ e ∈ l, (l.filter fun x => decide (key x = key e)) = [e]
  | x :: l, once, e, mem => by
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp mem with rfl | mem
    · have : (l.filter fun x => decide (key x = key e)) = [] := List.filter_eq_nil_iff.mpr fun y my eq =>
        once.1 (List.mem_map.mpr ⟨y,my,by simpa using eq⟩)
      simp [this]
    · have : key x ≠ key e := fun eq => once.1 (List.mem_map.mpr ⟨e,mem,eq.symm⟩)
      simp only [List.filter_cons,this,decide_false,Bool.false_eq_true,ite_false]
      exact alone once.2 e mem

private theorem unique {T : Type} {key : T → Nat} {l : List T} (once : (l.map key).Nodup) {x y : T} (mx : x ∈ l) (my : y ∈ l) (same_ : key x = key y) : x = y := by
  have := alone once y my
  have here : x ∈ (l.filter fun x => decide (key x = key y)) := List.mem_filter.mpr ⟨mx,by simpa using same_⟩
  rw [this] at here
  exact List.mem_singleton.mp here

/-- The names that a row has. -/
private theorem names_at {exports : List Entry} {dll repeats ed} (h : Planned exports dll repeats ed) {e : Entry} (mem : e ∈ exports) :
    ExportTables.namesAt id ed (e.ordinal.val-ed.base_ordinal.val) = if e.noname then [] else [spelled (bytes e)] := by
  obtain ⟨named,perm,_,_,is⟩ := h.names
  have turn : ExportTables.namesAt id ed (e.ordinal.val-ed.base_ordinal.val) =
      ((named.map fun x => (bytes x,x.ordinal.val-ed.base_ordinal.val)).filter fun p => decide (p.2 = e.ordinal.val-ed.base_ordinal.val)).map
        fun p => spelled p.1 := by
    rw [← is,List.filter_map,List.map_map]; rfl
  have within : ∀ x ∈ named, x ∈ exports := fun x mx => (List.mem_filter.mp (perm.subset mx)).1
  have low := h.rows.low
  rw [turn,List.filter_map,List.map_map]
  have : named.filter ((fun p : List Std.U8 × Nat => decide (p.2 = e.ordinal.val-ed.base_ordinal.val)) ∘ fun x => (bytes x,x.ordinal.val-ed.base_ordinal.val)) =
      named.filter fun x => decide (x.ordinal.val = e.ordinal.val) := by
    refine List.filter_congr fun x mx => decide_eq_decide.mpr ?_
    have := low x (within x mx)
    have := low e mem
    change x.ordinal.val-ed.base_ordinal.val = e.ordinal.val-ed.base_ordinal.val ↔ _
    omega
  rw [this]
  cases no : e.noname with
  | false =>
    have once : (named.map (·.ordinal.val)).Nodup := ((perm.map _).nodup_iff).mpr (h.rows.once.sublist (List.filter_sublist.map _))
    rw [alone once e (perm.symm.subset (List.mem_filter.mpr ⟨mem,by simp [no]⟩))]
    simp
  | true =>
    rw [List.filter_eq_nil_iff.mpr]
    · simp
    · intro x mx eq
      have is := unique h.rows.once (within x mx) mem (by simpa using eq)
      have := (List.mem_filter.mp (perm.subset mx)).2
      simp [is,no] at this

/-- **The loader finds the entries that the table was planned for, and nothing else.** An address inside the table would be read as a name, and
an address of zero as no export at all. -/
theorem table_reads {first : Bool} {exports : Slice Entry} {dll : Slice Std.U8} {repeats : Bool} {ed} {at_ : Places} {v} {buf} {rva : Std.U64}
    (inst : core.convert.AsRef (Slice Std.U8) (Slice Std.U8)) (plain : ∀ n, inst.as_ref n = ok n) (short : dll.val.length < 2^63)
    (checked : validate_strings exports dll = ok (.Ok ())) (planned : plan_inner first exports dll repeats = ok (.Ok ed))
    (found : addresses ed at_ = ok (.Ok v)) (written : encode inst ed rva v.deref = ok (.Ok buf))
    (once : repeats = false ∨ ((exports.val.filter fun e => !e.noname).map bytes).Nodup)
    (above : 0 < rva.val) (fits : rva.val+ed.size.val < 2^32)
    (outside : ∀ e ∈ exports.val, e.forwarder = none → ∀ a, place at_ (goal e) = some a →
      0 < a.val ∧ (a.val < rva.val ∨ rva.val+ed.size.val ≤ a.val)) :
    buf.val.length = ed.size.val ∧ ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw buf.val) → ∃ x, m.exports rva.val ed.size.val = .ok x ∧
      x.library = spelled dll.val ∧ ∀ o, o ∈ x.exports ↔ ∃ e ∈ exports.val, shown at_ e = o := by
  obtain ⟨clean,cleans⟩ := strings_ok checked
  have h := plan_ok short planned
  obtain ⟨a,b,c,laid⟩ := h.laid
  obtain ⟨len,leads⟩ := addresses_ok found
  -- The row of an entry.
  have row : ∀ e ∈ exports.val, ∀ g, ed.functions.val[e.ordinal.val-ed.base_ordinal.val]? = some (some g) → Stands g e →
      ExportTables.exportOf id ed v.val (some g,e.ordinal.val-ed.base_ordinal.val) = some (shown at_ e) := by
    intro e mem g there stands
    have low := h.rows.low e mem
    simp only [ExportTables.exportOf,Option.map_some,names_at h mem,shown]
    rw [show ed.base_ordinal.val+(e.ordinal.val-ed.base_ordinal.val) = e.ordinal.val by omega]
    have to_ := stands.leads
    cases d : g.destination with
    | Local t =>
      simp only [d] at to_
      obtain ⟨x,w,is,look,val⟩ := leads _ g t there d
      rw [to_.2,stands.named] at is
      simp only [to_.1,look,Option.map_some,Option.getD_some,goal,is,val]
    | Forward n off =>
      simp only [d] at to_
      obtain ⟨m,is,text⟩ := to_
      simp only [is,text]
  obtain ⟨named,perm,order,strict,is⟩ := h.names
  have ascending : named.Pairwise fun a b => spelled (bytes a) < spelled (bytes b) := by
    rcases once with no | once
    · exact strict no
    · have differ : (named.map bytes).Nodup := (perm.map _).nodup_iff.mpr once
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at differ
      exact (order.and differ).imp fun ⟨le,ne⟩ => Std.lt_of_le_of_ne (Std.not_lt.mp le) fun eq => ne (SpelledOrder.spelled_inj eq)
  have sound : ExportTables.Sound id rva.val ed v.deref.val := by
    rw [PeBytes.viewed]
    refine ⟨above,laid.directory,by rw [h.title]; exact clean,fun n mem => ?_,?_,fun g mem n off to_ => ?_,fun i g key there to_ => ?_⟩
    · obtain ⟨e,me,eq⟩ := List.mem_map.mp (is ▸ List.mem_map_of_mem (f := fun n : NamePlan (Slice Std.U8) => (n.name.val,n.ordinal_index.val)) mem)
      have me := (List.mem_filter.mp (perm.subset me)).1
      obtain ⟨g,there,_⟩ := h.rows.all e me
      obtain ⟨one,two⟩ := Prod.mk.inj eq
      refine ⟨by show Clean n.name.val; rw [← one]; exact (cleans e me).1,?_⟩
      rw [← two]; exact (List.getElem?_eq_some_iff.mp there).1
    · have : (ed.names.val.map fun n => spelled (id n.name).val) = named.map fun e => spelled (bytes e) := by
        have := congrArg (List.map fun p : List Std.U8 × Nat => spelled p.1) is
        simpa [List.map_map,Function.comp_def] using this
      rw [this]
      exact in_order (List.pairwise_map.mpr ascending)
    · obtain ⟨i,there⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨e,me,_,stands⟩ := h.rows.used i g there
      have := stands.leads
      simp only [to_] at this
      obtain ⟨m,is,text⟩ := this
      rw [text]; exact (cleans e me).2 m is
    · obtain ⟨x,w,is,look,val⟩ := leads i g key there to_
      obtain ⟨e,me,_,stands⟩ := h.rows.used i g there
      have own := stands.leads
      simp only [to_] at own
      rw [own.2,stands.named] at is
      have := outside e me own.1 x is
      exact ⟨w,look,by omega,by omega⟩
  obtain ⟨buf',run,size,reads⟩ := ExportTables.encode_reads id inst plain ed rva v.deref (by rw [PeBytes.viewed]; exact len) (laid_room laid fits)
    sound (laid_clear laid rva.val _)
  rw [written] at run; cases same run
  refine ⟨size,fun m holds => ⟨_,reads m holds,by simp only [ExportTables.exportsOf,h.title],fun o => ?_⟩⟩
  simp only [ExportTables.exportsOf,List.mem_filterMap,PeBytes.viewed]
  constructor
  · rintro ⟨⟨g,i⟩,mem,eq⟩
    have there := List.mem_zipIdx_iff_getElem?.mp mem
    cases g with
    | none => simp [ExportTables.exportOf] at eq
    | some g =>
      obtain ⟨e,me,at',stands⟩ := h.rows.used i g there
      have i_ : i = e.ordinal.val-ed.base_ordinal.val := by omega
      subst i_
      rw [row e me g there stands] at eq
      exact ⟨e,me,Option.some.inj eq⟩
  · rintro ⟨e,me,rfl⟩
    obtain ⟨g,there,stands⟩ := h.rows.all e me
    exact ⟨_,List.mem_zipIdx_iff_getElem?.mpr there,row e me g there stands⟩

/-! ## Rows of the claim -/

/-- An entry as PeLinkRows has it. -/
def row (e : Entry) : PeLink.Meaning.Row :=
  ⟨spelled (bytes e),e.noname,e.ordinal.val,match e.forwarder with
    | some n => .inl (spelled n.bytes.val)
    | none => .inr (spelled (goal e))⟩

/-- The addresses that the planner got for names. -/
def named (at_ : Places) (n : String) : Nat := ((at_.entries.find? fun e => decide (spelled e.1.bytes.val = n)).map (·.2.val)).getD 0

theorem shown_row (at_ : Places) (e : Entry) : shown at_ e = (row e).shown (named at_) := by
  have same_ : (fun f : bstr.bstring.BString × Std.U64 => decide (goal e = f.1.bytes.val)) = fun f => decide (spelled f.1.bytes.val = spelled (goal e)) := by
    funext f
    exact decide_eq_decide.mpr ⟨fun h => by rw [h],fun h => (SpelledOrder.spelled_inj h).symm⟩
  unfold shown row PeLink.Meaning.Row.shown named place
  cases e.forwarder with
  | some n => rfl
  | none => simp only [same_,Option.map_map]; rfl

/-- What the loader finds is what the rows say, as `exported_rows` of PeLinkExported wants it. -/
theorem found_rows {at_ : Places} {exports : List Entry} {found : List PeLink.Export} (h : ∀ o, o ∈ found ↔ ∃ e ∈ exports, shown at_ e = o) :
    ∀ o, o ∈ found ↔ ∃ r ∈ exports.map row, r.shown (named at_) = o := by
  intro o
  rw [h]
  constructor
  · rintro ⟨e,mem,rfl⟩
    exact ⟨_,List.mem_map_of_mem mem,(shown_row at_ e).symm⟩
  · rintro ⟨r,mem,rfl⟩
    obtain ⟨e,there,rfl⟩ := List.mem_map.mp mem
    exact ⟨e,there,shown_row at_ e⟩

#print axioms found_rows
#print axioms strings_ok
#print axioms addresses_ok
#print axioms table_reads
end ExportRead
