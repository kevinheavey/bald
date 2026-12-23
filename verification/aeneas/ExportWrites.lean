import ExportStore

/-! The writes of an export table in order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export
open PeBytes (raw)
open PeStore (store)
open PeParts
namespace ExportWrites
set_option linter.unusedSimpArgs false

section
variable {N : Type} (f : N → Slice Std.U8)

/-- What the address table holds for a function. `0` is an unused ordinal. -/
def value (rva : Nat) (addresses : List Std.U32) (p : Option (FunctionPlan N) × Nat) : Nat :=
  match p.1 with
  | none => 0
  | some g => match g.destination with
    | .Local _ => (addresses[p.2]?.map (·.val)).getD 0
    | .Forward _ off => rva+off.val

def stringParts (off : Nat) (text : List Std.U8) : List Part :=
  [⟨false,off,raw text,false⟩,⟨false,off+text.length,[0],true⟩]

def forwardParts (p : Option (FunctionPlan N)) : List Part :=
  match p with
  | none => []
  | some g => match g.destination with
    | .Local _ => []
    | .Forward n off => stringParts off.val n.bytes.val

def functionParts (rva eat : Nat) (addresses : List Std.U32) (p : Option (FunctionPlan N) × Nat) : List Part :=
  forwardParts p.1 ++ [⟨false,eat+p.2*4,PeLink.Tables.leBytes 4 (value rva addresses p),false⟩]

def nameParts (rva pointers ordinals : Nat) (p : NamePlan N × Nat) : List Part :=
  [⟨false,pointers+p.2*4,PeLink.Tables.leBytes 4 (rva+p.1.name_off.val),false⟩,
   ⟨false,ordinals+p.2*2,PeLink.Tables.leBytes 2 p.1.ordinal_index.val,false⟩] ++
  stringParts p.1.name_off.val (f p.1.name).val

def directoryParts (rva : Nat) (ed : Edata N) : List Part :=
  [⟨false,ed.dir_off.val+12,PeLink.Tables.leBytes 4 (rva+ed.dllname_off.val),false⟩,
   ⟨false,ed.dir_off.val+16,PeLink.Tables.leBytes 4 ed.base_ordinal.val,false⟩,
   ⟨false,ed.dir_off.val+20,PeLink.Tables.leBytes 4 ed.functions.val.length,false⟩,
   ⟨false,ed.dir_off.val+24,PeLink.Tables.leBytes 4 ed.names.val.length,false⟩,
   ⟨false,ed.dir_off.val+28,PeLink.Tables.leBytes 4 (rva+ed.eat_off.val),false⟩,
   ⟨false,ed.dir_off.val+32,PeLink.Tables.leBytes 4 (rva+ed.nameptr_off.val),false⟩,
   ⟨false,ed.dir_off.val+36,PeLink.Tables.leBytes 4 (rva+ed.ord_off.val),false⟩]

/-- The tables after the directory. -/
def tail (rva : Nat) (ed : Edata N) : List Part :=
  ed.names.val.zipIdx.flatMap (nameParts f rva ed.nameptr_off.val ed.ord_off.val) ++
    stringParts ed.dllname_off.val ed.dllname.bytes.val

def rows (rva : Nat) (ed : Edata N) (addresses : List Std.U32) : List Part :=
  ed.functions.val.zipIdx.flatMap (functionParts rva ed.eat_off.val addresses)

def table (rva : Nat) (ed : Edata N) (addresses : List Std.U32) : List Part :=
  directoryParts rva ed ++ (rows rva ed addresses ++ tail f rva ed)

/-- A string and its end are inside the table, at an address of 32 bits. -/
def StringRoom (size rva off : Nat) (text : List Std.U8) : Prop := off+text.length+1 ≤ size ∧ rva+off < 2^32

structure Room (rva : Nat) (ed : Edata N) : Prop where
  small : ed.size.val < 2^32
  functions_small : ed.functions.val.length < 2^32
  names_small : ed.names.val.length < 2^32
  directory : ed.dir_off.val+40 ≤ ed.size.val
  rows : ed.eat_off.val+ed.functions.val.length*4 ≤ ed.size.val ∧ rva+ed.eat_off.val < 2^32
  pointers : ed.nameptr_off.val+ed.names.val.length*4 ≤ ed.size.val ∧ rva+ed.nameptr_off.val < 2^32
  ordinals : ed.ord_off.val+ed.names.val.length*2 ≤ ed.size.val ∧ rva+ed.ord_off.val < 2^32
  library : StringRoom ed.size.val rva ed.dllname_off.val ed.dllname.bytes.val
  names : ∀ n ∈ ed.names.val, StringRoom ed.size.val rva n.name_off.val (f n.name).val
  forwards : ∀ g, some g ∈ ed.functions.val → ∀ n off, g.destination = .Forward n off →
    StringRoom ed.size.val rva off.val n.bytes.val

/-- The rest of the writer makes the writes `ps` in `buf`, or finds that the
table has no room. -/
def Did (R : Prop) (buf : List Std.U8) (ps : List Part) : core.result.Result (alloc.vec.Vec Std.U8) Fault → Prop
  | .Ok out => raw out.val = run into (raw buf) (written false ps) ∧ out.val.length = buf.length
  | .Err _ => ¬ R

theorem Did.after {R : Prop} {buf mid : List Std.U8} {ps qs : List Part}
    {r : core.result.Result (alloc.vec.Vec Std.U8) Fault}
    (first : raw mid = run into (raw buf) (written false ps)) (same : mid.length = buf.length) (h : Did R mid qs r) :
    Did R buf (ps ++ qs) r := by
  cases r with
  | Err e => exact h
  | Ok out => exact ⟨by rw [h.1,first,written_append,run_append],by rw [h.2,same]⟩

theorem names_run (inst : core.convert.AsRef N (Slice Std.U8)) (hf : ∀ n, inst.as_ref n = ok (f n))
    (ed : Edata N) (rva : Std.U64) (pointers ordinals : Std.Usize) (buf : alloc.vec.Vec Std.U8)
    (isp : pointers.val = ed.nameptr_off.val) (iso : ordinals.val = ed.ord_off.val)
    (roomp : pointers.val+ed.names.val.length*4 ≤ buf.val.length)
    (roomo : ordinals.val+ed.names.val.length*2 ≤ buf.val.length) (size : buf.val.length = ed.size.val) :
    ∃ r, encode_loop0_loop0 inst ⟨⟨ed.names.deref,0⟩,0#usize⟩ ed.dllname_off ed.dllname rva pointers ordinals buf = ok r ∧
      Did (Room f rva ed) buf.val (tail f rva ed) r := by
  have top : ed.names.val.length ≤ Std.Usize.max := ed.names.property
  have cap : buf.val.length ≤ Std.Usize.max := buf.property
  have view_ : ed.names.deref.val = ed.names.val := PeBytes.viewed _
  apply Straight.result
  unfold encode_loop0_loop0
  refine loop.spec_decr_nat (measure := fun x => ed.names.val.length-x.1.iter.i)
    (inv := fun x => x.1.iter.slice = ed.names.deref ∧ x.1.count.val = x.1.iter.i ∧ x.1.iter.i ≤ ed.names.val.length ∧
      x.2.val.length = buf.val.length ∧ raw x.2.val = run into (raw buf.val)
        (written false ((ed.names.val.zipIdx.take x.1.iter.i).flatMap (nameParts f rva ed.nameptr_off.val ed.ord_off.val))))
    _ _ _ ?_ ⟨rfl,rfl,Nat.zero_le _,rfl,rfl⟩
  rintro ⟨⟨⟨sl,i⟩,n⟩,b⟩ ⟨same,isn,high,len,are⟩
  simp only at same isn high len are
  subst same
  unfold encode_loop0_loop0.body
  by_cases more : i < ed.names.val.length
  · have more' : i < ed.names.deref.val.length := by rw [view_]; exact more
    obtain ⟨⟨op,⟨it,m⟩⟩,next,isop,isit,ism⟩ := Straight.result
      (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
        (core.iter.traits.iterator.IteratorSliceIter (NamePlan N)) ⟨⟨ed.names.deref,i⟩,n⟩ ed.names.deref.val[i]
        ⟨ed.names.deref,i+1⟩ (by simp [core.slice.iter.IteratorSliceIter.next,more']; rfl)
        (by change n.val+1 ≤ _; omega))
    simp only at isop isit ism
    subst isop isit
    generalize hp : ed.names.deref.val[i] = p at next
    have at_ : ed.names.val[i]? = some p := by
      rw [← hp,← view_]; exact List.getElem?_eq_getElem more'
    have mem : p ∈ ed.names.val := List.mem_of_getElem? at_
    have grown : ed.names.val.zipIdx.take (i+1) = ed.names.val.zipIdx.take i ++ [(p,i)] := by
      rw [List.take_add_one,List.getElem?_zipIdx,at_]; simp
    obtain ⟨a,mul,wmul,isa⟩ := Straight.timesSize n 4#usize (by change n.val*4 ≤ _; omega)
    replace isa : a.val = n.val*4 := isa
    obtain ⟨k,add,wadd,isk⟩ := Straight.plusSize pointers a (by omega)
    obtain ⟨a',mul',wmul',isa'⟩ := Straight.timesSize n 2#usize (by change n.val*2 ≤ _; omega)
    replace isa' : a'.val = n.val*2 := isa'
    obtain ⟨k',add',wadd',isk'⟩ := Straight.plusSize ordinals a' (by omega)
    obtain ⟨r,run1,post1⟩ := ExportStore.rva_ok rva p.name_off (toStr "name")
    simp only [next,bind_ok,uncurry_apply_pair,ExportStore.whole_mut,mul,wmul,lift,add,wadd,run1]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
      intro h
      have := (h.names p mem).2
      simp only at post1; omega
    | Ok v =>
    simp only at post1
    obtain ⟨b1,put1,are1,len1⟩ := ExportStore.put32 b.slice k v (by change _ ≤ b.val.length; omega)
    replace len1 : b1.val.length = b.val.length := len1
    obtain ⟨b2,put2,are2,len2⟩ := ExportStore.put16 b1 k' p.ordinal_index (by omega)
    obtain ⟨r,b3,put3,post3⟩ := ExportStore.string_ok b2 p.name_off (f p.name) (toStr "name")
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,put1,put2,ExportStore.whole_mut,uncurry_apply_pair,
      mul',wmul',add',wadd',alloc.vec.Vec.deref_mut,hf,put3]
    cases r with
    | Err e =>
      simp only [bind_ok,PeBytes.fails,WP.spec_ok]
      intro h
      have := (h.names p mem).1
      simp only at post3; omega
    | Ok u =>
    obtain ⟨are3,len3,_⟩ := post3
    simp only [bind_ok,WP.spec_ok]
    refine ⟨⟨trivial,by rw [ism,isn],by omega,by change b3.val.length = _; omega,?_⟩,by omega⟩
    rw [grown,List.flatMap_append,written_append,run_append,← are]
    change raw b3.val = _
    rw [are3,are2,are1,post1,isk,isk',isa,isa',isn,isp,iso]
    simp [nameParts,stringParts,written,run,into]
    rfl
  · have more' : ¬ i < ed.names.deref.val.length := by rw [view_]; exact more
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter (NamePlan N)) ⟨⟨ed.names.deref,i⟩,n⟩ =
          ok (none,⟨⟨ed.names.deref,i⟩,n⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,more']
    obtain ⟨r,b3,put3,post3⟩ := ExportStore.string_ok b.slice ed.dllname_off ed.dllname.bytes.deref (toStr "DLL name")
    rw [PeBytes.viewed] at post3
    simp only [next,bind_ok,uncurry_apply_pair,lift,alloc.vec.Vec.deref_mut,
      bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,put3]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
      intro h
      have := h.library.1
      change b.val.length < _ at post3; omega
    | Ok u =>
    obtain ⟨are3,len3,_⟩ := post3
    replace are3 : raw b3.val = store (raw b.val) _ _ := are3
    replace len3 : b3.val.length = b.val.length := len3
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WP.spec_ok]
    refine ⟨?_,by change b3.val.length = _; omega⟩
    change raw b3.val = _
    rw [List.take_of_length_le (by simp; omega)] at are
    rw [are3,are,tail,written_append,run_append]
    simp [stringParts,written,run,into]

theorem functions_run (inst : core.convert.AsRef N (Slice Std.U8)) (hf : ∀ n, inst.as_ref n = ok (f n))
    (ed : Edata N) (rva : Std.U64) (addresses : Slice Std.U32) (eat pointers ordinals : Std.Usize)
    (buf : alloc.vec.Vec Std.U8) (ise : eat.val = ed.eat_off.val)
    (isp : pointers.val = ed.nameptr_off.val) (iso : ordinals.val = ed.ord_off.val)
    (roome : eat.val+ed.functions.val.length*4 ≤ buf.val.length)
    (roomp : pointers.val+ed.names.val.length*4 ≤ buf.val.length)
    (roomo : ordinals.val+ed.names.val.length*2 ≤ buf.val.length) (size : buf.val.length = ed.size.val)
    (each : addresses.val.length = ed.functions.val.length) :
    ∃ r, encode_loop0 inst ⟨⟨ed.functions.deref,0⟩,0#usize⟩ ed.names ed.dllname_off ed.dllname rva addresses eat
        pointers ordinals buf = ok r ∧
      Did (Room f rva ed) buf.val (rows rva ed addresses.val ++ tail f rva ed) r := by
  have top : ed.functions.val.length ≤ Std.Usize.max := ed.functions.property
  have cap : buf.val.length ≤ Std.Usize.max := buf.property
  have view_ : ed.functions.deref.val = ed.functions.val := PeBytes.viewed _
  apply Straight.result
  unfold encode_loop0
  refine loop.spec_decr_nat (measure := fun x => ed.functions.val.length-x.1.iter.i)
    (inv := fun x => x.1.iter.slice = ed.functions.deref ∧ x.1.count.val = x.1.iter.i ∧
      x.1.iter.i ≤ ed.functions.val.length ∧ x.2.val.length = buf.val.length ∧ raw x.2.val = run into (raw buf.val)
        (written false ((ed.functions.val.zipIdx.take x.1.iter.i).flatMap (functionParts rva ed.eat_off.val addresses.val))))
    _ _ _ ?_ ⟨rfl,rfl,Nat.zero_le _,rfl,rfl⟩
  rintro ⟨⟨⟨sl,i⟩,n⟩,b⟩ ⟨same,isn,high,len,are⟩
  simp only at same isn high len are
  subst same
  unfold encode_loop0.body
  by_cases more : i < ed.functions.val.length
  · have more' : i < ed.functions.deref.val.length := by rw [view_]; exact more
    obtain ⟨⟨op,⟨it,m⟩⟩,next,isop,isit,ism⟩ := Straight.result
      (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
        (core.iter.traits.iterator.IteratorSliceIter (Option (FunctionPlan N))) ⟨⟨ed.functions.deref,i⟩,n⟩
        ed.functions.deref.val[i]
        ⟨ed.functions.deref,i+1⟩ (by simp [core.slice.iter.IteratorSliceIter.next,more']; rfl)
        (by change n.val+1 ≤ _; omega))
    simp only at isop isit ism
    subst isop isit
    generalize hp : ed.functions.deref.val[i] = p at next
    have at_ : ed.functions.val[i]? = some p := by
      rw [← hp,← view_]; exact List.getElem?_eq_getElem more'
    have mem : p ∈ ed.functions.val := List.mem_of_getElem? at_
    have grown : ed.functions.val.zipIdx.take (i+1) = ed.functions.val.zipIdx.take i ++ [(p,i)] := by
      rw [List.take_add_one,List.getElem?_zipIdx,at_]; simp
    obtain ⟨a,mul,wmul,isa⟩ := Straight.timesSize n 4#usize (by change n.val*4 ≤ _; omega)
    replace isa : a.val = n.val*4 := isa
    obtain ⟨k,add,wadd,isk⟩ := Straight.plusSize eat a (by omega)
    have room : k.val+4 ≤ buf.val.length := by omega
    simp only [next,bind_ok,uncurry_apply_pair]
    cases p with
    | none =>
      obtain ⟨b1,put1,are1,len1⟩ := ExportStore.put32 b.slice k 0#u32 (by change _ ≤ b.val.length; omega)
      replace len1 : b1.val.length = b.val.length := len1
      simp only [ExportStore.whole_mut,mul,wmul,lift,add,wadd,bind_ok,uncurry_apply_pair,put1,WP.spec_ok]
      refine ⟨⟨trivial,by rw [ism,isn],by omega,by change b1.val.length = _; omega,?_⟩,by omega⟩
      rw [grown,List.flatMap_append,written_append,run_append,← are]
      change raw b1.val = _
      rw [are1,isk,isa,isn,ise]
      simp [functionParts,forwardParts,value,written,run,into]
      rfl
    | some g =>
    cases dest : g.destination with
    | Local key =>
      have inside : n.val < addresses.val.length := by omega
      obtain ⟨v,read,isv⟩ := Straight.result (Slice.index_usize_spec addresses n inside)
      have found : addresses.val[i]? = some v := by
        rw [isv]; simp only [← isn]; exact List.getElem?_eq_getElem inside
      obtain ⟨b1,put1,are1,len1⟩ := ExportStore.put32 b.slice k v (by change _ ≤ b.val.length; omega)
      replace len1 : b1.val.length = b.val.length := len1
      simp only [dest,read,ExportStore.whole_mut,mul,wmul,lift,add,wadd,bind_ok,uncurry_apply_pair,put1,WP.spec_ok]
      refine ⟨⟨trivial,by rw [ism,isn],by omega,by change b1.val.length = _; omega,?_⟩,by omega⟩
      rw [grown,List.flatMap_append,written_append,run_append,← are]
      change raw b1.val = _
      rw [are1,isk,isa,isn,ise]
      simp [functionParts,forwardParts,value,dest,found,written,run,into]
      rfl
    | Forward target off =>
      obtain ⟨r,b3,put3,post3⟩ := ExportStore.string_ok b.slice off target.bytes.deref (toStr "forwarder")
      rw [PeBytes.viewed] at post3
      simp only [dest,bind_ok,uncurry_apply_pair,lift,alloc.vec.Vec.deref_mut,
        bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,put3]
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
        intro h
        have := (h.forwards g mem _ _ dest).1
        change b.val.length < _ at post3; omega
      | Ok u =>
      obtain ⟨are3,len3,_⟩ := post3
      replace are3 : raw b3.val = store (raw b.val) _ _ := are3
      replace len3 : b3.val.length = b.val.length := len3
      obtain ⟨r,run1,post1⟩ := ExportStore.rva_ok rva off (toStr "forwarder")
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run1]
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
        intro h
        have := (h.forwards g mem _ _ dest).2
        simp only at post1; omega
      | Ok v =>
      simp only at post1
      obtain ⟨b1,put1,are1,len1⟩ := ExportStore.put32 b3 k v (by omega)
      simp only [core.result.Result.Insts.CoreOpsTry.branch,ExportStore.whole_mut,mul,wmul,lift,add,wadd,bind_ok,
        uncurry_apply_pair,put1,WP.spec_ok]
      refine ⟨⟨trivial,by rw [ism,isn],by omega,by change b1.val.length = _; omega,?_⟩,by omega⟩
      rw [grown,List.flatMap_append,written_append,run_append,← are]
      change raw b1.val = _
      rw [are1,are3,post1,isk,isa,isn,ise]
      simp [functionParts,forwardParts,stringParts,value,dest,written,run,into]
  · have more' : ¬ i < ed.functions.deref.val.length := by rw [view_]; exact more
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter (Option (FunctionPlan N))) ⟨⟨ed.functions.deref,i⟩,n⟩ =
          ok (none,⟨⟨ed.functions.deref,i⟩,n⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,more']
    have slice : core.slice.Slice.iter ed.names.deref = ok ⟨ed.names.deref,0⟩ := rfl
    have number (i : core.slice.iter.Iter (NamePlan N)) : core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter (NamePlan N)) i = ok ⟨i,0#usize⟩ := rfl
    obtain ⟨r,go,post⟩ := names_run f inst hf ed rva pointers ordinals b isp iso (by omega) (by omega) (by omega)
    simp only [next,bind_ok,uncurry_apply_pair,slice,number,go,WP.spec_ok]
    rw [List.take_of_length_le (by simp; omega)] at are
    exact Did.after are len post

#print axioms names_run
#print axioms functions_run

end
end ExportWrites
