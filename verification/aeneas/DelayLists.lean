import DelayRead
import PeLinkTablesUnwind

/-! The resolvers' rows in the exception directory, and the fields that the
loader has to move with the image. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeLink.Tables (leBytes)
open PeParts DelayStore DelayCode DelayWrites
namespace DelayLists
set_option linter.unusedSimpArgs false

abbrev Did (A : Type) := core.result.Result Unit write.Fault × alloc.vec.Vec A

/-- A step runs if the list has room for `add`, and if it reports no error,
adds exactly that. `view` gives the meaning of an item. -/
def Adds {A B : Type} (view : A → B) (m : Result (Did A)) (old : alloc.vec.Vec A) (add : List B) (facts : Prop) : Prop :=
  old.val.length+add.length ≤ Std.Usize.max → ∃ r out, m = ok (r,out) ∧ out.val.length ≤ old.val.length+add.length ∧
    (r = .Ok () → out.val.map view = old.val.map view ++ add ∧ facts)

section
variable {A B : Type} {view : A → B}

theorem Adds.done (old : alloc.vec.Vec A) {p : Prop} (h : p) : Adds view (ok (.Ok (),old)) old [] p :=
  fun _ => ⟨_,_,rfl,by omega,fun _ => ⟨by simp,h⟩⟩

theorem Adds.with {m : Result (Did A)} {old : alloc.vec.Vec A} {x y : List B} {p q : Prop} (h : Adds view m old x p)
    (same : x = y) (imp : p → q) : Adds view m old y q := by
  subst same
  intro room
  obtain ⟨r,out,go,len,post⟩ := h room
  exact ⟨r,out,go,len,fun o => ⟨(post o).1,imp (post o).2⟩⟩

theorem loop_adds {T C : Type} {body : T → Result (ControlFlow T (Did A))} {add : C × Nat → List B}
    {facts : C × Nat → Prop} (at_ : List C → Nat → T → alloc.vec.Vec A → Prop)
    (last : ∀ k s v, at_ [] k s v → body s = ok (.done (.Ok (),v)))
    (turn : ∀ x xs k s v, at_ (x::xs) k s v → v.val.length+(add (x,k)).length ≤ Std.Usize.max →
      (∃ s' v', body s = ok (.cont s') ∧ at_ xs (k+1) s' v' ∧ v'.val.map view = v.val.map view ++ add (x,k) ∧ facts (x,k)) ∨
      ∃ e v', body s = ok (.done (.Err e,v')) ∧ v'.val.length ≤ v.val.length+(add (x,k)).length) :
    ∀ xs k s v, at_ xs k s v →
      Adds view (loop body s) v ((xs.zipIdx k).flatMap add) (∀ x ∈ xs.zipIdx k, facts x) := by
  intro xs
  induction xs with
  | nil =>
    intro k s v h _
    rw [loop,last k s v h]
    simp only [bind_ok]
    exact ⟨_,_,rfl,by omega,fun _ => ⟨by simp,by simp⟩⟩
  | cons x xs ih =>
    intro k s v h room
    rw [loop]
    simp only [List.zipIdx_cons,List.flatMap_cons,List.forall_mem_cons,List.length_append] at room ⊢
    rcases turn x xs k s v h (by omega) with ⟨s',v',go,good,are,fact⟩ | ⟨e,v',go,len⟩
    · have len := congrArg List.length are
      simp only [List.length_append,List.length_map] at len
      rw [go]
      simp only [bind_ok]
      obtain ⟨r,out,run,size,post⟩ := ih (k+1) s' v' good (by omega)
      refine ⟨r,out,run,by omega,fun ok_ => ?_⟩
      obtain ⟨a,b⟩ := post ok_
      exact ⟨by rw [a,are,List.append_assoc],fact,b⟩
    · rw [go]
      simp only [bind_ok]
      exact ⟨_,_,rfl,by omega,nofun⟩

end

/-- `let v = sum(a, b)?;` where the list is `old`. -/
macro "sums' " a:term:max b:term:max " as " v:ident is:ident : tactic => `(tactic| (
  obtain ⟨r,go,post⟩ := sum_ok $a $b
  simp only [go,bind_ok]
  rcases r with $v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    first | exact ⟨_,_,rfl,by first | omega | (simp only [PeLink.Tables.leBytes_length] at *; omega),nofun⟩ |
      exact .inr ⟨_,_,rfl,by omega⟩
  have $is := post _ rfl
  clear post go
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]))

/-- `step?;` before another step, given the room for it. -/
macro "adds " h:term " as " b:ident len:ident are:ident fact:ident : tactic => `(tactic| (
  obtain ⟨r,$b,go,$len,post⟩ := $h
  simp only [go,bind_ok,uncurry_apply_pair]
  rcases r with u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    first | exact ⟨_,_,rfl,by first | omega | (simp only [PeLink.Tables.leBytes_length] at *; omega),nofun⟩ |
      exact .inr ⟨_,_,rfl,by omega⟩
  obtain ⟨$are,$fact⟩ := post rfl
  clear post go
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]))

/-! Exception rows. -/

/-- A byte as the reference has it. -/
def byte : Std.U8 → UInt8 := fun b => ⟨b.bv⟩

theorem push_adds (old : alloc.vec.Vec Std.U8) (v : Std.U64) :
    Adds byte (write.push32 old v) old (leBytes 4 v.val) (v.val < 2^32) := by
  intro room
  rw [PeLink.Tables.leBytes_length] at room ⊢
  obtain ⟨r,go,fits,wide⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  unfold write.push32
  simp only [go,bind_ok]
  cases r with
  | Err e => exact ⟨_,_,rfl,by omega,nofun⟩
  | Ok n =>
    have small : v.val < 2^32 := by
      by_contra far
      exact absurd (wide (by scalar_tac)) nofun
    obtain ⟨m,same,is⟩ := fits (by scalar_tac)
    cases same
    obtain ⟨out,put,are⟩ := PeBytes.extend old (core.num.U32.to_le_bytes n).to_slice (by simpa [Array.to_slice] using room)
    simp only [lift,bind_ok,put]
    refine ⟨_,_,rfl,?_,fun _ => ⟨?_,small⟩⟩
    · rw [are]; simp [Array.to_slice]
    · change raw out.val = raw old.val ++ _
      rw [are,PeBytes.raw_append,PeBytes.whole,PeBytes.raw32,is]

/-- Bytes of a resolver. -/
def resolverSize : Machine → Nat | .I386 => 17 | .Amd64 => 119 | .Arm64 => 116

/-- A resolver's row. x86 has none. -/
def rowOf (machine : Machine) (places : write.Places) (d : Dll) : PeLink.Unwind :=
  ⟨places.text.val+d.resolver.val,places.text.val+d.resolver.val+resolverSize machine,places.xdata.val,false⟩

def rowBytes (machine : Machine) (places : write.Places) (d : Dll) : List UInt8 :=
  match machine with
  | .I386 => []
  | .Amd64 => PeLink.Tables.unwindBytes .x64 (rowOf machine places d)
  | .Arm64 => PeLink.Tables.unwindBytes .arm64 (rowOf machine places d)

/-- The row's addresses fit. -/
def RowsFit (machine : Machine) (places : write.Places) (d : Dll) : Prop :=
  machine ≠ .I386 → (rowOf machine places d).start < 2^32 ∧ (rowOf machine places d).data < 2^32 ∧
    (machine = .Amd64 → (rowOf machine places d).stop < 2^32)

theorem unwind_row_adds (old : alloc.vec.Vec Std.U8) (d : Dll) (places : write.Places) (machine : Machine) :
    Adds byte (write.unwind_row old d places machine) old (rowBytes machine places d) (RowsFit machine places d) := by
  intro room
  unfold write.unwind_row
  cases machine with
  | I386 =>
    sums' places.text d.resolver as s iss
    exact ⟨_,_,rfl,by omega,fun _ => ⟨by simp [rowBytes],fun h => absurd rfl h⟩⟩
  | Amd64 =>
    simp only [rowBytes,rowOf,PeLink.Tables.unwindBytes,resolverSize,List.length_append,PeLink.Tables.leBytes_length] at room ⊢
    sums' places.text d.resolver as s iss
    adds (push_adds old s (by simp; omega)) as v1 len1 are1 fact1
    simp only [PeLink.Tables.leBytes_length] at len1
    have size : (UScalar.cast .U64 x86.RESOLVER.to_slice.len).val = 119 := by
      rw [PeParts.widen]; simp [Array.to_slice]
    simp only [lift,bind_ok]
    sums' s (UScalar.cast .U64 x86.RESOLVER.to_slice.len) as e ise
    adds (push_adds v1 e (by simp; omega)) as v2 len2 are2 fact2
    simp only [PeLink.Tables.leBytes_length] at len2
    obtain ⟨r,out,go,len,post⟩ := push_adds v2 places.xdata (by simp; omega)
    simp only [PeLink.Tables.leBytes_length] at len
    refine ⟨r,out,go,by omega,fun ok_ => ?_⟩
    obtain ⟨are,fact⟩ := post ok_
    rw [size,iss] at ise
    rw [iss] at are1 fact1
    rw [ise] at are2 fact2
    exact ⟨by rw [are,are2,are1]; simp only [List.append_assoc],fun _ => ⟨fact1,fact,fun _ => fact2⟩⟩
  | Arm64 =>
    simp only [rowBytes,rowOf,PeLink.Tables.unwindBytes,resolverSize,List.length_append,PeLink.Tables.leBytes_length] at room ⊢
    sums' places.text d.resolver as s iss
    adds (push_adds old s (by simp; omega)) as v1 len1 are1 fact1
    simp only [PeLink.Tables.leBytes_length] at len1
    obtain ⟨r,out,go,len,post⟩ := push_adds v1 places.xdata (by simp; omega)
    simp only [PeLink.Tables.leBytes_length] at len
    refine ⟨r,out,go,by omega,fun ok_ => ?_⟩
    obtain ⟨are,fact⟩ := post ok_
    rw [iss] at are1 fact1
    exact ⟨by rw [are,are1]; simp only [List.append_assoc],fun _ => ⟨fact1,fact,nofun⟩⟩

/-- The exception rows of the resolvers are the reference linker's. -/
theorem unwind_adds (old : alloc.vec.Vec Std.U8) (dlls : Slice Dll) (places : write.Places) (machine : Machine) :
    Adds byte (write.unwind old dlls places machine) old (dlls.val.flatMap (rowBytes machine places))
      (∀ d ∈ dlls.val, RowsFit machine places d) := by
  simp only [write.unwind,iter_slice,bind_ok]
  unfold write.unwind_loop
  refine (loop_adds (T := core.slice.iter.Iter Dll × alloc.vec.Vec Std.U8) (add := fun p => rowBytes machine places p.1)
    (facts := fun p => RowsFit machine places p.1) (fun xs _ s v => Ahead s.1 xs ∧ s.2 = v) ?_ ?_ dlls.val 0 (⟨dlls,0⟩,old) old
    ⟨rfl,rfl⟩).with (over ..) over_all
  · rintro k ⟨it,v'⟩ v ⟨ahead,rfl⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.unwind_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro d xs k ⟨it,v'⟩ v ⟨ahead,rfl⟩ room
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only [write.unwind_loop.body,go,bind_ok,uncurry_apply_pair]
    adds (unwind_row_adds v' d places machine room) as v1 len1 are1 fact1
    exact .inl ⟨_,v1,rfl,⟨ahead',rfl⟩,are1,fact1⟩

/-- The rows are the exception directory that the reference linker writes
for the same functions, which it reads back with `read_unwind`. -/
theorem unwind_refines {machine : Machine} {places : write.Places} {dlls : Slice Dll} {old out : alloc.vec.Vec Std.U8}
    (rows : machine ≠ .I386) (address : Nat) (aligned : address%4 = 0) (record : places.xdata.val%4 = 0)
    (order : PeLink.Tables.unwindOrdered (dlls.val.map (rowOf machine places)) = true)
    (fresh : old.val = []) (room : (dlls.val.flatMap (rowBytes machine places)).length ≤ Std.Usize.max)
    (run : write.unwind old dlls places machine = ok (.Ok (),out)) :
    PeLink.Tables.writeUnwind (DelayRead.reference machine) address (dlls.val.map (rowOf machine places)) =
      .ok ⟨(address,(raw out.val).length),[.ofList address (raw out.val)]⟩ := by
  obtain ⟨r,out',go,_,post⟩ := unwind_adds old dlls places machine (by rw [fresh]; simpa using room)
  obtain ⟨rfl,rfl⟩ : r = .Ok () ∧ out' = out := by
    rw [run] at go; simp only [ok.injEq,Prod.mk.injEq] at go; exact ⟨go.1.symm,go.2.symm⟩
  obtain ⟨are,fits⟩ := post rfl
  have are : raw out'.val = (dlls.val.map (rowOf machine places)).flatMap (PeLink.Tables.unwindBytes (DelayRead.reference machine)) := by
    change raw out'.val = _ at are
    rw [are,fresh,List.flatMap_map]
    cases machine with
    | I386 => exact absurd rfl rows
    | Amd64 | Arm64 => rfl
  have valid : ∀ x ∈ dlls.val.map (rowOf machine places), PeLink.Unwind.valid (DelayRead.reference machine) x = true := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b,c⟩ := fits d hd rows
    cases machine with
    | I386 => exact absurd rfl rows
    | Amd64 =>
      have c := c rfl
      simp only [PeLink.Unwind.valid,DelayRead.reference,a,b,c,show (rowOf .Amd64 places d).data%4 = 0 from record,
        show (rowOf .Amd64 places d).packed = false from rfl]
      simp
    | Arm64 =>
      simp only [PeLink.Unwind.valid,DelayRead.reference,a,b,show (rowOf .Arm64 places d).data%4 = 0 from record,
        show (rowOf .Arm64 places d).packed = false from rfl]
      simp
  have all (f : PeLink.Unwind → String) : PeLink.Tables.each (dlls.val.map (rowOf machine places))
      (PeLink.Unwind.valid (DelayRead.reference machine)) f = .ok () := by
    unfold PeLink.Tables.each
    rw [List.find?_eq_none.mpr (fun x hx => by simp [valid x hx])]
  simp [PeLink.Tables.writeUnwind,are,order,aligned,CoreLink.require,all,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-! Base relocations, with IMAGE_REL_BASED_HIGHLOW = 3 and DIR64 = 10. -/

def site (p : Std.U64 × Std.U16) : Nat × Nat := (p.1.val,p.2.val)

def kindOf : Machine → Nat | .I386 => 3 | _ => 10

/-- Pointers from `first` on, one for each import. -/
def pointers (machine : Machine) (first : Nat) (p : Import × Nat) : List (Nat × Nat) :=
  [(first+p.2*width machine,kindOf machine)]

theorem moved_stubs_adds (old : alloc.vec.Vec (Std.U64 × Std.U16)) (first : Std.U64) (d : Dll) (machine : Machine) :
    Adds site (write.moved_stubs old first d machine) old (d.imports.val.zipIdx.flatMap (pointers machine first.val)) True := by
  have kind : ∃ n : Std.U16, (match machine with
      | .I386 => ok bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW
      | .Amd64 => ok bald_pe_write_plan.IMAGE_REL_BASED_DIR64
      | .Arm64 => ok bald_pe_write_plan.IMAGE_REL_BASED_DIR64) = ok n ∧ n.val = kindOf machine := by
    cases machine
    · exact ⟨_,rfl,by rw [bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW]; rfl⟩
    all_goals exact ⟨_,rfl,by rw [bald_pe_write_plan.IMAGE_REL_BASED_DIR64]; rfl⟩
  obtain ⟨n,gon,isn⟩ := kind
  rw [show write.moved_stubs old first d machine = write.moved_stubs_loop ⟨d.imports.deref,0⟩ old machine first n from
    (Straight.pass gon _).trans (by simp only [iter_vec,bind_ok])]
  unfold write.moved_stubs_loop
  refine (loop_adds (T := core.slice.iter.Iter Import × alloc.vec.Vec (Std.U64 × Std.U16) × Std.U64)
    (add := pointers machine first.val) (facts := fun _ => True)
    (fun xs k s v => Ahead s.1 xs ∧ s.2.1 = v ∧ s.2.2.val = first.val+k*width machine) ?_ ?_ d.imports.val 0
    (⟨d.imports.deref,0⟩,old,first) old ⟨by simp [Ahead,alloc.vec.Vec.deref],rfl,by simp⟩).with rfl fun _ => trivial
  · rintro k ⟨it,v',a⟩ v ⟨ahead,rfl,isa⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.moved_stubs_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro i xs k ⟨it,v',a⟩ v ⟨ahead,rfl,isa⟩ room
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only [pointers,List.length_cons,List.length_nil] at room ⊢
    simp only at isa
    simp only [write.moved_stubs_loop.body,go,bind_ok,uncurry_apply_pair]
    obtain ⟨v1,push,are⟩ := Straight.result (alloc.vec.Vec.push_spec v' (a,n) (by scalar_tac))
    obtain ⟨w,gow,isw⟩ := width_ok machine
    have len : v1.val.length = v'.val.length+1 := by rw [are]; simp
    simp only [push,gow,bind_ok]
    sums' a w as a' isa'
    refine .inl ⟨_,v1,rfl,⟨ahead',rfl,?_⟩,?_,trivial⟩
    · simp only [isa',isa,isw,Nat.add_mul]; omega
    · rw [are]; simp [site,isa,isn]

/-- The addresses in x86 code: a resolver's descriptor, and a thunk's slot. -/
def codeSites (machine : Machine) (places : write.Places) (d : Dll) : List (Nat × Nat) :=
  match machine with
  | .I386 => (places.text.val+(d.resolver.val+4),3) :: d.imports.val.map fun i => (places.text.val+(i.thunk.val+1),3)
  | _ => []

theorem moved_code_adds (old : alloc.vec.Vec (Std.U64 × Std.U16)) (d : Dll) (places : write.Places) (machine : Machine) :
    Adds site (write.moved_code old d places machine) old (codeSites machine places d) True := by
  intro room
  unfold write.moved_code
  cases machine with
  | Amd64 | Arm64 => exact Adds.done old trivial room
  | I386 =>
    simp only [codeSites,List.length_cons] at room ⊢
    sums' d.resolver x86.MERGE_DESCRIPTOR as a isa
    sums' places.text a as b isb
    have isa : a.val = d.resolver.val+4 := by rw [isa,x86.MERGE_DESCRIPTOR]; rfl
    have three : bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW.val = 3 := by rw [bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW]; rfl
    obtain ⟨v1,push,are⟩ := Straight.result (alloc.vec.Vec.push_spec old (b,bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW) (by scalar_tac))
    have len : v1.val.length = old.val.length+1 := by rw [are]; simp
    simp only [push,iter_vec,bind_ok]
    unfold write.moved_code_loop
    have whole : (d.imports.val.zipIdx.flatMap fun p : Import × Nat => [(places.text.val+(p.1.thunk.val+1),3)]) =
        d.imports.val.map fun i => (places.text.val+(i.thunk.val+1),3) :=
      (over d.imports.val (fun i : Import => [(places.text.val+(i.thunk.val+1),3)]) 0).trans List.map_eq_flatMap.symm
    obtain ⟨r,out,go,size,post⟩ := (loop_adds (view := site) (T := core.slice.iter.Iter Import × alloc.vec.Vec (Std.U64 × Std.U16))
      (add := fun p : Import × Nat => [(places.text.val+(p.1.thunk.val+1),3)]) (facts := fun _ => True)
      (body := fun s => write.moved_code_loop.body places.text s.1 s.2) (fun xs _ s v => Ahead s.1 xs ∧ s.2 = v) (by
        rintro k ⟨it,v'⟩ v ⟨ahead,rfl⟩
        obtain ⟨it',go⟩ := next_none ahead
        simp only [write.moved_code_loop.body,go,bind_ok,uncurry_apply_pair]) (by
        rintro i xs k ⟨it,v'⟩ v ⟨ahead,rfl⟩ room
        obtain ⟨it',go,ahead'⟩ := next_some ahead
        simp only [List.length_cons,List.length_nil] at room ⊢
        simp only [write.moved_code_loop.body,go,bind_ok,uncurry_apply_pair]
        sums' i.thunk 1#u64 as c isc
        sums' places.text c as e ise
        have isc : c.val = i.thunk.val+1 := isc
        obtain ⟨v2,push,are⟩ := Straight.result (alloc.vec.Vec.push_spec v' (e,bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW) (by scalar_tac))
        simp only [push,bind_ok]
        exact .inl ⟨_,v2,rfl,⟨ahead',rfl⟩,by rw [are]; simp [site,ise,isc,three],trivial⟩)
      d.imports.val 0 (⟨d.imports.deref,0⟩,v1) v1 ⟨by simp [Ahead,alloc.vec.Vec.deref],rfl⟩) (by rw [whole]; omega)
    rw [whole] at size post
    refine ⟨r,out,go,by omega,fun ok_ => ⟨?_,trivial⟩⟩
    rw [(post ok_).1,are]; simp [site,isb,isa,three]

/-- Every address in what is written for a library: code, slots and their copy. -/
def sitesOf (machine : Machine) (places : write.Places) (d : Dll) : List (Nat × Nat) :=
  codeSites machine places d ++ (d.imports.val.zipIdx.flatMap (pointers machine (places.writable.val+d.iat.val)) ++
    match d.unload with
    | none => []
    | some first => d.imports.val.zipIdx.flatMap (pointers machine (places.data.val+first.val)))

theorem moved_unload_adds (old : alloc.vec.Vec (Std.U64 × Std.U16)) (d : Dll) (places : write.Places) (machine : Machine) :
    Adds site (write.moved_unload old d places machine) old (match d.unload with
      | none => []
      | some first => d.imports.val.zipIdx.flatMap (pointers machine (places.data.val+first.val))) True := by
  intro room
  unfold write.moved_unload
  cases h : d.unload with
  | none => exact ⟨_,_,rfl,by omega,fun _ => ⟨by simp,trivial⟩⟩
  | some first =>
    simp only [h] at room ⊢
    sums' places.data first as a isa
    rw [← isa] at room ⊢
    exact moved_stubs_adds old a d machine room

/-- The loader learns of exactly the fields that hold an address. -/
theorem moved_adds (old : alloc.vec.Vec (Std.U64 × Std.U16)) (dlls : Slice Dll) (places : write.Places) (machine : Machine) :
    Adds site (write.moved old dlls places machine) old (dlls.val.flatMap (sitesOf machine places)) True := by
  simp only [write.moved,iter_slice,bind_ok]
  unfold write.moved_loop
  refine (loop_adds (T := core.slice.iter.Iter Dll × alloc.vec.Vec (Std.U64 × Std.U16)) (add := fun p => sitesOf machine places p.1)
    (facts := fun _ => True) (fun xs _ s v => Ahead s.1 xs ∧ s.2 = v) ?_ ?_ dlls.val 0 (⟨dlls,0⟩,old) old
    ⟨rfl,rfl⟩).with (over ..) fun _ => trivial
  · rintro k ⟨it,v'⟩ v ⟨ahead,rfl⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.moved_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro d xs k ⟨it,v'⟩ v ⟨ahead,rfl⟩ room
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only [sitesOf,List.length_append] at room ⊢
    simp only [write.moved_loop.body,go,bind_ok,uncurry_apply_pair]
    adds (moved_code_adds v' d places machine (by omega)) as v1 len1 are1 fact1
    sums' places.writable d.iat as a isa
    rw [← isa] at room ⊢
    adds (moved_stubs_adds v1 a d machine (by omega)) as v2 len2 are2 fact2
    adds (moved_unload_adds v2 d places machine (by omega)) as v3 len3 are3 fact3
    exact .inl ⟨_,v3,rfl,⟨ahead',rfl⟩,by rw [are3,are2,are1]; simp only [List.append_assoc],trivial⟩

#print axioms unwind_row_adds
#print axioms unwind_refines
#print axioms moved_code_adds
#print axioms moved_adds

end DelayLists
