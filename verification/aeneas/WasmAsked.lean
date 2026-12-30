import WasmArchiveReplay
import WasmAskedFor
import PartialLoop

/-! The names that a command asks for after its inputs (`bald_wasm_archive_replay::asked`): their numbers, in wasm-ld's order. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_replay bald_wasm_archive_rounds.bald_wasm_names ParseRun
open WasmNamed (Made Spells Reads Hash At Table Name index_vec index_slice)
open WasmAskedFor
namespace WasmAsked
variable {σ : Type} [bald_wasm_archive_replay.Foreign σ] [bald_wasm_archive_replay.Calls σ]

theorem looked {n : names.Names} {z : Str} {h : Std.U64} {l : Table} {o}
    (run : hashbrown_1.table.HashTable.find.find bald_wasm_archive_replay.bald_wasm_names.names.Names.find.closure.Insts.CoreOpsFunctionFnMutTupleShared5EntryBool h l (n,z) = ok o) :
    match o with
    | some e => Spells n e.id.val z
    | none => ∀ e, (h,e) ∈ l → ¬Spells n e.id.val z := by
  induction l with
  | nil => cases same run; simp
  | cons x rest ih =>
    obtain ⟨k,x⟩ := x
    let closure := bald_wasm_archive_replay.bald_wasm_names.names.Names.find.closure.Insts.CoreOpsFunctionFnMutTupleShared5EntryBool
    change (if k = h then do
        let (hit,state) ← closure.call_mut (n,z) x
        if hit then ok (some x) else hashbrown_1.table.HashTable.find.find closure h rest state
      else hashbrown_1.table.HashTable.find.find closure h rest (n,z)) = ok o at run
    rcases tested run with ⟨rfl,run⟩ | ⟨other,run⟩
    · obtain ⟨⟨hit,again⟩,call,run⟩ := bind_ok.mp run
      obtain ⟨c,got,call⟩ := bind_ok.mp call
      obtain ⟨y,read,call⟩ := bind_ok.mp call
      obtain ⟨b,eq,call⟩ := bind_ok.mp call
      cases same call
      have eq := same eq
      have got := index_vec got
      rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
      · cases same run
        rw [yes] at eq
        have eq : y = z := of_decide_eq_true eq
        exact ⟨c,got,eq ▸ read⟩
      · have ih := ih run
        cases o with
        | some e => exact ih
        | none =>
          intro e m
          rcases List.mem_cons.mp m with m | m
          · cases m
            rintro ⟨d,at_,reads⟩
            rw [got] at at_; cases at_
            cases Reads.one read reads
            apply no; rw [← eq]; simp
          · exact ih e m
    · have ih := ih run
      cases o with
      | some e => exact ih
      | none =>
        intro e m
        rcases List.mem_cons.mp m with m | m
        · cases m; exact absurd rfl other
        · exact ih e m

/-- **`find` gives the number of a name, and none only if it has none.** -/
theorem number_found {n : names.Names} {z : Str} {o} (made : Made n) (run : bald_wasm_archive_replay.bald_wasm_names.names.Names.find n z = ok o) : Numbered n (o.map (·.val)) z := by
  unfold bald_wasm_archive_replay.bald_wasm_names.names.Names.find at run
  obtain ⟨s,bytes,run⟩ := bind_ok.mp run
  obtain ⟨h,hash,run⟩ := bind_ok.mp run
  obtain ⟨l,table,run⟩ := bind_ok.mp run
  obtain ⟨o',found,run⟩ := bind_ok.mp run
  have here : At n.table h l := by
    cases t : n.table with
    | Single table' => rw [t] at table; cases same table; exact WasmNamed.at_single.mpr rfl
    | Sharded ts =>
      rw [t] at table
      obtain ⟨j,slot,table⟩ := bind_ok.mp table
      exact WasmNamed.at_sharded.mpr ⟨j,slot,index_slice.mp table⟩
  have found := looked found
  cases o' with
  | some e =>
    simp only [core.option.Option.map] at run
    obtain ⟨i,e_,run⟩ := bind_ok.mp run
    cases same e_; cases same run
    exact found
  | none =>
    cases same run
    intro i spells
    obtain ⟨k,m,e,hash',there,mem,rfl⟩ := made.listed i z spells
    cases Hash.one ⟨s,bytes,hash⟩ hash'
    have : m = l := by
      cases t : n.table with
      | Single table' => rw [t] at here there; rw [WasmNamed.at_single.mp here,WasmNamed.at_single.mp there]
      | Sharded ts =>
        rw [t] at here there
        obtain ⟨j,a,b⟩ := WasmNamed.at_sharded.mp here
        obtain ⟨j',a',b'⟩ := WasmNamed.at_sharded.mp there
        cases same (a.symm.trans a')
        exact Option.some.inj (b'.symm.trans b)
    subst this
    exact found e mem spells

theorem note_exact {n : names.Names} {z : Str} {known known' : alloc.vec.Vec Std.Usize} (made : Made n) (run : note n z known = ok known') :
    ∃ more, known'.val.map (·.val) = known.val.map (·.val) ++ more ∧ Asked n [z] more := by
  unfold note at run
  obtain ⟨o,find,run⟩ := bind_ok.mp run
  have number := number_found made find
  cases o with
  | none => cases same run; exact ⟨[],by simp,[none],.cons number .nil,rfl⟩
  | some i => exact ⟨[i.val],by rw [WasmNamed.push_exact run]; simp,[some i.val],.cons number .nil,rfl⟩

abbrev text := alloc.string.String.Insts.CoreOpsDerefDerefStr.deref

theorem undefined_exact {n : names.Names} (made : Made n) {it : core.slice.iter.Iter String} {known known' : alloc.vec.Vec Std.Usize} (first : it.i = 0)
    (run : asked_loop0 it n.table n.values known = ok known') :
    ∃ zs more, List.Forall₂ (fun s z => text s = ok z) it.slice.val zs ∧ known'.val.map (·.val) = known.val.map (·.val) ++ more ∧ Asked n zs more := by
  refine PartialLoop.returns (inv := fun x : core.slice.iter.Iter String × alloc.vec.Vec Std.Usize => x.1.slice = it.slice ∧ ∃ zs more,
      List.Forall₂ (fun s z => text s = ok z) (it.slice.val.take x.1.i) zs ∧ x.2.val.map (·.val) = known.val.map (·.val) ++ more ∧ Asked n zs more)
    (post := fun out => ∃ zs more, List.Forall₂ (fun s z => text s = ok z) it.slice.val zs ∧ out.val.map (·.val) = known.val.map (·.val) ++ more ∧ Asked n zs more) ?_
    ⟨rfl,[],[],by rw [first]; exact .nil,by simp,[],.nil,rfl⟩ run
  rintro ⟨i,k⟩ r ⟨slice,zs,more,a,b,c⟩ one
  simp only at slice a b one
  unfold asked_loop0.body at one
  obtain ⟨⟨o,i'⟩,step,one⟩ := bind_ok.mp one
  obtain ⟨same_,none_,some_⟩ := PartialLoop.next_element _ step
  cases o with
  | none =>
    cases same one
    have := (none_ rfl).1
    rw [slice] at this
    exact ⟨zs,more,by rwa [List.take_of_length_le this] at a,b,c⟩
  | some s =>
    obtain ⟨z,deref,one⟩ := bind_ok.mp one
    obtain ⟨k',noted,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨at_,next⟩ := some_ s rfl
    simp only at same_ next
    rw [slice] at at_ same_
    obtain ⟨more',d,e⟩ := note_exact made noted
    refine ⟨same_,zs++[z],more++more',?_,by rw [d,b,List.append_assoc],c.append e⟩
    rw [next,List.take_add_one,at_]
    exact List.rel_append a (.cons deref .nil)

theorem exports_exact {n : names.Names} (made : Made n) {it : core.slice.iter.Iter Str} {known known' : alloc.vec.Vec Std.Usize} (first : it.i = 0)
    (run : asked_loop1 it n.table n.values known = ok known') :
    ∃ more, known'.val.map (·.val) = known.val.map (·.val) ++ more ∧ Asked n it.slice.val more := by
  refine PartialLoop.returns (inv := fun x : core.slice.iter.Iter Str × alloc.vec.Vec Std.Usize => x.1.slice = it.slice ∧ ∃ more,
      x.2.val.map (·.val) = known.val.map (·.val) ++ more ∧ Asked n (it.slice.val.take x.1.i) more)
    (post := fun out => ∃ more, out.val.map (·.val) = known.val.map (·.val) ++ more ∧ Asked n it.slice.val more) ?_
    ⟨rfl,[],by simp,by rw [first]; exact ⟨[],.nil,rfl⟩⟩ run
  rintro ⟨i,k⟩ r ⟨slice,more,b,c⟩ one
  simp only at slice b c one
  unfold asked_loop1.body at one
  obtain ⟨⟨o,i'⟩,step,one⟩ := bind_ok.mp one
  obtain ⟨same_,none_,some_⟩ := PartialLoop.next_element _ step
  cases o with
  | none =>
    cases same one
    have := (none_ rfl).1
    rw [slice] at this
    exact ⟨more,b,by rwa [List.take_of_length_le this] at c⟩
  | some z =>
    obtain ⟨k',noted,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨at_,next⟩ := some_ z rfl
    simp only at same_ next
    rw [slice] at at_ same_
    obtain ⟨more',d,e⟩ := note_exact made noted
    refine ⟨same_,more++more',by rw [d,b,List.append_assoc],?_⟩
    rw [next,List.take_add_one,at_]
    exact c.append e

/-- **Bald's replay asks for these names after the inputs, in this order.** The names that no file mentions have no number, and nothing depends on them. -/
theorem asked_exact {n : names.Names} (made : Made n) {undefined : Slice String} {exports : Slice Str} {entry : Option Str} {dtors : Bool} {ids}
    (run : asked n undefined exports entry dtors = ok ids) : ∃ zs, List.Forall₂ (fun s z => text s = ok z) undefined.val zs ∧
      Asked n (zs ++ exports.val ++ entry.toList ++ if dtors then [toStr "__wasm_call_dtors"] else []) (ids.val.map (·.val)) := by
  unfold asked at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨it,iter,run⟩ := bind_ok.mp run
  cases same iter
  obtain ⟨k1,one,run⟩ := bind_ok.mp run
  obtain ⟨it',iter',run⟩ := bind_ok.mp run
  cases same iter'
  obtain ⟨k2,two,run⟩ := bind_ok.mp run
  obtain ⟨k3,three,run⟩ := bind_ok.mp run
  obtain ⟨zs,m1,a,b,c⟩ := undefined_exact made rfl one
  obtain ⟨m2,d,e⟩ := exports_exact made rfl two
  obtain ⟨m3,f,g⟩ : ∃ more, k3.val.map (·.val) = k2.val.map (·.val) ++ more ∧ Asked n entry.toList more := by
    cases entry with
    | none => cases same three; exact ⟨[],by simp,[],.nil,rfl⟩
    | some z => exact note_exact made three
  refine ⟨zs,a,?_⟩
  have all : k3.val.map (·.val) = m1 ++ m2 ++ m3 := by rw [f,d,b]; simp [alloc.vec.Vec.with_capacity]
  have so_far : Asked n (zs ++ exports.val ++ entry.toList) (k3.val.map (·.val)) := by rw [all]; exact (c.append e).append g
  cases dtors with
  | false => cases same run; simpa using so_far
  | true =>
    obtain ⟨m4,h,i⟩ := note_exact made run
    rw [h]
    exact so_far.append i

#print axioms asked_exact
end WasmAsked
