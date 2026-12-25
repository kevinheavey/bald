import CommandState
import IteratorStream

/-! What the parser does with the requests that `words::read` notes in `exports`. The files are arbitrary:
`Files` stands for reading them. -/
open Aeneas Aeneas.Std Result
open bald_args bald_args_exports CommandOptions IteratorStream
open bald_args_tables.settle (Files settle settle_loop settle_loop.body)
namespace CommandSettle
variable {σ : Type} [Foreign σ] {I F E : Type}

/-- The inputs before a `--format`. -/
def formats : Export → List (Usize × Bool)
  | .InputFormat n => [(n,false)]
  | _ => []

/-- The last `--oformat`, or `old` without one. -/
def output (old : Option String) : List Export → Option String
  | [] => old
  | .OutputFormat n::xs => output (some n) xs
  | _::xs => output old xs

/-- Whether a request names something to export. `--dynamic-list-data` does not. -/
def names' : Export → Bool
  | .Pattern _ | .CppNew | .CppTypeinfo | .List _ => true
  | _ => false

/-- The names and numbers for `--defsym`. -/
def numbers' : Export → List (String × U64)
  | .Definition d => [(d.name,d.value)]
  | _ => []

/-- What the reader of files is asked for: each version script and each request for names once, in the order of the
command. It starts with the first texts and list, and ends with the last. -/
inductive Served (r : Files (σ := σ) F E) : List Export → F → alloc.vec.Vec (bald_version_script.CheckedText (σ := σ)) →
    Option (bald_version_script.DynamicList (σ := σ)) → F → alloc.vec.Vec (bald_version_script.CheckedText (σ := σ)) →
    Option (bald_version_script.DynamicList (σ := σ)) → Prop
  | nil {f t l} : Served r [] f t l f t l
  | number {d xs f t l f' t' l' g o o' p n} : r.place f o p n = ok (g,o') → Served r xs g t l f' t' l' →
      Served r (.Definition d::xs) f t l f' t' l'
  | versions {s xs f t l f' t' l' g u} : r.versions f s t = ok (.Ok (),g,u) → Served r xs g u l f' t' l' →
      Served r (.Versions s::xs) f t l f' t' l'
  | names {x xs f t l f' t' l' g m} : (x matches .Pattern _ | .Data | .CppNew | .CppTypeinfo | .List _) →
      r.names f x l = ok (.Ok (),g,m) → Served r xs g t m f' t' l' → Served r (x::xs) f t l f' t' l'
  | format {x xs f t l f' t' l'} : (x matches .InputFormat _ | .OutputFormat _) → Served r xs f t l f' t' l' →
      Served r (x::xs) f t l f' t' l'

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    simp
  · simp at h

theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

/-- What stays the same in the arguments. -/
def Same (a b : bald_args_elf.DynamicArgs (σ := σ)) : Prop :=
  b = {a with defsyms := b.defsyms, extraction_definitions := b.extraction_definitions, dynamic_list := b.dynamic_list}

theorem stored {d e : bald_args_state.ElfDynamicState (σ := σ)} {n : String} {v p g}
    (h : bald_args_values.store_number d n v p g = ok e) :
    e.args.defsyms.val = d.args.defsyms.val ++ [(n,v)] ∧ Same d.args e.args ∧ e.version_text = d.version_text ∧
      e.args.dynamic_list = d.args.dynamic_list ∧ e.dynamic_list_explicit = d.dynamic_list_explicit := by
  unfold bald_args_values.store_number at h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨v,add,h⟩ := bound h
  simp only [ok.injEq] at h
  subst h
  exact ⟨pushed add,rfl,rfl,rfl,rfl⟩

/-- **After a success, every number of `--defsym` is in the list that the link reads.** Nothing else in the arguments
changed but the list of names, which only the reader of files writes. -/
theorem settled {it : core.iter.traits.iterator.Iterator I Export} {r : Files (σ := σ) F E} {xs : List Export} {i : I}
    (reads : Reads it.next i xs) : ∀ {f f' : F} {d d' : bald_args_state.ElfDynamicState (σ := σ)} {v v'} {o o'},
    settle_loop it r i f d v o = ok (.Ok o',f',d',v') →
      d'.args.defsyms.val = d.args.defsyms.val ++ xs.flatMap numbers' ∧ v'.val = v.val ++ xs.flatMap formats ∧
      o' = output o xs ∧ Same d.args d'.args ∧
      Served r xs f d.version_text d.args.dynamic_list f' d'.version_text d'.args.dynamic_list ∧
      d'.dynamic_list_explicit = (d.dynamic_list_explicit || xs.any names') := by
  induction reads with
  | nil stop =>
    intro f f' d d' v v' o o' run
    unfold settle_loop at run
    rw [loop.eq_def] at run
    obtain ⟨c,here,run⟩ := bound run
    simp only [settle_loop.body,stop,bind_ok] at here
    simp at here
    subst here
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
    obtain ⟨rfl,rfl,rfl,rfl⟩ := run
    exact ⟨by simp,by simp,rfl,rfl,.nil,by simp⟩
  | @cons i j x xs step _ ih =>
    intro f f' d d' v v' o o' run
    unfold settle_loop at run
    rw [loop.eq_def] at run
    obtain ⟨c,here,run⟩ := bound run
    simp only [settle_loop.body,step,bind_ok] at here
    cases x with
    | Definition d =>
      obtain ⟨⟨g,p⟩,placed,here⟩ := bound here
      obtain ⟨n,copied,here⟩ := bound here
      obtain ⟨e,kept,here⟩ := bound here
      simp only [ok.injEq] at here
      subst here
      obtain rfl : d.name = n := by simpa [alloc.string.String.Insts.CoreCloneClone.clone] using copied
      obtain ⟨all,same,text,list,flag⟩ := stored kept
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih run
      rw [text,list] at h5
      refine ⟨by rw [h1,all]; simp [numbers'],by rw [h2]; simp [formats],h3,?_,.number placed h5,by rw [h6,flag]; simp [names']⟩
      unfold Same at *
      rw [h4,same]
    | InputFormat n =>
      obtain ⟨w,add,here⟩ := bound here
      simp only [ok.injEq] at here
      subst here
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih run
      exact ⟨by rw [h1]; simp [numbers'],by rw [h2,pushed add]; simp [formats],h3,h4,.format rfl h5,by rw [h6]; simp [names']⟩
    | OutputFormat n =>
      obtain ⟨w,copied,here⟩ := bound here
      simp only [ok.injEq] at here
      subst here
      obtain rfl : n = w := by simpa [alloc.string.String.Insts.CoreCloneClone.clone] using copied
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih run
      exact ⟨by rw [h1]; simp [numbers'],by rw [h2]; simp [formats],h3,h4,.format rfl h5,by rw [h6]; simp [names']⟩
    | Versions s =>
      obtain ⟨⟨q,g,u⟩,made,here⟩ := bound here
      rcases q with _ | e
      · simp [core.result.Result.Insts.CoreOpsTry.branch] at here
        subst here
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih run
        exact ⟨by rw [h1]; simp [numbers'],by rw [h2]; simp [formats],h3,h4,.versions made h5,by rw [h6]; simp [names']⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at here
        subst here
        simp at run
    | _ =>
      obtain ⟨⟨q,g,u⟩,made,here⟩ := bound here
      rcases q with _ | e
      · simp [core.result.Result.Insts.CoreOpsTry.branch] at here
        subst here
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih run
        refine ⟨by rw [h1]; simp [numbers'],by rw [h2]; simp [formats],h3,?_,.names rfl made h5,by rw [h6]; simp [names']⟩
        unfold Same at *
        rw [h4]
      · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at here
        subst here
        simp at run

/-- So the link reads the definitions that `BaldStageCommand.settings` promises, if there were none before the
covered words. The parser takes the requests out of the state `b` and settles them. -/
theorem defined {it : core.iter.traits.iterator.Iterator I Export} {r : Files (σ := σ) F E} {b : Bald σ} {i : I}
    (reads : Reads it.next i b.dynamic.exports.val) {f f' : F} {d d' : bald_args_state.ElfDynamicState (σ := σ)} {v v'} {o}
    (none_ : d.args.defsyms.val = []) (run : settle it r i f d v = ok (.Ok o,f',d',v')) :
    d'.args.defsyms.val.map (fun d => (d.1.toUTF8.data.toList.map UInt8.toNat,d.2.val)) = numbers b := by
  rw [(settled reads run).1,none_,List.nil_append,numbers,List.map_flatMap,List.map_flatMap]
  congr 1
  funext x
  cases x <;> rfl

#print axioms stored
#print axioms settled
#print axioms defined
end CommandSettle
