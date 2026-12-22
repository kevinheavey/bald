import LinkDeltaStatic
import LinkReferenceEntityLink
import LinkReferenceArch
import LinkReferenceScriptPhdrRuntime

/-! Actual static command targets after argument, script and archive
processing. Resolve section boundaries and mergeable contributions
before planning any sparse writes. -/
namespace LinkDelta.Frontend
open LinkReference LinkObjects LinkPlan Relr.Elf
set_option maxRecDepth 8192

inductive Mode where
  | ordinary | runtime

inductive Command where
  | regular (r : Request) (mode : Mode)
  | arch (x : Arch.InputPlan)
  | declared (spec : ScriptPhdr.Spec) (j : Job) (machine flags : Nat)
  | declaredRuntime (spec : ScriptPhdr.Spec) (x : Runtime.ScriptFrames.Input)
  | overlay (x : Runtime.Image)

def ofInput : (Request × Mode) ⊕ Arch.InputPlan → Command
  | .inl (r,m) => .regular r m
  | .inr x => .arch x

def fresh : Command → ResultOf ByteArray
  | .regular r .runtime => Runtime.link r
  | .regular r .ordinary => Entities.link r
  | .arch x => x.link
  | .declared spec j machine flags => ScriptPhdr.link spec j machine flags
  | .declaredRuntime spec x => ScriptPhdr.Metadata.link spec x
  | .overlay x => do
    let some b := x.encode | throw "unrepresentable overlay image or relocation"
    return b

variable (s : LinkDelta.State Cache) (extra : Cache)

private def image (x : Runtime.Image) (message : String)
    (check : ByteArray → ResultOf Unit := fun _ => .ok ()) : Answer s :=
  let rows := extra ++ s.cache
  let pending := LinkDelta.prepare s.input rows x.source x.placement x.dir
  finish s pending (LinkComdat.updateMir x.source rows) message check

private def merge (j : Job) : Answer s := do
  let xs := Sharing.aliases j
  need (decide (Merge.Ready j xs)) "invalid static layout"
  image s extra (Merge.image j xs) "unrepresentable layout or relocation"

def repair : Command → Answer s
  | .regular r .runtime => Static.link s ⟨r,.runtime,extra⟩
  | .regular r .ordinary => do
    let j ← Entities.resolve r
    merge s extra j
  | .arch x => do
    let j ← x.finish
    image s extra (Arch.image x.arch j) "unrepresentable layout or relocation"
  | .declared spec j machine flags => do
    let x ← ScriptPhdr.prepare spec j machine flags
    image s extra x "unrepresentable declared load or relocation" fun b =>
      need (decide (Mapping j (ScriptPhdr.placement spec j) b machine)) "invalid declared load map"
  | .overlay x => image s extra x "unrepresentable overlay image or relocation"
  | .declaredRuntime spec x => do
    let im ← ScriptPhdr.Metadata.prepare spec x
    image s extra im "unrepresentable declared runtime layout or relocation" fun b =>
      need (ScriptPhdr.Metadata.matchesImage x.job im b) "invalid declared runtime load map or unwind table"

private theorem result_bind {α} (x : ResultOf α) (f : α → Answer s) :
    result (x >>= f) = (x >>= fun a => result (f a)) := by
  cases x <;> rfl

private theorem image_exact (x : Runtime.Image) (msg : String)
    (check : ByteArray → ResultOf Unit) :
    result (image s extra x msg check) = (do
      let some b := x.encode | throw msg
      check b
      return b) :=
  finish_exact s _ _ _ _ x.encode (prepare_exact ..)

private theorem merge_exact (j : Job) :
    result (merge s extra j) = Merge.write j := by
  simp only [merge,Merge.write,result_bind,image_exact]
  rfl

theorem equivalent (cmd : Command) : result (repair s extra cmd) = fresh cmd := by
  match cmd with
  | .regular r .runtime => exact Static.exact_link s ⟨r,.runtime,extra⟩
  | .regular r .ordinary =>
    simp only [repair,fresh,Entities.link,result_bind,merge_exact]
  | .arch x =>
    simp only [repair,fresh,Arch.InputPlan.link,result_bind,image_exact]
    rfl
  | .declared spec j machine flags =>
    simp only [repair,fresh,ScriptPhdr.link,result_bind,image_exact]
    rfl
  | .overlay x =>
    simp only [repair,fresh,image_exact]
    rfl
  | .declaredRuntime spec x =>
    simp only [repair,fresh,ScriptPhdr.Metadata.link,result_bind,image_exact]
    rfl

def write : Repair Cache (Command × Cache) := fun state e => repair state e.2 e.1

theorem edits (es : List (Command × Cache)) :
    (run write s es).1 = es.map (fun e => fresh e.1) ∧
    (run write s es).2.file = (es.map (fun e => fresh e.1)).foldl visible s.file :=
  history (fun state e => equivalent state e.2 e.1) s es

variable {s extra} {u : Update s}

def Planned (extra : Cache) (u : Update s) :=
  ∃ x : Runtime.Image, LinkDelta.prepare s.input (extra ++ s.cache)
    x.source x.placement x.dir = some u.patch ∧ u.cache = update x.source (extra ++ s.cache)

private theorem image_plan {x msg check} (ok : image s extra x msg check = .ok u) : Planned extra u := by
  obtain ⟨cache,plan⟩ := finish_cache ok
  rw [LinkComdat.update_eq,LinkBindingRepair.update_eq] at cache
  exact ⟨x,plan,cache⟩

private theorem merge_plan {j} (ok : merge s extra j = .ok u) : Planned extra u := by
  obtain ⟨_,_,done⟩ := bind_read ok
  exact image_plan done

theorem planned {cmd : Command} (ok : repair s extra cmd = .ok u) : Planned extra u := by
  match cmd with
  | .regular r .runtime =>
    have step : Static.link s ⟨r,.runtime,extra⟩ = .ok u := ok
    obtain ⟨_,_,x,_,plan,cache,_⟩ := Static.published step
    exact ⟨x,plan,cache⟩
  | .regular r .ordinary =>
    obtain ⟨_,_,done⟩ := bind_read ok
    exact merge_plan done
  | .overlay _ => exact image_plan ok
  | .arch _ | .declared .. | .declaredRuntime .. =>
    rw [repair] at ok
    obtain ⟨_,_,done⟩ := bind_read ok
    exact image_plan done

end LinkDelta.Frontend
