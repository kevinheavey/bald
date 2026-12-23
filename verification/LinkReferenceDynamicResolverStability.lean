import LinkReferenceDynamicExtended

/-! Loader answers change immediate word values. They cannot change
lookup, failure checks, write footprints or delayed plans. One structural
validation therefore suffices for all resolver return functions. -/
namespace LinkReference.Dynamic.Extended
open Relr.Dynamic Relr.Dynamic.Runtime

private def shape (c : Runtime.Cell) : Runtime.Cell :=
  match c.action with
  | .data bs => ⟨c.site,.data (List.replicate bs.length 0)⟩
  | _ => c

private theorem preserve {α β γ : Type} {f g : α → Except String β} (p : β → γ)
    (each : ∀ x y, f x = .ok y → ∃ z, g x = .ok z ∧ p y = p z)
    {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    ∃ zs, xs.mapM g = .ok zs ∧ ys.map p = zs.map p := by
  induction xs generalizing ys with
  | nil =>
    simp at ok
    cases ok
    exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok ⊢
    obtain ⟨y,fy,rest⟩ := Dir.bound ok
    obtain ⟨ys,hys,done⟩ := Dir.bound rest
    cases done
    obtain ⟨z,gz,head⟩ := each x y fy
    obtain ⟨zs,hzs,tail⟩ := ih hys
    exact ⟨z::zs,by rw [gz,hzs]; rfl,by simp [head,tail]⟩

private theorem stable (f g : Ifunc.Returns) (os : List Mixed.Image) (o : Mixed.Image)
    (r : Runtime.Record) (c : Runtime.Cell)
    (hc : lowerCell (config f) os [] o r = .ok c) :
    ∃ d, lowerCell (config g) os [] o r = .ok d ∧ shape c = shape d := by
  have invariant : recipe (config f) os [] o r = recipe (config g) os [] o r := by rfl
  unfold lowerCell lower at hc ⊢
  obtain ⟨a,ok,last⟩ := Dir.bound hc
  obtain ⟨p,hp,done⟩ := Dir.bound ok
  cases last
  cases done
  rw [← invariant,hp]
  refine ⟨⟨o.src.bias+r.offset,p.action g (o.src.bias+r.offset)⟩,rfl,?_⟩
  cases p <;> simp [config,Recipe.action,shape]

private theorem ready_shape (cs : List Runtime.Cell) :
    (cs.map shape).all ready = cs.all ready := by
  rw [List.all_map]
  congr 1
  funext c
  cases c with
  | mk p a => cases a <;> rfl

private theorem batchStable {ctx : Context} (j : Object) (main : Option Nat) (os : List Mixed.Image)
    (f g : Ifunc.Returns) (o : Mixed.Image) (cs : List Runtime.Cell)
    (h : batch j main os f ctx o = .ok cs) :
    ∃ ds, batch j main os g ctx o = .ok ds ∧ cs.map shape = ds.map shape := by
  unfold batch at h ⊢
  obtain ⟨u,hu,next⟩ := Dir.bound h
  obtain ⟨rs,hr,next⟩ := Dir.bound next
  obtain ⟨ls,hl,rest⟩ := Dir.bound next
  obtain ⟨_,guard,final⟩ := Dir.bound rest
  cases final
  obtain ⟨ds,hd,eq⟩ := preserve shape (stable f g os o) hl
  have readyEq : ds.all ready = cs.all ready := by
    rw [← ready_shape ds,← eq,ready_shape]
  refine ⟨ds,?_,eq⟩
  rw [hu,hr]
  simp only [Bind.bind,Except.bind,hd,readyEq,guard]
  rfl

private theorem shape_site (c : Runtime.Cell) : (shape c).site = c.site := by
  cases c with | mk _ a => cases a <;> rfl

private theorem shape_size (c : Runtime.Cell) : (shape c).size = c.size := by
  cases c with | mk _ a => cases a <;> simp [shape,Runtime.Cell.size]

private theorem shape_reservation (c : Runtime.Cell) : reservation (shape c) = reservation c := by
  cases c with | mk _ a => cases a <;> simp [shape,reservation,Runtime.Cell.size]

private theorem valid_shape (cs : List Runtime.Cell) :
    Runtime.valid (cs.map shape) = Runtime.valid cs := by
  simp [Runtime.valid,List.all_map,Function.comp_def,shape_site,shape_size]

private theorem shape_deferred (c : Runtime.Cell) : Runtime.deferred (shape c) = Runtime.deferred c := by
  cases c with | mk _ a => cases a <;> rfl

private theorem protects_shape (os : List Mixed.Image) (cs : List Runtime.Cell) :
    Runtime.protects os (cs.map shape) = Runtime.protects os cs := by
  simp [Runtime.protects,List.all_map,Function.comp_def,shape_site,shape_reservation,shape_deferred]

/-- A successful structural check supplies a safe group for every
resolver return function with the same decoded objects in the same order. -/
theorem forAnswers {j main root f ctx} (c : Group j main root f ctx) (answer : Ifunc.Returns) :
    ∃ d : Group j main root answer ctx, d.libs = c.libs := by
  obtain ⟨bs,lowered,eq⟩ := preserve (List.map shape)
    (batchStable j main (ctx.hosts ++ root::c.libs) f answer) c.lowered
  have sameSites : c.batches.flatten.map shape = bs.flatten.map shape := by
    simpa [List.map_flatten] using congrArg List.flatten eq
  have safe : Runtime.valid bs.flatten := by
    rw [← valid_shape,← sameSites,valid_shape]
    exact c.safe
  have protect : Runtime.protects (ctx.hosts ++ root::c.libs) bs.flatten := by
    rw [← protects_shape,← sameSites,protects_shape]
    exact c.reserved
  exact ⟨⟨c.files,c.read,c.order,c.discovery,c.libs,c.ordered,c.exactOrder,c.compatible,
    c.requirements,c.separate,bs,lowered,safe,protect⟩,rfl⟩

end LinkReference.Dynamic.Extended
