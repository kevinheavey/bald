import LinkBatchShared
import LinkBatchRefines

/-! A single run of resolution supplies all the input files and
all the retained sections. Both Rust writers use its actual IDs. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding
namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Partition (ws : List Keys.Work) (old : Keys.Bases) : Prop where
  length : old.val.length = ws.length
  valid : ∀ w ∈ ws, w.Valid
  words : Keys.Consecutive 0 (ws.map Keys.Work.shard)
  space : Keys.wordCount (ws.map Keys.Work.shard) ≤ Std.Usize.max
  capacity : Keys.capacity (ws.map Keys.Work.shard) < 2^32

abbrev Labels := Nat → List Keys.Label

def Describes (ss : List Keys.Shard) (labels : Labels) (r : Request) (j : Job)
    (same : Query → Query → Prop) :=
  ∀ ms, r.members = .ok ms → ∀ p ∈ j.parts, p.zeroFill = false →
    ∀ idx b f sec, Origin (r.regular ++ ms) p idx b f sec → FileNames ss (labels idx) idx f same

def WritesFrom (ws : List Keys.Work) (labels : Labels)
    (select : SelectorFn) (r : Request) (j : Job) (l : Layout) (out : ByteArray)
    (total : Std.U32) (bs : Keys.Bases) (t : Keys.Table) :=
    ∃ ms, r.members = .ok ms ∧
      ∀ p ∈ j.parts, (p.zeroFill ∧ ZeroStorage l out p) ∨
        ∃ idx b f sec, Origin (r.regular ++ ms) p idx b f sec ∧
          p.zeroFill = false ∧ LinkArrays.initialized sec.kind ∧
          ∃ xs, Routes (ws.map Keys.Work.shard) bs (labels idx) xs ∧
            ∃ (size : b.size ≤ Std.Usize.max) (fits : sec.size ≤ Std.Usize.max),
              ∀ g, ∃ s : Symbols, SameRows s (collect select j l g idx b f) ∧
                s.owners.val.length = total.val ∧ xs.mapM (Keys.publish t) = ok s.row.val ∧
                xs.mapM (Keys.lookup t) = ok (s.row.val.map some) ∧
                Reads (ws.map Keys.Work.shard) (labels idx) idx f select j l g s ∧
                ∃ dst, (∀ w : Writer, runRows (w.load s) l p.block.id (sec.flags &&& 4 != 0) idx b f size
                    (rowOffsets f sec) (table b sec fits) = ok (some dst)) ∧
                  dst.val.length = p.size ∧
                  (contents dst).map some = memory out (atId l p.block.id).address p.size

def NumberedImage (ws : List Keys.Work) (old : Keys.Bases) (labels : Labels)
    (select : SelectorFn) (r : Request) (j : Job) (l : Layout) (out : ByteArray) :=
  ∃ total bs t, Keys.Produced ws old total bs t ∧ Keys.Allocated (ws.map Keys.Work.shard) total bs t ∧
    WritesFrom ws labels select r j l out total bs t

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {select : SelectorFn}
    {ws : List Keys.Work} {old : Keys.Bases} {labels : Labels}

theorem Agrees.numbered (agree : Agrees select r j l out) (partition : Partition ws old)
    (names : Describes (ws.map Keys.Work.shard) labels r j (Equivalent select j l)) :
    NumberedImage ws old labels select r j l out := by
  obtain ⟨total,bs,t,run,alloc⟩ := Keys.allocate old partition.length partition.valid
    partition.words partition.space partition.capacity
  obtain ⟨ms,archive,parts⟩ := agree
  refine ⟨total,bs,t,run,alloc,ms,archive,?_⟩
  intro p mem
  rcases parts p mem with zero | ⟨idx,b,f,sec,src,data,kind,size,fits,replay⟩
  · exact .inl zero
  obtain ⟨md,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have rows := names ms archive p mem data idx b f sec src
  obtain ⟨xs,route,spec⟩ := file_numbers alloc rows (declarations parsed).count
  refine .inr ⟨idx,b,f,sec,src,data,kind,xs,route,size,fits,?_⟩
  intro g
  obtain ⟨dst,_,writers,length,bytes⟩ := replay g
  obtain ⟨s,same,capacity,ids,byName,both⟩ := writers t xs total.val spec
  exact ⟨s,same,capacity,ids,byName,owner_reads alloc route spec same ids,dst,both,length,bytes⟩

theorem link_numbered (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r)
    (partition : Partition ws old) (labels : Labels) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 →
      Describes (ws.map Keys.Work.shard) labels r j (Equivalent (resolve mode r) j (layout j)) →
      NumberedImage ws old labels (resolve mode r) r j (layout j) out) := by
  obtain ⟨j,ready,agree⟩ := link_agrees mode ok host
  exact ⟨j,ready,fun small names => (agree small).numbered partition names⟩

end LinkReference.Batch
