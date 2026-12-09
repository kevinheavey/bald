; Inductive obligations for direct, static ELF inputs and disjoint ordinary relocation fields.
; Each check asserts the negation of one obligation. All must be UNSAT.
(set-logic ALL)
(declare-sort Name 0)
(declare-sort Key 0)
(declare-fun cache-key (Name) Key)
(declare-fun index-hash (Name) (_ BitVec 64))
(declare-datatypes () ((Rows (nil) (row (global Bool) (get-spelling Name) (rest Rows)))))
; The actual index stores a hash and the original row index. Reading that row again
; supplies the spelling, including when two rows hash to the same bucket.
(define-fun-rec mentions ((r Rows) (n Name)) Bool
  (ite ((_ is nil) r) false (or (and (global r) (= (get-spelling r) n)) (mentions (rest r) n))))
(define-fun-rec cached ((r Rows) (k Key)) Bool
  (ite ((_ is nil) r) false (or (= (cache-key (get-spelling r)) k) (cached (rest r) k))))
(define-fun-rec indexed ((r Rows) (n Name)) Bool
  (ite ((_ is nil) r) false
    (or (and (global r) (= (index-hash (get-spelling r)) (index-hash n)) (= (get-spelling r) n))
        (indexed (rest r) n))))
(define-fun discovery ((r Rows) (n Name)) Bool
  (and (=> (mentions r n) (cached r (cache-key n))) (= (mentions r n) (indexed r n))))
(declare-const n Name)
(declare-const tail Rows)
(declare-const g Bool)
(declare-const spelling Name)
(echo "symbol-table base")
(push)
(assert (not (discovery nil n)))
(check-sat)
(pop)
(echo "symbol-table step")
(push)
(assert (discovery tail n))
(assert (not (discovery (row g spelling tail) n)))
(check-sat)
(pop)

; Lift the per-table result through the recorded population. A missing cache summary
; or a previously placed object causes a scan; an unchanged original uses its capture.
(declare-datatypes () ((Objects (end) (obj (current Rows) (get-snapshot Rows)
                 (get-placed Bool) (get-has-meta Bool) (get-edited Bool) (next Objects)))))
(define-fun included ((o Objects) (n Name)) Bool
  (or (get-edited o)
      (and (or (not (get-has-meta o)) (get-placed o) (cached (get-snapshot o) (cache-key n)))
           (indexed (current o) n))))
(define-fun-rec closed ((o Objects) (n Name)) Bool
  (ite ((_ is end) o) true
    (and (=> (mentions (current o) n) (included o n)) (closed (next o) n))))
(declare-const o Objects)
(declare-const rows Rows)
(declare-const snapshot Rows)
(declare-const placed Bool)
(declare-const has-meta Bool)
(declare-const edited Bool)
(define-fun head () Objects (obj rows snapshot placed has-meta edited o))
(echo "population base")
(push)
(assert (not (closed end n)))
(check-sat)
(pop)
(echo "population step")
(push)
(assert (discovery rows n))
; The full-link cache is valid for any retained, never-replaced input.
(assert (=> (and (not edited) (not placed) has-meta) (= rows snapshot)))
(assert (closed o n))
(assert (not (closed head n)))
(check-sat)
(pop)

; Select any byte of any relocation field. The emit function is instantiated by the
; actual Rust writer in the Kani proof. Congruence suffices for an untouched site.
(declare-sort Field 0)
(declare-sort Address 0)
(declare-sort Bytes 0)
(declare-fun emit (Field Address Address) Bytes)
(declare-const before Field)
(declare-const after Field)
(declare-const old-target Address)
(declare-const new-target Address)
(declare-const old-place Address)
(declare-const new-place Address)
(declare-const image Bytes)
(declare-const requested Bool)
(declare-const another-cause Bool)
(define-fun adopted () Bool (or edited another-cause (and requested (included head n))))
(echo "accepted edit preserves every observable field")
(push)
; A global relocation for n names a row in the owning object's table.
(assert (mentions rows n))
(assert (closed head n))
; Movement of a published address requires successful discovery before acceptance.
(assert (=> (distinct old-target new-target) requested))
(assert (=> (not edited) (= before after)))
(assert (=> (not adopted) (= old-place new-place)))
; Induction hypothesis on the number of committed edits (base: a full link).
(assert (= image (emit before old-target old-place)))
(assert (distinct (ite adopted (emit after new-target new-place) image)
                  (emit after new-target new-place)))
(check-sat)
(pop)
