; Verify that enabling caching is ignoring module when we emit them without hash.


; Since nothing was added to the cache, there shouldn't be a timestamp file yet.


; Verify that enabling caching is working with module with hash.



; Two cached objects, plus a timestamp file


; Create two files that would be removed by cache pruning due to age.
; We should only remove files matching the pattern "llvmcache-*".


; Two cached objects, plus a timestamp file and "foo", minus the file we removed.


; Create a file of size 64KB.

; This should leave the file in place.


; Increase the age of llvmcache-foo

; This should remove it.
; With save-temps we can confirm that the cached files were copied into temp
; files to avoid a race condition with the cached files being pruned, since the
; gold plugin-api only accepts native objects passed back as files.


target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @globalfunc() #0 {
entry:
  ret void
}
