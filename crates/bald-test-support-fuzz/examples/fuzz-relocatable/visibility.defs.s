.data
.globl visibility_hidden
.type visibility_hidden,@object
.size visibility_hidden,4
visibility_hidden:
  .long 1
.globl visibility_protected
.type visibility_protected,@object
.size visibility_protected,4
visibility_protected:
  .long 2
.globl visibility_internal
.type visibility_internal,@object
.size visibility_internal,4
visibility_internal:
  .long 3
.globl visibility_weak_decl_defined
.type visibility_weak_decl_defined,@object
.size visibility_weak_decl_defined,4
visibility_weak_decl_defined:
  .long 4
.section .note.GNU-stack,"",@progbits
