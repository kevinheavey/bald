// A length of zero stands between the records. In a finished section, readers stop there.
#include "frames.h"
.text
caller _through_first
caller _through_behind
FRAMES
.p2align 3
record _through_first
.quad 0
record _through_behind
.subsections_via_symbols
