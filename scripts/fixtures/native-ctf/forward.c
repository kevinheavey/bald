struct completed; struct completed *opaque; int forward_fn(void) { return opaque != 0; }
