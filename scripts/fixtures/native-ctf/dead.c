struct discarded { int dead; }; struct discarded dead; int unused(void) { return dead.dead; }
