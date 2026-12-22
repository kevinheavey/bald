/* Loading this member would leave an undefined symbol. */
int missing(void);
int never_needed(void) { return missing(); }
