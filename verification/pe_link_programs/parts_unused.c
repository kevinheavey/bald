/* Loading this member would fail the link. */
int nowhere(void);
int nobody(void) { return nowhere(); }
