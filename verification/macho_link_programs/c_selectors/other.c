int plain(void *) __asm__("_objc_msgSend$plain");
int third(void *) __asm__("_objc_msgSend$a third");
int other(void *p) { return plain(p) + third(p); }
